import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s38413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490121) (lf 122058542137406) (lf 90117)) (node (lf 10625756950164884619280) (lf 774702705905336344) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1441187619047604256) (lf 1116992771199811638) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012120989734) (lf 1130496975964553252) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 10268844169) (lf 83571943604235) (lf 10268844169) (lf 10268844169)) (node (lf 10846928735012479320070) (lf 1116976278525394968) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486430125394151096454) (lf 8855337980866691924032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058031) (lf 1130534361910591562) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1319057) (lf 98963160465415) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 963864885371519020) (lf 3288719403) (lf 3288719403)) (node (lf 1974497) (lf 8855446079352376918102) (lf 1974497) (lf 1974497)) (node (lf 2105595) (lf 8191120057635816423436) (lf 2105595) (lf 2105595))) (node (node (lf 10330573015638421438472) (lf 963880277192015883) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 169328347856932) (lf 8412679166894570913844) (lf 169328347856932) (lf 169328347856932)) (node (lf 794715) (lf 1130496974353940492) (lf 794715) (lf 794715)) (node (lf 3162395) (lf 10738139168) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1335431) (lf 3277151) (lf 15571075166) (lf 1335431)) (node (lf 8265006124671624741008) (lf 7084369463003828371480) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 5033730115) (lf 963875879145439290) (lf 5033730115) (lf 5033730115)) (node (lf 128108608659657) (lf 137999850078246) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1206988890263601156) (lf 1008889888743620632) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15637733541) (lf 7896017206044386557996) (lf 15637733541) (lf 15637733541)) (node (lf 128106595147913) (lf 1008911876761583680) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248952553) (lf 8191020976244990836744) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161207443) (lf 1008906381149601846) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 8855464070661142249516) (lf 16040452267) (lf 16040452267)) (node (lf 14430134419) (lf 125351439925338) (lf 14430134419) (lf 14430134419)) (node (lf 17248952545) (lf 1044943974596919308) (lf 17248952545) (lf 17248952545))) (node (node (lf 10404369013426501148682) (lf 1035945568885194759) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 11437512784544503578646) (lf 8486529193584326639668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269275294) (lf 1130507970007253012) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195179) (lf 93469628776486) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483200005) (lf 3457387) (lf 999907975236354118) (lf 2483200005)) (node (lf 12013887651) (lf 1035911484024504344) (lf 12013887651) (lf 12013887651)) (node (lf 55530236715075) (lf 117653784674362) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175145161) (lf 1130512369932877872) (lf 16175145161) (lf 16175145161))) (node (node (lf 647215) (lf 94564040146951) (lf 647215) (lf 647215)) (node (lf 58827026571307) (lf 8855256905078282829868) (lf 58827026571307) (lf 58827026571307)) (node (lf 13624713357) (lf 8486466154184659615816) (lf 13624713357) (lf 13624713357)) (node (lf 2056371) (lf 107761266884616) (lf 2056371) (lf 2056371))) (node (node (lf 1220741) (lf 125351036928011) (lf 1220741) (lf 1220741)) (node (lf 11216124835161333678096) (lf 819754095341912116) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511405016791359471638) (lf 1035953265735155812) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3482023) (lf 91269531746326) (lf 3482023) (lf 3482023))) (node (node (lf 103364831690892) (lf 1026943867054456839) (lf 103364831690892) (lf 103364831690892)) (node (lf 1414164371814563866) (lf 1035927976698921014) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 7181475939) (lf 137998776336406) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 8781541983078813581350) (lf 3473717) (lf 3473717)))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 99517413499043) (lf 8486403077401597247512) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543813) (lf 1035953265466703930) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929895) (lf 138001460691006) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 864790088797028363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 26941055082509) (lf 8412580083304722071596) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 8855464086054305038408) (lf 1958095) (lf 1958095)) (node (lf 16712130791) (lf 1044943974328483848) (lf 16712130791) (lf 16712130791))) (node (node (lf 7895918115861830975622) (lf 1026926277217255488) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 8265006135112823734324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48934106505241) (lf 1130496974085505032) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211535) (lf 1044943975268007958) (lf 3211535) (lf 3211535))) (node (node (lf 12819112095) (lf 1117019159478976523) (lf 12819112095) (lf 12819112095)) (node (lf 4362592287) (lf 8486403093894271664182) (lf 4362592287) (lf 4362592287)) (node (lf 195719848296484) (lf 138004279803930) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375425) (lf 8781541985277836836906) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286727) (lf 3293515) (lf 13154058308) (lf 286727)) (node (lf 12953329823) (lf 810731499703140376) (lf 12953329823) (lf 12953329823)) (node (lf 106115691323553) (lf 8855446061760190873654) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 1130511269615927332) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 106507) (lf 810731499300257799) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 8486529178191163850776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 8412679173491640680512) (lf 1646665) (lf 1646665)) (node (lf 1080995317645164718) (lf 1130534363252768862) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812111379) (lf 1080962874132037643) (lf 1812111379) (lf 1812111379)) (node (lf 3154468903) (lf 1026915279752085548) (lf 3154468903) (lf 3154468903)) (node (lf 15101141137) (lf 8855464093750886432854) (lf 15101141137) (lf 15101141137)) (node (lf 2105533) (lf 7305703363693911605260) (lf 2105533) (lf 2105533))) (node (node (lf 88520954912905) (lf 1035937874518523976) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 9150548929844295155764) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510338139) (lf 1130512367516958732) (lf 6510338139) (lf 6510338139)) (node (lf 3293467) (lf 882793493800976416) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597579) (lf 3375461) (lf 882809986475393086) (lf 1597579)) (node (lf 3422855203) (lf 8264961083723387158552) (lf 3422855203) (lf 3422855203)) (node (lf 6644392003) (lf 1035933474257109050) (lf 6644392003) (lf 6644392003)) (node (lf 16175145191) (lf 1130500274902138922) (lf 16175145191) (lf 16175145191))) (node (node (lf 11610988677) (lf 1080947482513244184) (lf 11610988677) (lf 11610988677)) (node (lf 11879620745) (lf 810742498040643628) (lf 11879620745) (lf 11879620745)) (node (lf 15638012041) (lf 1026926275271098432) (lf 15638012041) (lf 15638012041)) (node (lf 974947) (lf 8191029983444245594120) (lf 974947) (lf 974947))) (node (node (lf 29138736029715) (lf 1026920777309929483) (lf 29138736029715) (lf 29138736029715)) (node (lf 8781505959783715651750) (lf 9150620983040286703660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14094467220) (lf 1080990361923141722) (lf 14094467220) (lf 14094467220)) (node (lf 3162371) (lf 87970862596116) (lf 3162371) (lf 3162371))) (node (node (lf 10805797013) (lf 1080981567373705302) (lf 10805797013) (lf 10805797013)) (node (lf 105015642742935) (lf 1035926877456089140) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338137) (lf 1130534358286712852) (lf 6510338137) (lf 6510338137)) (node (lf 3375405) (lf 104464745218086) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 127558247759960) (lf 10000343173)) (node (lf 29140078338083) (lf 7379562404179991855128) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490495683) (lf 1117010363385823290) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545429098570) (lf 138004279984176) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 1008900883859898412) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 963864884029112364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906414733) (lf 1008916274136957000) (lf 15906414733) (lf 15906414733)) (node (lf 1126035161941164210) (lf 122054918258696) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 47832447000599) (lf 126453166161978) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460911) (lf 900818886352912436) (lf 12953460911) (lf 12953460911)) (node (lf 122609976533143) (lf 1117018059967381604) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 104463671476246) (lf 3178761) (lf 3178761))) (node (node (lf 2214846491) (lf 123154362876000) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 7896071254737473241142) (lf 12953559213) (lf 12953559213)) (node (lf 7181459523) (lf 1130491477735243802) (lf 7181459523) (lf 7181459523)) (node (lf 3408183) (lf 96768432144426) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (node (lf 11611185285) (lf 963853889181499416) (lf 11611185285) (lf 11611185285)) (node (lf 47834058006599) (lf 126450951569466) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584211047) (lf 1130514570298343492) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288473613) (lf 963869282075574283) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510409228) (lf 7896107278036934131756) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972615) (lf 1080973869248757832) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 7453160222693544607756) (lf 16577781943) (lf 16577781943))) (node (node (lf 1253401) (lf 1035933474257109003) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 8855301945472603127860) (lf 3557187619) (lf 3557187619)) (node (lf 66526963769369) (lf 1130512367248523272) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326223) (lf 93468823470106) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 136348770959466) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372703) (lf 963870381855916086) (lf 106115691372703) (lf 106115691372703)) (node (lf 1062975421309026468) (lf 1130496975696117792) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522881) (lf 11811881008) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3424599) (lf 122059079008326) (lf 548899)) (node (lf 123708011454623) (lf 810731501850624024) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194305052832) (lf 8855464076158700388406) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 9076870068535266394310) (lf 1130534359360454692) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155211) (lf 83566776221707) (lf 1155211) (lf 1155211)) (node (lf 12282355879) (lf 1035911484293300248) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 1008911876090445888) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713584) (lf 6493884492663606050824) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5570224147) (lf 100064618299446) (lf 5570224147) (lf 5570224147)) (node (lf 7449468967) (lf 1116987273641672748) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 9150621006130030886998) (lf 1728595) (lf 1728595)) (node (lf 7449862207) (lf 122055186694156) (lf 7449862207) (lf 7449862207))) (node (node (lf 84122707067016) (lf 1080973871060746312) (lf 84122707067016) (lf 84122707067016)) (node (lf 846776247694688404) (lf 98963160776756) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6376087583) (lf 1130534357749841932) (lf 6376087583) (lf 6376087583)) (node (lf 3277089) (lf 93469494558756) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3539301) (lf 8191264200311683235902) (lf 7158066364012550996100)) (node (lf 6644129827) (lf 8855256894083166552088) (lf 6644129827) (lf 6644129827)) (node (lf 15235326147) (lf 963880277192015930) (lf 15235326147) (lf 15235326147)) (node (lf 136905372803301) (lf 1130512369530224682) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 139275) (lf 810742494416699403) (lf 139275) (lf 139275)) (node (lf 96768164659336) (lf 7084369473998944649260) (lf 96768164659336) (lf 96768164659336)) (node (lf 12175256455500754599946) (lf 8855473088855513284672) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 6272631650169745866760) (lf 679987) (lf 679987))) (node (node (lf 1243022085866012676) (lf 1080963973643681803) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 35737416605713) (lf 819754092120686644) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775721043) (lf 1117024657037197402) (lf 52232775721043) (lf 52232775721043)) (node (lf 3227907) (lf 15570468884) (lf 3227907) (lf 3227907))) (node (node (lf 12684845205) (lf 126450683035659) (lf 12684845205) (lf 12684845205)) (node (lf 1107989974220161190) (lf 1116991671688314932) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1585320401457315872) (lf 1130494776001740822) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3522861) (lf 11140792358) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 55528894341157) (lf 8486367048604578218008) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 7114276922) (lf 15369543875) (lf 15369543875)) (node (lf 13355938164155175485482) (lf 16845979722) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1433739) (lf 94567328989228) (lf 1433739) (lf 1433739)) (node (lf 783720904639398026) (lf 1035922479140782124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 1117002666804461640) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 7305766411889671651336) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 131948912001035) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11879686289) (lf 1026919677798334516) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568553951382) (lf 1117024657037197418) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 15570485270) (lf 3293449) (lf 3293449))) (node (node (lf 2080595991) (lf 1117015862219309152) (lf 2080595991) (lf 2080595991)) (node (lf 1548461) (lf 8486367065097252634678) (lf 1548461) (lf 1548461)) (node (lf 15504007363) (lf 1130500273828397082) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 111062083518506) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9739988966106397196292) (lf 3416479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 963853890255241240) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 136347495776314) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833871) (lf 1130514570432561222) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940489) (lf 1008905279020367879) (lf 9731940489) (lf 9731940489)) (node (lf 103915460010125) (lf 8486403088396713525292) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843407) (lf 1026938369496268886) (lf 1843407) (lf 1843407)) (node (lf 25233924214) (lf 8191048000041778364428) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768329) (lf 105562445267008) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282405043) (lf 8265042163909842763828) (lf 12282405043) (lf 12282405043)) (node (lf 6376087635) (lf 138004279656456) (lf 6376087635) (lf 6376087635)) (node (lf 3277077) (lf 15570518042) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843104918) (lf 774702702684110872) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565935485086) (lf 963870382929657910) (lf 105565935485086) (lf 105565935485086)) (node (lf 61029808365607) (lf 1130511269347491872) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227973) (lf 7305793455477668479024) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 15570911306) (lf 1204357)) (node (lf 15100813457) (lf 810731502924365848) (lf 15100813457) (lf 15100813457)) (node (lf 1153027620231053472) (lf 9150620988537844842550) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9076870068535266164902) (lf 1130507971215212582) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 963853892201398296) (lf 1155085) (lf 1155085)) (node (lf 127005875364007) (lf 6715425585324827770924) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 1080969471202115648) (lf 13490512069) (lf 13490512069)) (node (lf 17248952559) (lf 5903624711100845686792) (lf 17248952559) (lf 17248952559))) (node (node (lf 12013707411) (lf 900819990092513334) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 8855446056262632734764) (lf 12819243183) (lf 12819243183)) (node (lf 1761491) (lf 123152416637018) (lf 1761491) (lf 1761491)) (node (lf 210014103650366) (lf 1044939576550342668) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 50031738740763) (lf 117657073041494) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 8486511179185817124916) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025162911) (lf 1130494775867523092) (lf 123710025162911) (lf 123710025162911)) (node (lf 3227943) (lf 1044931881579446308) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3457383) (lf 1071984267414585406) (lf 4630585349)) (node (lf 15235063971) (lf 963853888912834584) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1035937872303685690) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 138004279935018) (lf 16712016101) (lf 16712016101))) (node (node (lf 647185) (lf 900814488306286599) (lf 647185) (lf 647185)) (node (lf 127555161342088) (lf 8264961094718503436332) (lf 127555161342088) (lf 127555161342088)) (node (lf 113263322349706) (lf 9150666030031676768320) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023635) (lf 6494019600652427411464) (lf 2023635) (lf 2023635))) (node (node (lf 12147957909) (lf 9060433978) (lf 12147957909) (lf 12147957909)) (node (lf 11215908654132681342992) (lf 819754094268170292) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 47834326425623) (lf 9150612004428334268512) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 8191246162823429537812) (lf 3318163) (lf 3318163))) (node (node (lf 12684894349) (lf 9329000538) (lf 12684894349) (lf 12684894349)) (node (lf 9076653868811560468630) (lf 963870381587251254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821409) (lf 1130507970141470742) (lf 17248821409) (lf 17248821409)) (node (lf 3309873) (lf 1044939578295173158) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 7896107267041817853976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495621) (lf 1035951066443415610) (lf 13490495621) (lf 13490495621)) (node (lf 1941733) (lf 16846274670) (lf 1941733) (lf 1941733))) (node (node (lf 1695879) (lf 819754091852234759) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 7379562415175108132908) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 8855446071655795523656) (lf 7449862223) (lf 7449862223)) (node (lf 974903) (lf 1044942874816839688) (lf 974903) (lf 974903))) (node (node (lf 118209782161559) (lf 963875879145439243) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953460881) (lf 1116991671687921716) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348809) (lf 1130488177992351752) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 1044939577221431318) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 1080989264223535204) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244511) (lf 7896107283534492270646) (lf 35738356244511) (lf 35738356244511)) (node (lf 195719848542276) (lf 1130512368456482842) (lf 195719848542276) (lf 195719848542276)) (node (lf 3522875) (lf 7305766430581369323562) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205143287027277830) (lf 3441023) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 1026904284635807768) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 8265042170506912530496) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927759) (lf 1130534361642156102) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715081) (lf 1026919677798285323) (lf 10805715081) (lf 10805715081)) (node (lf 8707709976289488486540) (lf 963864884297777196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16175079631) (lf 1117010363385856086) (lf 16175079631) (lf 16175079631)) (node (lf 140754200477928) (lf 91268860657676) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 48930482233365) (lf 1116998268757737483) (lf 48930482233365) (lf 48930482233365)) (node (lf 12282388627) (lf 8855337974269622157364) (lf 12282388627) (lf 12282388627)) (node (lf 6107586587) (lf 1130488178260787212) (lf 6107586587) (lf 6107586587)) (node (lf 3277079) (lf 91270202834976) (lf 3277079) (lf 3277079))) (node (node (lf 35736342700049) (lf 774702704831594520) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 1026920777310224438) (lf 35738356162593) (lf 35738356162593)) (node (lf 65427854647335) (lf 1130525562998865952) (lf 65427854647335) (lf 65427854647335)) (node (lf 3293511) (lf 107764890763326) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 15570812990) (lf 155653)) (node (lf 10625756967207516225560) (lf 8855211858086892765208) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 175926222913568) (lf 8412724203990356328502) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777095) (lf 1130500274499485732) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13490135177) (lf 117656804573195) (lf 13490135177) (lf 13490135177)) (node (lf 10847144907794593103878) (lf 8412724187497681911832) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8486466154191170060422) (lf 9150485886046581620800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957436235982) (lf 138003608223832) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1450129) (lf 98965107064884) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 8855401020266358947884) (lf 3288719399) (lf 3288719399)) (node (lf 1843345) (lf 9150593984532266614870) (lf 1843345) (lf 1843345)) (node (lf 2056429) (lf 1044928581433901068) (lf 2056429) (lf 2056429))) (node (node (lf 88520954929301) (lf 1008916276754251848) (lf 88520954929301) (lf 88520954929301)) (node (lf 169328347856916) (lf 8486466143189543338036) (lf 169328347856916) (lf 169328347856916)) (node (lf 23354671194) (lf 1130500272888872972) (lf 23354671194) (lf 23354671194)) (node (lf 3195163) (lf 122056528871456) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597575) (lf 3318163) (lf 130856782774366) (lf 1597575)) (node (lf 1335331) (lf 7379517368183718068248) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 105559156588602) (lf 5570601027) (lf 5570601027)) (node (lf 15638257893) (lf 1130525563401519142) (lf 15638257893) (lf 15638257893))) (node (node (lf 11611021453) (lf 1026904286984699928) (lf 11611021453) (lf 11611021453)) (node (lf 11879637129) (lf 810742496966901804) (lf 11879637129) (lf 11879637129)) (node (lf 15638012101) (lf 8855446067257749012544) (lf 15638012101) (lf 15638012101)) (node (lf 16175145137) (lf 5903633718300100444168) (lf 16175145137) (lf 16175145137))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 14161584277) (lf 1080989262411497562) (lf 14161584277) (lf 14161584277)) (node (lf 17248952513) (lf 8191264172823892541452) (lf 17248952513) (lf 17248952513))) (node (node (lf 85232590957989897410068490) (lf 1035945571099918422) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11437512780695877238806) (lf 1026919678201331764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926440472734) (lf 1130512368053829652) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244331) (lf 7305676356389798494246) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3539307) (lf 1071965570348023878) (lf 4630683653)) (node (lf 15235113123) (lf 83569997725720) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715013) (lf 1008923970718318650) (lf 55530236715013) (lf 55530236715013)) (node (lf 16712016073) (lf 1130514568956166192) (lf 16712016073) (lf 16712016073))) (node (node (lf 81605370723245044590002182) (lf 94564040146955) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831877675) (lf 9150404810258172526636) (lf 58827831877675) (lf 58827831877675)) (node (lf 1941701) (lf 963880278534307912) (lf 1941701) (lf 1941701)) (node (lf 1859795) (lf 108860778528776) (lf 1859795) (lf 1859795))) (node (node (lf 1482901) (lf 125353654517818) (lf 1482901) (lf 1482901)) (node (lf 11879702701) (lf 8855256909476329340980) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215052822) (lf 8855473108646722584676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795))) (node (node (lf 103364428988556) (lf 1026943869403299936) (lf 103364428988556) (lf 103364428988556)) (node (lf 1414162721943142426) (lf 100062672142390) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806339) (lf 1130525562327777302) (lf 6778806339) (lf 6778806339)) (node (lf 3506485) (lf 999890383050309670) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 125905692565667) (lf 900803495471939608) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 125351439925306) (lf 15369543813) (lf 15369543813)) (node (lf 7584211051) (lf 1130525565012131902) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187857) (lf 900818886352863239) (lf 1187857) (lf 1187857)) (node (lf 1351106279510458404) (lf 864785693569187884) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13893198023) (lf 9150611991234194735176) (lf 13893198023) (lf 13893198023)) (node (lf 16712130775) (lf 999873890375893000) (lf 16712130775) (lf 16712130775))) (node (node (lf 7896026202252887867526) (lf 1026926274868150283) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466419) (lf 8412580087702768582708) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 1130500272620437512) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 999881586957287446) (lf 3244303) (lf 3244303))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 4228341815) (lf 900819988146356278) (lf 4228341815) (lf 4228341815)) (node (lf 128108474179749) (lf 1130534358689366042) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408193) (lf 104465416306736) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3342667) (lf 15570862148) (lf 286731)) (node (lf 15100813471) (lf 7084360455804573614104) (lf 15100813471) (lf 15100813471)) (node (lf 141300197744817) (lf 9150593966940080570422) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805726941351) (lf 1130512369127571492) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 221195) (lf 810731499300257803) (lf 221195) (lf 221195)) (node (lf 11745419427) (lf 1026904285038542872) (lf 11745419427) (lf 11745419427)) (node (lf 48933166964805) (lf 8486466149786613104704) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407076245678) (lf 138004683096174) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3422724115) (lf 1116991671687872523) (lf 3422724115) (lf 3422724115)) (node (lf 4228243499) (lf 1035922479141044268) (lf 4228243499) (lf 4228243499)) (node (lf 16174882961) (lf 9150611998930776129622) (lf 16174882961) (lf 16174882961)) (node (lf 1941693) (lf 1044931879968833548) (lf 1941693) (lf 1941693))) (node (node (lf 720660063086346376) (lf 1035937872303685643) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103366241173668) (lf 1008905279020679220) (lf 103366241173668) (lf 103366241173668)) (node (lf 6510338135) (lf 1130514566540247052) (lf 6510338135) (lf 6510338135)) (node (lf 3178785) (lf 999887084515426336) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3391845) (lf 891817185730150462) (lf 1335443)) (node (lf 2886000675) (lf 8412535036313332006936) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 105560230330426) (lf 13356277955) (lf 13356277955)) (node (lf 136904835915977) (lf 16845717546) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1155205) (lf 1080947480969019403) (lf 1155205) (lf 1155205)) (node (lf 15637815461) (lf 8855247897879028072492) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 8855464081656258527296) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 84671522357256) (lf 974899) (lf 974899))) (node (node (lf 29138736029701) (lf 1035927979182309430) (lf 29138736029701) (lf 29138736029701)) (node (lf 1450033) (lf 1080958476085968940) (lf 1450033) (lf 1450033)) (node (lf 14094467220) (lf 1117019159478976602) (lf 14094467220) (lf 14094467220)) (node (lf 3187075) (lf 91269397528596) (lf 3187075) (lf 3187075))) (node (node (lf 10805797005) (lf 1117010364392734806) (lf 10805797005) (lf 10805797005)) (node (lf 135802505322663) (lf 8855473082258443518004) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338081) (lf 1130488178931875862) (lf 6510338081) (lf 6510338081)) (node (lf 3391789) (lf 107763280150566) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3375473) (lf 130857453863000) (lf 11074084997)) (node (lf 55528357404707) (lf 864774697379168280) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907571876035) (lf 123151745499194) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630363545429098538) (lf 1130534360165761072) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 1026915282369413164) (lf 1433745) (lf 1433745)) (node (lf 90068884532267570048622602) (lf 94564040261676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129755929673868) (lf 1026930672914874440) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023543) (lf 15570370568) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 9060565050) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686383) (lf 963869282075623476) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068439) (lf 1080990361923174502) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 108861718052886) (lf 3211529) (lf 3211529))) (node (node (lf 2214846487) (lf 1080987064931844192) (lf 2214846487) (lf 2214846487)) (node (lf 1581245) (lf 864791190053584950) (lf 1581245) (lf 1581245)) (node (lf 15504023779) (lf 1130493676758532122) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 7010555475006696325162) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (node (lf 15369347237) (lf 8265105198911463276568) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 1080990361923141690) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584211023) (lf 138001863344196) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731785) (lf 98965106933812) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292645) (lf 900814489514475564) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1117002666804592712) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 6272586616372495335436) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768341) (lf 105560230330375) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 9150449850652492824628) (lf 3959873587) (lf 3959873587)) (node (lf 66526426767385) (lf 1130514566271811592) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178773) (lf 111061009776666) (lf 3178773) (lf 3178773))) (node (node (lf 12819095703) (lf 1117024657037197323) (lf 12819095703) (lf 12819095703)) (node (lf 864796144030826654) (lf 8265105215404137693238) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1062977070777794724) (lf 1130500274231050272) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3547567) (lf 122057602613296) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 15570878534) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 8264952076524132401176) (lf 12953329817) (lf 12953329817)) (node (lf 1153027620231151792) (lf 9150611981338590085174) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870068535266394278) (lf 1130496976098770982) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1269899) (lf 864774695634010123) (lf 1269899) (lf 1269899)) (node (lf 15503581351) (lf 9150620972045170425880) (lf 15503581351) (lf 15503581351)) (node (lf 1477229061188665412) (lf 1026926274868363328) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 24696987696) (lf 76974940848136) (lf 24696987696) (lf 24696987696))) (node (node (lf 5570256915) (lf 100059450884107) (lf 5570256915) (lf 5570256915)) (node (lf 7449600047) (lf 8412724198492798189612) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 9150666042126304673878) (lf 6107619411) (lf 6107619411)) (node (lf 210014640652382) (lf 15570403340) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 87971199107208) (lf 1117002667811340360) (lf 87971199107208) (lf 87971199107208)) (node (lf 103366241058964) (lf 1080962874132348980) (lf 103366241058964) (lf 103366241058964)) (node (lf 6376054815) (lf 1130485979774369812) (lf 6376054815) (lf 6376054815)) (node (lf 3195173) (lf 1044928583044513828) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3359079) (lf 1044946176975650878) (lf 872488965)) (node (lf 11208532131) (lf 9150404799263056248856) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 109957203165242) (lf 13624729795) (lf 13624729795)) (node (lf 132506789388489) (lf 1130514568553513002) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 139271) (lf 94561892663307) (lf 139271) (lf 139271)) (node (lf 127555161342116) (lf 7379517379178834346028) (lf 127555161342116) (lf 127555161342116)) (node (lf 12175328513094792527882) (lf 9150620994035402981440) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1666396739890462770) (lf 6493992579054663139336) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10268876947) (lf 105557411708939) (lf 10268876947) (lf 10268876947)) (node (lf 62126769446957) (lf 7084369478396991160372) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 8486529217773582450784) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 7453340371076686266388) (lf 3252619) (lf 3252619))) (node (node (lf 12684845197) (lf 126453166162010) (lf 12684845197) (lf 12684845197)) (node (lf 1107989974220161174) (lf 9150666023434607001652) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 17248821471) (lf 1130496975025029142) (lf 17248821471) (lf 17248821471)) (node (lf 3178801) (lf 122056931524646) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (node (lf 55528357404677) (lf 864774698452910104) (lf 55528357404677) (lf 55528357404677)) (node (lf 1646789) (lf 131948912263226) (lf 1646789) (lf 1646789)) (node (lf 16175177957) (lf 2056280) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695883) (lf 1080958476085461003) (lf 1695883) (lf 1695883)) (node (lf 95669055742090) (lf 94565114003500) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 8412724213885960978504) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 855758701897170952) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 136347495383051) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16174686381) (lf 1035926877187293236) (lf 16174686381) (lf 16174686381)) (node (lf 1108003719927611542) (lf 1130480481410842632) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 7305766419586253045782) (lf 3326217) (lf 3326217))) (node (node (lf 4228112411) (lf 1035953265466703883) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 864791191127326774) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 16845586458) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 11409227818) (lf 3440955) (lf 3440955)))) (node (node (node (lf 79791760533807327459983364) (lf 3359103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 8855401009271242670104) (lf 99517413499013) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 1117024657037197370) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076833839) (lf 138001997561926) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10805715085) (lf 1008905281637974068) (lf 10805715085) (lf 10805715085)) (node (lf 6936768500368374268044) (lf 900814490588217388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1974479) (lf 1035945568885227606) (lf 1974479) (lf 1974479)) (node (lf 206716307161176) (lf 8781343810401557757964) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233367) (lf 1080969472745799744) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170915) (lf 8412616116499787612212) (lf 12148170915) (lf 12148170915)) (node (lf 6376087627) (lf 1130534357481406472) (lf 6376087627) (lf 6376087627)) (node (lf 3162391) (lf 7453340374375221149722) (lf 3162391) (lf 3162391))) (node (node (lf 1318945) (lf 7084324427007554584600) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 8855401025763917086774) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 56631493189671) (lf 1130512368859136032) (lf 56631493189671) (lf 56631493189671)) (node (lf 3162439) (lf 882802289893998640) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335429) (lf 3490139) (lf 14898937944) (lf 1335429)) (node (lf 15101075617) (lf 8855247886883911794712) (lf 15101075617) (lf 15101075617)) (node (lf 1153027620096835744) (lf 1080963973644107830) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 9076870067985174806694) (lf 1130511269750145062) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887652990688889487364) (lf 83571944144920) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8486322024707295297670) (lf 810742494819418156) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 1116998268757950528) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194289) (lf 81372987424776) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161191059) (lf 963870384875814966) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 9150593961442522431532) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 1080987063388209242) (lf 1728707) (lf 1728707)) (node (lf 17249018097) (lf 882782498684698636) (lf 17249018097) (lf 17249018097))) (node (node (lf 50031738707987) (lf 1008923973335646294) (lf 50031738707987) (lf 50031738707987)) (node (lf 65424633159703) (lf 1008905279691817012) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160269340878) (lf 1130496974890811412) (lf 123160269340878) (lf 123160269340878)) (node (lf 3260711) (lf 104464611000356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409392645) (lf 3359083) (lf 909834882774548548) (lf 1409392645)) (node (lf 11476983971) (lf 83568923983896) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 109958276907066) (lf 15235375299) (lf 15235375299)) (node (lf 15638241481) (lf 1130534359763107882) (lf 15638241481) (lf 15638241481))) (node (node (lf 385035) (lf 900814492534374444) (lf 385035) (lf 385035)) (node (lf 127555161325704) (lf 8412535047308448284716) (lf 127555161325704) (lf 127555161325704)) (node (lf 1663173) (lf 963880277460566088) (lf 1663173) (lf 1663173)) (node (lf 2023603) (lf 93467615510536) (lf 2023603) (lf 2023603))) (node (node (lf 1253525) (lf 6040272907) (lf 1253525) (lf 1253525)) (node (lf 11216124835161333678124) (lf 8264961099116549947444) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 52232641372183) (lf 9150621011627589025888) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 1044943975133790228) (lf 3350935) (lf 3350935))) (node (node (lf 12684796045) (lf 136348502523994) (lf 12684796045) (lf 12684796045)) (node (lf 34638576050203) (lf 100061598400566) (lf 34638576050203) (lf 34638576050203)) (node (lf 140752589668512) (lf 1130511268676403222) (lf 140752589668512) (lf 140752589668512)) (node (lf 3375413) (lf 882796792335859750) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3539315) (lf 1105927) (lf 1105927)) (node (lf 11611185315) (lf 900803494398197784) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 123152416636986) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676909) (lf 1130511271360757822) (lf 15906676909) (lf 15906676909))) (node (node (lf 1433759) (lf 819754097288069172) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 7896071249239915102252) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695947) (lf 9150593976835685220424) (lf 1695947) (lf 1695947)) (node (lf 7986798679) (lf 7453376393276635529224) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 105559156588555) (lf 118209782145171) (lf 118209782145171)) (node (lf 16174817457) (lf 7379562419573154644020) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769431) (lf 1130491476527284232) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 7305793441184017317910) (lf 3260685) (lf 3260685))) (node (node (lf 6375858207) (lf 1117018059967332363) (lf 6375858207) (lf 6375858207)) (node (lf 4362592315) (lf 900819987072614454) (lf 4362592315) (lf 4362592315)) (node (lf 195719848542244) (lf 1130514567479771162) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277119) (lf 7453340383171314171946) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9731907717) (lf 3473791) (lf 9731907717) (lf 9731907717)) (node (lf 1368103) (lf 1035911484024766488) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 8412616123096857378880) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449927727) (lf 138002265997386) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456905) (lf 1026919680415924276) (lf 11879456905) (lf 11879456905)) (node (lf 8707709974640019669132) (lf 8265105209906579554348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1843401) (lf 8412724221582542372950) (lf 1843401) (lf 1843401)) (node (lf 17181909238) (lf 93467883945996) (lf 17181909238) (lf 17181909238))) (node (node (lf 48929945329673) (lf 1116998270033264704) (lf 48929945329673) (lf 48929945329673)) (node (lf 819754100241744018) (lf 9150485879449511854132) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 6107521051) (lf 1130491476795719692) (lf 6107521051) (lf 6107521051)) (node (lf 3293463) (lf 104464342564896) (lf 3293463) (lf 3293463))) (node (node (lf 53330676293657) (lf 8264916047727113371672) (lf 53330676293657) (lf 53330676293657)) (node (lf 1441187619047604256) (lf 1035927976699183158) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219142) (lf 138004279853088) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342663) (lf 108864402407486) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 130854635290686) (lf 286725)) (node (lf 87046201075363972919787536) (lf 9150359763266782461976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421873) (lf 8486511180285328752694) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407277777063) (lf 16845668388) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7379382255801213173892) (lf 774702701744422923) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10847144912192639614982) (lf 8855446045267516456984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8486466157489772093574) (lf 963875879414054976) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131957436235950) (lf 138004682096728) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1204243) (lf 98963160465419) (lf 1204243) (lf 1204243)) (node (lf 4228259887) (lf 9150548925446248644652) (lf 4228259887) (lf 4228259887)) (node (lf 1974417) (lf 8486529212276024311894) (lf 1974417) (lf 1974417)) (node (lf 2056381) (lf 8781415867995595816972) (lf 2056381) (lf 2056381))) (node (node (lf 84122774184073) (lf 1008916277022687304) (lf 84122774184073) (lf 84122774184073)) (node (lf 1387137825643986964) (lf 963869283418030132) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 16845471756) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 15570567200) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204363) (lf 3490145) (lf 15973810286) (lf 1204363)) (node (lf 2617548835) (lf 7896026202248525037592) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 1008911876090232890) (lf 5033746499) (lf 5033746499)) (node (lf 136905372803303) (lf 138004279902246) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1187981) (lf 1026904287253135384) (lf 1187981) (lf 1187981)) (node (lf 15637815463) (lf 8264952087519248678956) (lf 15637815463) (lf 15637815463)) (node (lf 13490495625) (lf 9150593972437638709312) (lf 13490495625) (lf 13490495625)) (node (lf 17248952497) (lf 82472499068936) (lf 17248952497) (lf 17248952497))) (node (node (lf 7748434236364146507923) (lf 1008906381418037302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 1035922479409578028) (lf 16040452263) (lf 16040452263)) (node (lf 1720516) (lf 1117018059967332442) (lf 1720516) (lf 1720516)) (node (lf 17248821441) (lf 82473304375316) (lf 17248821441) (lf 17248821441))) (node (node (lf 10671579283) (lf 1035945568885194763) (lf 10671579283) (lf 10671579283)) (node (lf 11437512784544503480342) (lf 8855464075059188760628) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122609909481630) (lf 1130514567077117972) (lf 122609909481630) (lf 122609909481630)) (node (lf 3260715) (lf 96768163708966) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3244399) (lf 8781650087062056714310) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 1080947480969297944) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1459221259681833026) (lf 1026938369496236090) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 9150666052579048063176) (lf 138000521166896) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1187979) (lf 94567328858156) (lf 1187979) (lf 1187979)) (node (lf 58827831894059) (lf 864785690750566444) (lf 58827831894059) (lf 58827831894059)) (node (lf 1613965) (lf 8855401035659521736776) (lf 1613965) (lf 1613965)) (node (lf 1859763) (lf 111059801817096) (lf 1859763) (lf 1859763))) (node (node (lf 12147925125) (lf 126452897726522) (lf 12147925125) (lf 12147925125)) (node (lf 106114751783085) (lf 9150404814656219037748) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038389123694614) (lf 9150621013826612281444) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3547567) (lf 96767089967126) (lf 3547567) (lf 3547567))) (node (node (lf 103364831641740) (lf 1035951068658057312) (lf 103364831641740) (lf 103364831641740)) (node (lf 11584834533905444192282) (lf 1116992771199549494) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6778806307) (lf 138004279771158) (lf 6778806307) (lf 6778806307)) (node (lf 3522869) (lf 127554489614374) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (node (lf 125906229436579) (lf 8855337958876459368472) (lf 125906229436579) (lf 125906229436579)) (node (lf 1630279) (lf 1080989262411497530) (lf 1630279) (lf 1630279)) (node (lf 62129856929871) (lf 138004280098878) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1140957193) (lf 900818890580885556) (lf 1140957193) (lf 1140957193)) (node (lf 1351106279510458380) (lf 8855301941074556616748) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972619) (lf 1035937872572366920) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 127552476348424) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026205551489900678) (lf 1026926277485690944) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691421747) (lf 8486367063997741006900) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 16845438984) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 7305649328194964455450) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 131948912394247) (lf 10671579287) (lf 10671579287)) (node (lf 96111964126363120197550110) (lf 8855337975369133785142) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1062977070778040516) (lf 1130493677161185312) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440961) (lf 108863462883376) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 111063962566726) (lf 286739)) (node (lf 106113677910169) (lf 7379508360984463310872) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557105825) (lf 8486529194683838267446) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407143297191) (lf 1130514568150859812) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 352267) (lf 810731505138958360) (lf 352267) (lf 352267)) (node (lf 12282290339) (lf 8855464059666025971736) (lf 12282290339) (lf 12282290339)) (node (lf 40136939708425) (lf 963875880487796800) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 6051162634893771505672) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 1116991672963498036) (lf 5570207763) (lf 5570207763)) (node (lf 7449468971) (lf 94565114265644) (lf 7449468971) (lf 7449468971)) (node (lf 16175079569) (lf 1035945569153761366) (lf 16175079569) (lf 16175079569)) (node (lf 140754267504828) (lf 111060070252556) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 720660063086346376) (lf 109960223342664) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103366241173652) (lf 1026919677798596660) (lf 103366241173652) (lf 103366241173652)) (node (lf 6510338079) (lf 1130525561656688652) (lf 6510338079) (lf 6510338079)) (node (lf 3211553) (lf 91270471270436) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3424613) (lf 8191246185913173721150) (lf 1597587)) (node (lf 3422871587) (lf 8486322012608304431128) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 1080969471201902650) (lf 13624713411) (lf 13624713411)) (node (lf 16712016103) (lf 1130507971483648042) (lf 16712016103) (lf 16712016103))) (node (node (lf 11610988677) (lf 1116976278524854279) (lf 11610988677) (lf 11610988677)) (node (lf 15637717129) (lf 9150395803058917769260) (lf 15637717129) (lf 15637717129)) (node (lf 58829979639883) (lf 9150611986836148224064) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 7305604282303086018568) (lf 811091) (lf 811091))) (node (node (lf 10182836929063844724740) (lf 100062672109579) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737416622125) (lf 1116987273641803820) (lf 35737416622125) (lf 35737416622125)) (node (lf 1605780) (lf 131948912394330) (lf 1605780) (lf 1605780)) (node (lf 3195139) (lf 108861583835156) (lf 3195139) (lf 3195139))) (node (node (lf 12684894363) (lf 123154631229530) (lf 12684894363) (lf 12684894363)) (node (lf 135802505322647) (lf 9150620987438333214772) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690018337) (lf 1130491477466808342) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440941) (lf 108862791794726) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (node (lf 55528894275619) (lf 8265006119719660945432) (lf 55528894275619) (lf 55528894275619)) (node (lf 1614019) (lf 125351037190202) (lf 1614019) (lf 1614019)) (node (lf 1630363545428901930) (lf 16845881406) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 1035922481624170540) (lf 1695889) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 1008900880973905964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 1035937872303833160) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 130851011411976) (lf 991351) (lf 991351))) (node (node (lf 84023517438318590189256710) (lf 7114014731) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607919) (lf 98962086772788) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568553951430) (lf 1117019159479009382) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227913) (lf 10067050518) (lf 3227913) (lf 3227913))) (node (node (lf 4228128799) (lf 1117015861950873696) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 8265006136212335362102) (lf 12685058221) (lf 12685058221)) (node (lf 15369789635) (lf 1130494776270176282) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 1044931881982099498) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 12148056197) (lf 8412679151501408124952) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 1117019159478976570) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584210991) (lf 1130525565414785092) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473609) (lf 98962086723595) (lf 3288473609) (lf 3288473609)) (node (lf 97318390292621) (lf 8265042159511796252716) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 9150666034429723279432) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 7010456379322219577356) (lf 2039929) (lf 2039929))) (node (node (lf 13745439023113) (lf 105562176831552) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405347) (lf 7896107282434980642868) (lf 3691405347) (lf 3691405347)) (node (lf 12691792317210438467608) (lf 137997836812296) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3195157) (lf 10335485978) (lf 3195157) (lf 3195157))) (node (node (lf 14966579351) (lf 6641602569237720039448) (lf 14966579351) (lf 14966579351)) (node (lf 105565935550638) (lf 8412679167994082541622) (lf 105565935550638) (lf 105565935550638)) (node (lf 1892455) (lf 16845635616) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 15570698288) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 130855172161606) (lf 1106053)) (node (lf 15100813465) (lf 8412526029114077249560) (lf 15100813465) (lf 15100813465)) (node (lf 1153027620231151776) (lf 1035927976967716918) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8781695141208057757862) (lf 1130500274633703462) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1400971) (lf 900803497418096664) (lf 1400971) (lf 1400971)) (node (lf 15503646887) (lf 1116976278525526040) (lf 15503646887) (lf 15503646887)) (node (lf 1477220814650114056) (lf 1035933474257322048) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16175194345) (lf 7305541231908302716936) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 864791193073483830) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 8486511174787770613804) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 1026943867054456922) (lf 5839151171) (lf 5839151171)) (node (lf 210014640652350) (lf 7305766414088694906892) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 87971199090824) (lf 1117002668079775816) (lf 87971199090824) (lf 87971199090824)) (node (lf 1499191) (lf 1116991671688183860) (lf 1499191) (lf 1499191)) (node (lf 105784551419033653416149022) (lf 1130491477332590612) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162407) (lf 96768029491236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3408231) (lf 999903577189843006) (lf 1409359877)) (node (lf 11476967587) (lf 864774695634288664) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1008916274136809530) (lf 14161600707) (lf 14161600707)) (node (lf 16175145189) (lf 138000118513706) (lf 16175145189) (lf 16175145189))) (node (node (lf 253969) (lf 94567328596012) (lf 253969) (lf 253969)) (node (lf 1044931881714614408) (lf 7896026213243641315372) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 12175328519692063694858) (lf 1080969471202246720) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056439) (lf 90169080578056) (lf 2056439) (lf 2056439))) (node (node (lf 1220755) (lf 109955995090955) (lf 1220755) (lf 1220755)) (node (lf 62125695672337) (lf 7379517383576880857140) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232775720983) (lf 1026943867457142880) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 7305793440084505690132) (lf 3260675) (lf 3260675))) (node (node (lf 10805747853) (lf 7114276871) (lf 10805747853) (lf 10805747853)) (node (lf 1107986125593821334) (lf 864791188308705334) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101321377) (lf 1130500273559961622) (lf 15101321377) (lf 15101321377)) (node (lf 3211569) (lf 15570616358) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275589) (lf 8855301930079440338968) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369576645) (lf 136347495645242) (lf 15369576645) (lf 15369576645)) (node (lf 1974509) (lf 16846143582) (lf 1974509) (lf 1974509))) (node (node (lf 1302663) (lf 1116987273641295883) (lf 1302663) (lf 1302663)) (node (lf 94569476931722) (lf 1080958476085575724) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 8486511190180933402696) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 1044939576281907208) (lf 974951) (lf 974951))) (node (node (lf 100615582834835) (lf 136348770959418) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607917) (lf 98963160514612) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553853078) (lf 1130484879457419272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178765) (lf 855766398478565398) (lf 3178765) (lf 3178765))) (node (node (lf 6375596059) (lf 125351439925259) (lf 6375596059) (lf 6375596059)) (node (lf 35738356244535) (lf 8855301946572114755638) (lf 35738356244535) (lf 35738356244535)) (node (lf 1035953273856082082) (lf 1130507970409906202) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473723) (lf 122057199960106) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740205138888510980100) (lf 3383707) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 9150548914451132366872) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 7896107289032050409536) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 1130525565549002822) (lf 7449960527) (lf 7449960527))) (node (node (lf 11879456909) (lf 1008905279020367883) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488486564) (lf 8855337969871575646252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101190345) (lf 117654858448982) (lf 15101190345) (lf 15101190345)) (node (lf 25233924184) (lf 90169349013516) (lf 25233924184) (lf 25233924184))) (node (node (lf 48929945346057) (lf 1080969471201902603) (lf 48929945346057) (lf 48929945346057)) (node (lf 12148170899) (lf 8486403092794760036404) (lf 12148170899) (lf 12148170899)) (node (lf 6376087579) (lf 1130484879725854732) (lf 6376087579) (lf 6376087579)) (node (lf 3211543) (lf 891797394520850458) (lf 3211543) (lf 3211543))) (node (node (lf 35736342749209) (lf 7379472332187444281368) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015575691422) (lf 9150548930943806783542) (lf 105015575691422) (lf 105015575691422)) (node (lf 65428391780391) (lf 1130514567882424352) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227975) (lf 7453376415266868084784) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3178845) (lf 1900632) (lf 1597573)) (node (lf 123708011454617) (lf 9150395792063801491480) (lf 123708011454617) (lf 123708011454617)) (node (lf 1597507) (lf 1116992771199942710) (lf 1597507) (lf 1597507)) (node (lf 132506789404901) (lf 1130512369261789222) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1206973497100812292) (lf 83572212580376) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11879637157) (lf 7084360466799689891884) (lf 11879637157) (lf 11879637157)) (node (lf 15638012103) (lf 8412724209487914467392) (lf 15638012103) (lf 15638012103)) (node (lf 16175177961) (lf 7305577260705321746440) (lf 16175177961) (lf 16175177961))) (node (node (lf 10403111059) (lf 100061598367755) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 8486529189186280128556) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 1117015860944044122) (lf 1728659) (lf 1728659)) (node (lf 17249018081) (lf 7453376395475658784780) (lf 17249018081) (lf 17249018081))) (node (node (lf 10404224882845061103626) (lf 1008923973604081750) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11437260579116744491030) (lf 8855446060660679245876) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1008928926440472734) (lf 1130500273425743892) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 11006574628) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3391851) (lf 999906875724726340) (lf 2483134469)) (node (lf 12013854883) (lf 1008889885857628184) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 1080973869248479290) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136905372803273) (lf 16845766704) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 385055) (lf 963864884028997643) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 8486322023603420708908) (lf 1400875) (lf 1400875)) (node (lf 1941707) (lf 8265105225299742343240) (lf 1941707) (lf 1941707)) (node (lf 2056419) (lf 96766150443016) (lf 2056419) (lf 2056419))) (node (node (lf 10268876933) (lf 9328869434) (lf 10268876933) (lf 10268876933)) (node (lf 11216124826914795126800) (lf 8412535051706494795828) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 103367511432038939215151174) (lf 1117015860944126048) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3416479) (lf 999880487445659668) (lf 3416479) (lf 3416479))) (node (node (lf 87971266199692) (lf 136347495645195) (lf 87971266199692) (lf 87971266199692)) (node (lf 1414164371814629418) (lf 1008906378532044854) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1859683) (lf 1130512368188047382) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 7453376409769309945894) (lf 3391797) (lf 3391797)))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (node (lf 12148056227) (lf 8265042148516679974936) (lf 12148056227) (lf 12148056227)) (node (lf 1876165) (lf 1080987063388209210) (lf 1876165) (lf 1876165)) (node (lf 1941677) (lf 1130512370872401982) (lf 1941677) (lf 1941677))) (node (node (lf 1695903) (lf 819754091852234763) (lf 1695903) (lf 1695903)) (node (lf 26941055131661) (lf 864785692495446060) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695943) (lf 8486529204579442917448) (lf 1695943) (lf 1695943)) (node (lf 7986798647) (lf 891787498916200456) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782210711) (lf 1008911878707740736) (lf 118209782210711) (lf 118209782210711)) (node (lf 16174686353) (lf 7896071253637961613364) (lf 16174686353) (lf 16174686353)) (node (lf 53332287348761) (lf 1130493675550572552) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 882787996242837526) (lf 3293453) (lf 3293453))) (node (node (lf 10805829787) (lf 126450951569415) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211759) (lf 8265042165009354391606) (lf 35738356211759) (lf 35738356211759)) (node (lf 1603336999258325028) (lf 137999044771866) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3309887) (lf 882798991359115306) (lf 3309887) (lf 3309887)))) (node (node (node (lf 10268778629) (lf 3506559) (lf 10268778629) (lf 10268778629)) (node (lf 30239724199971) (lf 83569997987864) (lf 30239724199971) (lf 30239724199971)) (node (lf 127008023109831) (lf 8486403099391829803072) (lf 127008023109831) (lf 127008023109831)) (node (lf 110620845065368920025317422) (lf 1130525565817438282) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187977) (lf 1035926877187244039) (lf 1187977) (lf 1187977)) (node (lf 8707709976289488437388) (lf 8412679162496524402732) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1974473) (lf 8486511197877514797142) (lf 1974473) (lf 1974473)) (node (lf 16712122600) (lf 7010528436916257636364) (lf 16712122600) (lf 16712122600))) (node (node (lf 48930482233353) (lf 963880277192015879) (lf 48930482233353) (lf 48930482233353)) (node (lf 1482805) (lf 963869282344288308) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 1130493675819008012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326231) (lf 108862389141536) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293649) (lf 8412490000317058220056) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028272) (lf 100062672404534) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400242012121219110) (lf 1130534359092019232) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408201) (lf 111063425695806) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 108864805060676) (lf 548869)) (node (lf 10625756967207516176400) (lf 6715425574329711493144) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 106115691421857) (lf 1008906379203444790) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526567) (lf 1130507971080994852) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1138699) (lf 774702708119928856) (lf 1138699) (lf 1138699)) (node (lf 10847144912193109417990) (lf 9150593950447406153752) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8486466157489704943750) (lf 8265105220901695832128) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957436039342) (lf 138004280361054) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1543675923) (lf 98965375500340) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 1008900880974168108) (lf 7449485359) (lf 7449485359)) (node (lf 16175079625) (lf 1026938369899003990) (lf 16175079625) (lf 16175079625)) (node (lf 2105581) (lf 96766418878476) (lf 2105581) (lf 2105581))) (node (node (lf 88520954929289) (lf 1026930675263766600) (lf 88520954929289) (lf 88520954929289)) (node (lf 169328347742228) (lf 8855401024664405458996) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034775) (lf 1130507969470382092) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277083) (lf 7453340377673756033056) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335435) (lf 3514795) (lf 7305793463174249873470) (lf 1335435)) (node (lf 2885984291) (lf 819738701105381400) (lf 2885984291) (lf 2885984291)) (node (lf 5570650179) (lf 1026926274868150330) (lf 5570650179) (lf 5570650179)) (node (lf 132506789404873) (lf 1130534359494672422) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11611021453) (lf 1035911486239457304) (lf 11611021453) (lf 11611021453)) (node (lf 15637733513) (lf 8412526040109193527340) (lf 15637733513) (lf 15637733513)) (node (lf 128106595131529) (lf 8486529200181396406336) (lf 128106595131529) (lf 128106595131529)) (node (lf 9445818464107210014896) (lf 7305586267904576503816) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1220629) (lf 1026920777309929479) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 8855473077860397006892) (lf 16040583343) (lf 16040583343)) (node (lf 1720468) (lf 126450951569498) (lf 1720468) (lf 1720468)) (node (lf 1157561459784024256) (lf 8191029990041315360788) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 86871821664394) (lf 1035945571368353878) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015642841239) (lf 9150611980239078457396) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 1130525562193559572) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7305703377987562766374) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3285391) (lf 1071984267951456326) (lf 9463472261)) (node (lf 1351717) (lf 1116976278525132824) (lf 1351717) (lf 1351717)) (node (lf 1459205866317692932) (lf 1035945568885194810) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 61030076604459) (lf 1130525564072607792) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187975) (lf 1008900880973791239) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 900814488306401324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1941645) (lf 9150548940839411433544) (lf 1941645) (lf 1941645)) (node (lf 1728691) (lf 9127526408) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 126450682773515) (lf 1237015) (lf 1237015)) (node (lf 132503030849709) (lf 864790088797077556) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631447) (lf 1080989262411546724) (lf 122609976631447) (lf 122609976631447)) (node (lf 3383707) (lf 7305703369191469744150) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 1035951066443415563) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 7379562420672666271798) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 1130534358420930582) (lf 7181492323) (lf 7181492323)) (node (lf 3359031) (lf 1071947978161979430) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (node (lf 12148121765) (lf 9150485864056349065240) (lf 12148121765) (lf 12148121765)) (node (lf 47833655337027) (lf 1117018059967332410) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856929839) (lf 1130534361105285182) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 2214731789) (lf 963869282075574279) (lf 2214731789) (lf 2214731789)) (node (lf 1351104630041640972) (lf 9150449846254446313516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 8855473093253559795784) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 7305586270103599759372) (lf 16577781975) (lf 16577781975))) (node (node (lf 7896026205551422750854) (lf 1035933476472012864) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 864790091615698996) (lf 3959857203) (lf 3959857203)) (node (lf 53332287234073) (lf 1130507969201946632) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293455) (lf 91269800181786) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 136347495776267) (lf 12819095707) (lf 12819095707)) (node (lf 106115691372719) (lf 9150485880549023481910) (lf 106115691372719) (lf 106115691372719)) (node (lf 1062977070778040484) (lf 1130494776672829472) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473729) (lf 111062486171696) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 13288276038) (lf 548883)) (node (lf 123705863954585) (lf 7896017195049270280216) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197630113) (lf 1026920777712959542) (lf 141300197630113) (lf 141300197630113)) (node (lf 135805189808295) (lf 1130525563267301412) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 614411) (lf 819738704125280280) (lf 614411) (lf 614411)) (node (lf 15503515811) (lf 9150611964845915668504) (lf 15503515811) (lf 15503515811)) (node (lf 48933166964745) (lf 8855401031261475225664) (lf 48933166964745) (lf 48933166964745)) (node (lf 24696987758) (lf 6272523563778688778248) (lf 24696987758) (lf 24696987758))) (node (node (lf 1812127763) (lf 100059450884103) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 1080958476085837868) (lf 4228243495) (lf 4228243495)) (node (lf 1080987069697294480) (lf 8855473100950141190230) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 7986864191) (lf 9395961868) (lf 7986864191) (lf 7986864191))) (node (node (lf 87971199107220) (lf 1080973870792310856) (lf 87971199107220) (lf 87971199107220)) (node (lf 99517749035156) (lf 1035926877187555380) (lf 99517749035156) (lf 99517749035156)) (node (lf 6376087639) (lf 138004279689228) (lf 6376087639) (lf 6376087639)) (node (lf 3244321) (lf 7305658340891777351716) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1044943977952362558) (lf 1597603)) (node (lf 6644097059) (lf 819738702179123224) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 1116998268757737530) (lf 14161584323) (lf 14161584323)) (node (lf 15638257865) (lf 1130511270018580522) (lf 15638257865) (lf 15638257865))) (node (node (lf 1417357) (lf 1116976279532273688) (lf 1417357) (lf 1417357)) (node (lf 15637815433) (lf 819749694074175532) (lf 15637815433) (lf 15637815433)) (node (lf 58829979607107) (lf 1035933474525855808) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 87970057289736) (lf 811059) (lf 811059))) (node (node (lf 1243006692703223812) (lf 100064887128118) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 62126769446959) (lf 9150666019036560490540) (lf 62126769446959) (lf 62126769446959)) (node (lf 1761367) (lf 136347495776346) (lf 1761367) (lf 1761367)) (node (lf 3219847) (lf 9932832788) (lf 3219847) (lf 3219847))) (node (node (lf 10403094669) (lf 126452897726554) (lf 10403094669) (lf 10403094669)) (node (lf 855784546461073558) (lf 1080962874132480052) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288929) (lf 1130493676490096662) (lf 6510288929) (lf 6510288929)) (node (lf 3457325) (lf 111061815083046) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3441009) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338053) (lf 8412580072309605793816) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543875) (lf 126450683035706) (lf 15369543875) (lf 15369543875)) (node (lf 1630361895557480490) (lf 16845946950) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 94565113888779) (lf 1302667) (lf 1302667)) (node (lf 783720904639398026) (lf 1026915279751823404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 109958277054536) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 7231979435594699227144) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546404981246148614) (lf 9329000506) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953460909) (lf 1008905279020417076) (lf 12953460909) (lf 12953460909)) (node (lf 999917328870719638) (lf 9150666050922397696102) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260681) (lf 122055857782806) (lf 3260681) (lf 3260681))) (node (node (lf 6375612447) (lf 1117015860944044043) (lf 6375612447) (lf 6375612447)) (node (lf 1548469) (lf 8412580088802280210486) (lf 1548469) (lf 1548469)) (node (lf 15369789603) (lf 1130496975293464602) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 104465013653546) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133852274697) (lf 3219847) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369412773) (lf 8486466127796380549144) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 131948912394298) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960551) (lf 1130534361507938372) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288604689) (lf 98965375369268) (lf 3288604689) (lf 3288604689)) (node (lf 95119232770189) (lf 8412616112101741101100) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695945) (lf 1008923970718351446) (lf 1695945) (lf 1695945)) (node (lf 206716307161176) (lf 7453178237092054122508) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48929945346069) (lf 105560230330379) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959840787) (lf 900818887560986676) (lf 3959840787) (lf 3959840787)) (node (lf 12691900403601495359512) (lf 1130525561388253192) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3227925) (lf 122056126218266) (lf 3227925) (lf 3227925))) (node (node (lf 14966841503) (lf 6715389545532692463640) (lf 14966841503) (lf 14966841503)) (node (lf 105565935550622) (lf 8486466144289054965814) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808365639) (lf 1130507970812559392) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195205) (lf 7453340386469849055280) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 13556711498) (lf 1138821)) (node (lf 12953329809) (lf 8486313005409049673752) (lf 12953329809) (lf 12953329809)) (node (lf 9445602264933595480224) (lf 8855473083357955145782) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9076843046387410583718) (lf 16845684774) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1663115) (lf 900803497686532120) (lf 1663115) (lf 1663115)) (node (lf 127005875298467) (lf 9150666008041444212760) (lf 127005875298467) (lf 127005875298467)) (node (lf 1477229061188665352) (lf 105560230543424) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 132507192074417) (lf 5534689829625983565832) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 864791188308672523) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 1008900881645305900) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 1035951066443415642) (lf 5839151123) (lf 5839151123)) (node (lf 210014640521278) (lf 7453340366678639755276) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1269787) (lf 117656804606038) (lf 1269787) (lf 1269787)) (node (lf 30239992635415) (lf 8412724202890844700724) (lf 30239992635415) (lf 30239992635415)) (node (lf 123710025162959) (lf 1130493676355878932) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211559) (lf 7305703376888051138596) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3424615) (lf 127556100227134) (lf 2483101701)) (node (lf 12013838499) (lf 900803493190123544) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 1026930672914726970) (lf 15235342531) (lf 15235342531)) (node (lf 136904835899593) (lf 1130525563669954602) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385041) (lf 864785690750451723) (lf 385041) (lf 385041)) (node (lf 127554490237064) (lf 819749696221659180) (lf 127554490237064) (lf 127554490237064)) (node (lf 99740291233317385788735498) (lf 1116998268758081600) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 91268592222216) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 117653516009483) (lf 12147925139) (lf 12147925139)) (node (lf 62126769446929) (lf 7896026217641687826484) (lf 62126769446929) (lf 62126769446929)) (node (lf 48934106488855) (lf 8855464099248444571744) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 891794095985967124) (lf 3293443) (lf 3293443))) (node (node (lf 12684894357) (lf 9060565082) (lf 12684894357) (lf 12684894357)) (node (lf 1107989974220062870) (lf 900819985864540214) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 141302345490593) (lf 16845553686) (lf 141302345490593) (lf 141302345490593)) (node (lf 3244337) (lf 130853024677926) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 9150449835259330035736) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369576645) (lf 1026943867054456890) (lf 15369576645) (lf 15369576645)) (node (lf 16175177901) (lf 2056424) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433735) (lf 1116987274916986924) (lf 1433735) (lf 1433735)) (node (lf 95668988559498) (lf 1116987273641410604) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 1008916274808094792) (lf 7449731143) (lf 7449731143)) (node (lf 974935) (lf 7305793433487435923464) (lf 974935) (lf 974935))) (node (node (lf 100615985504407) (lf 900825487650652224) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833297) (lf 1080962874132086836) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076798001593970114710) (lf 1130485978969063432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 8191210135125922136086) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 1080989262411497483) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244527) (lf 9150449851752004452406) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876069) (lf 1130511268944838682) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 15570649130) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9740205143286557491204) (lf 3408255) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 1008889885857890328) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520195) (lf 900825484630753344) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960495) (lf 138004280164422) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187981) (lf 1008905281906409524) (lf 1187981) (lf 1187981)) (node (lf 8707655931444491223180) (lf 9150485875051465343020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16174932169) (lf 1080981565830021206) (lf 16174932169) (lf 16174932169)) (node (lf 140754200477928) (lf 1044925282898968588) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 18143619751945) (lf 1116998269764829248) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388643) (lf 900818888634728500) (lf 12282388643) (lf 12282388643)) (node (lf 6107586635) (lf 1130485979237498892) (lf 6107586635) (lf 6107586635)) (node (lf 3227927) (lf 999883785980543002) (lf 3227927) (lf 3227927))) (node (node (lf 53330676293663) (lf 7895981166252251250712) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 1008906378532306998) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 137999447425056) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 1044943977012838448) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 15972810840) (lf 1204359)) (node (lf 123708011454609) (lf 819738698957897752) (lf 123708011454609) (lf 123708011454609)) (node (lf 4765294659) (lf 900825483422728250) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 1130514568285077542) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 9887652990688889487364) (lf 1008889888475185176) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11208532105) (lf 7379508371979579588652) (lf 11208532105) (lf 11208532105)) (node (lf 13490512009) (lf 8486511185782886891584) (lf 13490512009) (lf 13490512009)) (node (lf 16175177905) (lf 666607517547266056) (lf 16175177905) (lf 16175177905))) (node (node (lf 12013723795) (lf 100064886997046) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 1026915280154820652) (lf 12819226795) (lf 12819226795)) (node (lf 14430134467) (lf 1035953265466703962) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 891789697939456012) (lf 17249018049) (lf 17249018049))) (node (node (lf 10404368998033136959498) (lf 1026938369496236043) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11437512784544503578662) (lf 9150593965840568942644) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269340830) (lf 16845537300) (lf 123160269340830) (lf 123160269340830)) (node (lf 3162411) (lf 15570599972) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3441003) (lf 1044946177512521798) (lf 4630618117)) (node (lf 15235080355) (lf 1026904284635545624) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1117002666804314170) (lf 1613893) (lf 1613893)) (node (lf 16712081641) (lf 1130507971886301232) (lf 16712081641) (lf 16712081641))) (node (node (lf 647199) (lf 963864887586111532) (lf 647199) (lf 647199)) (node (lf 32438747504683) (lf 819749697295401004) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663117) (lf 8412679177889687191624) (lf 1663117) (lf 1663117)) (node (lf 2056403) (lf 104462731952136) (lf 2056403) (lf 2056403))) (node (node (lf 12147957909) (lf 123154631229498) (lf 12147957909) (lf 12147957909)) (node (lf 91882494649641645491191824) (lf 8486322028001467220020) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151126) (lf 9150666047623862812768) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 87970996813846) (lf 3449251) (lf 3449251))) (node (node (lf 103364831690900) (lf 136348770959450) (lf 103364831690900) (lf 103364831690900)) (node (lf 1414164371814629402) (lf 1026920777309962294) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6913040483) (lf 1130514567211335702) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 1044943976341749798) (lf 3424565) (lf 3424565)))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 15369281699) (lf 8412616101106624823320) (lf 15369281699) (lf 15369281699)) (node (lf 1613957) (lf 1117015860944044090) (lf 1613957) (lf 1613957)) (node (lf 1957999) (lf 1130514569895690302) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 98959939239947) (lf 1695919) (lf 1695919)) (node (lf 24741897609229) (lf 8265006130714777223212) (lf 24741897609229) (lf 24741897609229)) (node (lf 1827023) (lf 1026930673317609544) (lf 1827023) (lf 1827023)) (node (lf 7986667575) (lf 8191246156226359771144) (lf 7986667575) (lf 7986667575))) (node (node (lf 6715326495144419672198) (lf 1008911876090232843) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607889) (lf 864790090541957172) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426882121) (lf 1130494775062216712) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 891795195497594902) (lf 3162383) (lf 3162383))) (node (node (lf 10805829783) (lf 126450951569419) (lf 10805829783) (lf 10805829783)) (node (lf 4362592311) (lf 8412616117599299239990) (lf 4362592311) (lf 4362592311)) (node (lf 1603336999258325028) (lf 1130525562596212762) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3350935) (lf 1044943976610185258) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13490004101) (lf 3539327) (lf 13490004101) (lf 13490004101)) (node (lf 56628540137507) (lf 1080947480969560088) (lf 56628540137507) (lf 56628540137507)) (node (lf 7896134315035445444742) (lf 900825485704495168) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192058063) (lf 138004280197194) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587985) (lf 1035926877187244043) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 8486466138791496826924) (lf 1433647) (lf 1433647)) (node (lf 1646737) (lf 1008923971389489238) (lf 1646737) (lf 1646737)) (node (lf 17181909224) (lf 7453250294686092181516) (lf 17181909224) (lf 17181909224))) (node (node (lf 10330573015638421454868) (lf 963880280480464968) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 29140480991253) (lf 8265105214304626065460) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765570287405265141786) (lf 1130494775330652172) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490073) (lf 111061412429856) (lf 3490073) (lf 3490073))) (node (node (lf 10625612834976808763408) (lf 8486276976612030644248) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926223028256) (lf 1080963973643976758) (lf 175926223028256) (lf 175926223028256)) (node (lf 13208400238163494748198) (lf 1130494776941264932) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457353) (lf 12751405118) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p38413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36928b7cb270cde2caa468ce59232610f48ab9125064601a48b781e107e20fd41d482951c7a36141fb82dd00121334466810101c12336468866f119945be19187050e02106c1f683f1072a0ea40f781e71c7a02346db916f054e395a004c08d05ba03a40045195a15a39d28c9c43d22ae449471551918eee052a8c7cdd9215a376a8c6c0710006052a19fc33f018546263238e50a2cb026c19c8757213f21bc3da443d887a0c8c04891651cb21c14380909f038e07bc0f581e703c2106c1f68395053e36dc8c48e3ca317460c0615189a2da45ba8b3d1670185461e42e8776a30b32d43378cb0a3071ddc8bec85d0ec545be6b2805f060e03b46f68dd322de05c408791678eca42840a5509f8646459c21e809122ca01a472c87050e020fc41fa80e107ee106c1d481ab213e0b648be433f8ece0cfc3dcc7390f7145f68be9081230346046ef81d91b5546060e881d51b8545f68be8e3ca2ff001c238517da2da133400480ed053e45ee1508d7080130c1c19c911d0f66002402f80630e5636cc6de879f215a0b243238dbea2db022c0468dcea13f08cc02887050e061b0435f86bd036a0e340928279213e0a848b5c44f0bc910f6191809122ca01a472c87050e021b0435f916b22da0fc41fa83f70752459c20d80e1035606d4092917b1c5636dc71e8dd3061a074404584cd0d7e1af402f911d01da359402384db09ba427c262843ca2f738f48bcce0505b638aa8bbc805096545d64368772a2db38148b68e3ca28b017c8a2517380be00dc075817122e301c488bc0c3222e1d228b6ce59064602448b28e2b044e07840f381eb03de071c382870305ea0b6c8b6516f9b6e395402f84d9018545b66db805f22da12fc728516d861a02342698647161a0b243d0872f0ec2030c0778dc90afa37e28b5c70506461c04146916987da0fd40f0841aa2cf1c1438080c901e64432704ce091aba1234705516584760b5a8b1c5ed08e9456e1ca83f722b545862a68160a2bf0c0c03080c3223a1d8c1fb873307da1e641ca8280a26f44dc3ca515d86460ed28adc339214e0a028acc86f0f05455e382870305f20bf404a831f22a5455617e9153846a0b5a8a8c86d0fe5453e4378760a29b078418c840907e1452e3c58200a287043c02f9142a2930fc407083f7099a07fc06191170f15444636086b500ce01a41da9110a28f1cac3a48070a28b043c06191438ebe1d843b1872b0e5e1ccc3c587830eee08040cf8587029945060f39104a27f04540af513d850244ee3bc88470f3544e60a580710ee644de4368748a26b21bc3b65133854a3a2a898c87510ad449604a9124a25f12fc6c85099812e4262896c77b04560a04895c7390f3944a643b883d90e220f2893c79d01861ce43b35125863e0b4a890c0932241448e1158280a24304740d3511f8c76179288ec3392237030c88cc7b3222f21b43af511589aa1344889ce79215a3a02888c0d501ae0fd2887c0c901960fd2428c87b0d221d063a08850a21b106c1f847478d9a1d1c38a510b88ba1792884c6bd0d6a0a54309510788ae1492882c093034d419e366906687df1b3437843ed87de036c1f65103864e1a2c880c0dd07e143fe381870107ce0d6c35387cd89c21a2a3a2c7450f99432686487ce847b08f411f86c88c5718ac37b50fda1ae1d1e3a38872a1f705641da50f98d9e1bba87bc6cd0e2d430e86187cea1eb0d9c37990f3870643c643087bd90e21ef239fc8630e7e1f941fe47478e8e217c37950ef8db611ac29e50ed86e20e32868c1ef21a20fc2875c4530a4943a60938382a1cf049c29350e58dca1dfa871c71b21c318fc37c46258e36189286fc6cd0de5437632186fca1b7427401850d98e8e1f8286bc6d90e2d43560fd83fea1a70ffc1d087e10f8f21d43e350d181be168a867c519219b04ec29347bf8f7e0ffc39f87e4a19721cc864c8750f75431e1b28382a18b05241d0477f8e3e1bea3a1c7430efd430e43a885e8c4b189437b463d8c7a1bda860c73f0f960e82406c87510190d7e43287be869b0d7c1a680e0a17f052429f50bd8d7a41c2167c31f059d42ee19b81f9080542e618e82d0a16f1c7437b50b5888e004c3f6886d0e5142ce389868f216321cc43a884aa15f1b641ef839ea15b025c2718433097142ae38e86fea1530cf4853c79510da1eca852c0c9019a16820c4c06501f2062404250a38fee42864238778a13f034c06c8030a13b08dc11c86c8a13701ac271847ea133139425c509789da038284ac6b70d861542849c4df21253c9e79e8f270a6e3ce2849c1e30b39424638f86fea11f1b8437e508da1024212845c5b50aab137c287454f8aaa1ae42a750898b721c32843c5b30e1942166b5857d1add420e2a8854f0dce167e26e806b093210ac240459b8b3e03742cd508183c616d483fc4df0b4141f603284dd093e120283dc06501fa1294042507989ba127c23f50778da615a4379507587a21c32839c6bf20e30f2c386506f8de2176c836c86120d721c441550698d7e142632e870c89eb13d428480e0a0cf1bc438a906590be418e43a8872a0c31b442b186f2a0bf1c7437d505d8da61bca82dc51b0a3a00c282cc6ab0701415e1998692a0ab0dac1ea83bca0a708ec18e829aa0a341442ad855f18f1414663a8565190d413e8278bd90aca2faa827c55b0abe2f72826c46b0925) (ReplayFast.packedGroup 6 0x1cac39787b30f2e448c1ca83ed07ee19a419d47338d6644c441445f5816639642fb85f10bea0cd432384d303d644848b68e3d0e061c040ea857d0cd234b4353863f0c6a19046978d21199e1ccc076873d161a27746b2473d8d7e0b6c2ed882b0e7a1ff424a8845887e1492399c22b22be0b6c837433583d644848b680b31cb238f4183843d1c26373c03085f71c6242b461c88451c6638dc26981d50afa030c3af87610ec61cac39787330f6620143cc833505020e541f683f70cd20d0219ac5f71c6242b471984d313c902ce0f591211cb238f4183843d016642b461c83350942384c71b8dcf1c661364734484580ce038c07780ed01d237a46b088451b0139a60f58c391c6e15f40ea808f00c2448473480c301c603b46b090a9893e4692734c08f00c21d843b1872f0e6620143cc828313cb004425844a1812a0c7c16982d7236e096c15984a113bb455c0f580670e0a1c0c380804701e20ab404282f5030e0c7c886433583d602cc61c91211cb238f4183843d066a27743238d4b1b9a27947114d4b811a018411591a7059234663cb886f0f41279672c843d1c7a02cc0f5833513ba191c26982bd011a0c1c38287030d7a1ad40ea857d136a349c586861305ea0ab44f280c30ec61ccc70b8799234d27960768d6493bb02340f58c39215a44840338ddb1c3e39f40ea822b09b2457c07180ef01da03a46fa8d6b1b1621160c380470b1b127c0424335811a30e48569121060e0b74422868d06660cd42c68ddb1c3e39f40ea8061234e136489348cda2fa1e622c6c4d30c8e23342c680611a9626d22c6c4d30c8e233404687050e0246ec2c687330f32469c6e68e2501ee13742be849d0a1e325c2c8c21b083516363b180c303aa16340e785911a32372410d8c96919b02346c68e2300c2469c26287971cda1cbc2109176908b30e48908307119a134c323867d108a1ccc3cc89dd1c4601848d349dd8e061c044f286a70c5227747348d2693cb27946968e69a34e352e2be8dcc919b0b740468c39215a0c1c6c58e1f1cfa01848d384d90f2e1e6439787330f061d8c422867d0586233261cc4e92325233685691211bb60c1c26e91931cfa13640ea80c3033a03bc0848df5036a3692059c1eb2242396471e8307087a1c0c38086bd0d6a186c05991bd22c242a416d88cd1a961a9c25f91ab0c8e0b0c7388e0d18720ab46b584c5091a39a28d5d1bf2356349c33e88450e661e648d38dcd0af6387a466c08d23560c1c3828701235e0ccc19a82c3195e349c33584bf119a030c0cc85911bbe4686840841a919b02348d587610ec61cbc39988050f32469c70e88cd1c3d352e8d08d4aa15345848de808d087a46ac0f591211cb238f418390a91b9a08ac8d387970e5e1e841648647097e376a854d1bd22c20234059843d23561ad435e861b03d6448472c8e3d060e03dc25f91c11c3e08ac8d387970e5e1e841648663234a42a28e0c6470af6349a854ce1f1ad6469c07690a8a2c307ac8908705038202cc0f58e3d1cb245848e084d909ae420473a516180ce1afc35a80e301da03a46a99081030e021400c9160a383455c8de80b3087a1ad435e861b1c7a470472c516f8cc645ba8e0d1ab03d6448418387010d7e1ad484091bb05ba2c2c57886fb0a9a2ca457f858f0abe3a0a8ddc08d1afe35e46c691bb234d46f621e91ab1cb238f418391c3236e384c7188d6109ae03b48de8d812382472e2478e34a39307248e3c0c3013a47163af886d0ea946f68e1843d236e358471891bd091a131471751b7812a0c7c16991b722ad470e05981eb224203f48d251af8cc631a28d2c0670e0a46940428187030a06fa8d2c705008e01240e140b3887a46ac72c8e3d060e12248d29157224a02cc6c08e131c6203a426b91c1235e35828e0c03322fe01d4141874900221cac3f98470816746948ab8489087a1ad435e861b1cb238f418380b3235e13f48e082dd164a198c59351c1a35635fc6c48d53234e135c8bf40b381de03b40748d7b1aa6420405951a5891210f435a86bd0c3607ac8908e3d1cb246bc8db916d237a12fc18391bf234a03bc0768d5b1ab235ac84686471a4d46fe26984d71ce146968d591a51c3a376473891a70c8e1e646348d270e6606648dc51a5a37e469c3ce917f0e7235ac3fc91a4a37f373470f8647084a31a4693847103321fec061873b0ed145fe3ca879d0e561ce43a487f922fd46f621e91b72356396471e83071c2638c46b084d701da12fc719842508e21fcc3fc872b0e721d243ce8075000a0a0a8ddc79903aa1ccc8dcc763018546de048831f05a60bbc158517fa2fe01d28dac0c308e21d8c42e87f4a3670bbc16951b1894e14928d7c6bf094a14928d6c79d10461fe28d5c06100c638728d4c2830173088c16b40b39caa02cc18380b91c2e469e1158282817302e4059879d0e721fe4727848908e211cc20f8533094a39aa8d2c42508e1468e323857d096946861618c6aa33f1c1438086c10d6a0ed420d83eca33b109429d8474a33700ac16b5199835637aa8cbc21b0b41464e2a485a4a303134c26b88d19c8642b472048cd884a12ca21ece59064610f48ab919311a2071c1f883f507520a5471e87010e0a106c1fb81c7016a0c3404680691b0a0b7446683390f661ed4395872f0f3e1d5c8408101230203840d484db0136001401d82c90c8e)) (q (ReplayFast.packedGroup 6 0xec41528de0a41b0f8c1ed8bd2a1b30ff43e7d0d90f9d482e89090ff0d821ad41d9920b069e483455f520b8d821ad41d990ff24162f4c906c3e31c99482e87f83db1c9943fe36086b515a60d3c1a18c2b21fe374c89083b3241943fe1f881e71ba50afe36086b5057e43fc90591f51ba644848ff81e707e20ed41ad829518de31a434291f0a41743fc15f920b1ba5484e1ef8bc2a4171b0435a912107662f0c909920b1855484e4a5894f18a21c14380841506920d640ee80e10436316c2c4920f89be395287fc2bf21fe483c6e95211a1e20e02907d1210e0a1b0435a870108260ecc615920d9786482e1ef8e4ca3ef0d043468682a1ff43fc6e951f383d60ed287fc2d9224a43fc71e42bf85b21b0435a82bf0f9e21d43dd91f7224a374c89091ff21fe0ed471e81e723fe0a548fa83f105b2449435e8703053a0a941ad85e70d0a39648f9920504a23504904c6691a8d481e36b858b0e2d47de8fb8e4ca40b0d9c1c052038bea397a900ce5f09a6399a8fcc09323f147fe8fa91fd83ce0fd28fcc2d505a600ac06d9104857f0afc8fbcdd307c60f4c1ed91210e0a1b0435a870107662ff45e984150436160460342bf877e0f041b7836b06ce0afc15e91f923ee37546b391211b7247fc6c381af035636846f7816b224236e40d58def039606bc6d0805f02961dcc3bc886d108e1dac3cd91fd2246010470c829f1c0d47fe16f82dd1c0e0aa471f51f9a3f2375404991211b7248046f781dd034e06ac08b8d871b4203940b691fea40344846dc80eb02e247fa890c1e5224147fe8fd805d00e21d243a5886d10de1e543b691231c3247f46c382df05ba381c14e8e3ea3fb06bc0968da0a3f700cc01a8d87035e36828fcc2bd23ef374c8f9d1f503ce43fc8f983f0a3eb0c9c18c8008a3e7079c89091e30e0a1b0435a8e3d06b60d241fa838d076a0a545d78685175247c63348e58a1ff079c89087050d821ad4380832b00120c9c1fa83f1076a0a5420d8685035643fc1508d7ca3df0dac1f183be9aeb05c40b68d95035635d28f6c32709c21a54343487390ea21cc87b51e586ce0efc3e7887510be1bc28b4cdcf0c8e376a842d0851ab1163619587050e020024193916923ca0cac004832722221c1436086b50e020ed40f583f1083647b4275868b0c060ae415980f9030e012c2c651ed89c247ae35e86b523d31a2c34386290c2d479e27080e0a3cb0cac881c009064e1c143809103083607841fa82950d0a1a5487f510387da0a5488151db80be38e4180872f1d0e13542688d6923b639c239cc4d509a21ce28f1c1172281365e6cb816b1b5d47861958008a3bf37d40e58dbea36f0d9c8db510da21a36ac0e48daca3bb071c6f481c90396373c8908db2a37b0b24061914f0f4135f68de8d7d1b01476e85685f51b7a00cc8ecc17100e1475e71990ad1c61457e04a831f05a60b5c16c822322bd47562fa91d3806602728e8c06122460a1c2fb8e30a39f21743cc51cd9b66366c6b091c382da052a8e0c0ed01d2354a8dec2e105ba38028ddc78f233f21743a649dd80c22772879c6471c3d26d626984d70e73387c8568e1c8167017c061918302a5002621e8e591c7a02cc87987390012387a395c52f0a7616947114009a15a387426b8db10d821ad41da919f07da078419a83f701be0c7c4da8e1300121caa39cc0b31cb238f4183843d0d821ad403083b5233e0fb419a80d101be0c7c8dd90ad097200b420e842d228246f46de8dbb1b66135c2fb91a70f3a1ce43fc8471091637028ded0ad07ee38ac7278dd309ae074400484bf1b0946ee8798e50a36f0e0486483bea35721d43e751978bee39da8c9c1751cf546162478e7aa2fb03741fa45f5a15a17d28bbc0ef01da356a8b0ccaf0cd24612898c381223743c4378510d839607446e4509f8f42427c19e50f3816636dc21e80b3233e0cd406f81e10d6a1b041da83ed21e607648cb8e54a1e710f4059919f066a0c7c35a86c1076a0fb41fb8e5909a638f435f8e2b0c8e00246c281ab1ba6420472a857d1ca61544734c53519e935f616d8d7c831301240c449dd806a01c24dac1d9232e388a3cfc367094343cc37843358d821ad40f083b507e902ce21e8e5901660cd42508e4f0bee385a19dce1f0bee39c219ac33506751cee43787568e5f446c19e472b897e35fa19dc43d1c2d0cd60f5912101660cec19a916d0e5642b4728472b9cb217dc11580611c7a0c1c738873b10560b243cf87a10e561cbc3d9879722460e541f683f7067203a42fa482b8cde396239dce590bee38f416e85f5897e36222f8c395224517be6e68ddb0bee42b46ec433b866a07ac890916d016617b471e843d1cb2134c32385ef1b9a01842fb8de11bb20cec16d8dcb055a35640768067093a13742cf84811bae107401c8ddd0966124440580750e761d4a19dc22b00c20cea2f7ce59066a07ac0598e3d087a0f4c2f8912122da191c2fa8e23187238742f786470af61c14381882b048e0b6c17a8b0c8beb134c2f683070e061c0435f81d50afa19a469686a70c8217d470e873d8b3e14922fac9b5084a12dc402872f0ec2030c07180ed234a357a2f8ce59066a191c0f5912122da02cc71e83d30be217d439e82db0af620ae38187010cd234b4353863f0c6a34bc69085db21ee1ff683188288e7b08ac030864706770c1c164879f0f42) (q (ReplayFast.packedGroup 6 0x39da6c4d26d03ba079c02e8e090fe621b43a48d89006e38348ec8dee9c1b362401b8e090fe621b43a4924d24da077402e8e0d1bd2476607591d8a4730c4c71d4e0d9c121fd442e876303ba071c0468e0ca3b7191c9394d899c121fd442e8763249a07740f381c71c5636240468e0d1c0d36260f3926d249a38ac70487f7108e1de43fa885d0ec61fcc43687490eaa0e540cb82bf03ba07a489081c701ba036c06a806d04660a6c14e82a11b12394404786471cb21a1c306868d1c1a37bc9328e3f01d60b048ed4e0d80ba0c2c6f680eb0185382e1fc83409b1349b40cb82bf03d2448403686b50d7e42b42ab8e0b097e14ec6c4808901ca474a705c7032472077489087050d7a12fc25d82f90bca09e40e281391ada28e44fb82c31c553826936927b24fe38241508e569c130374067805d00da383485684b91c161074216853b1c1211ba93fd26d00ba079c1ca927b22c6493493f8e2aa2c7037406d80d5019e397c85684b91cba00bc20e853b22c60a6a93fc08d24da07740e3830b22e637b293dd24d032e0afc93d927d8c8e38aa93dc39524da017493d927d0bda467472c860d1c9d49f606e80db01aa0a6c34582331c2149ee047924d24da07740f381c701ba036c93e868b011e493402e85ed233a183472e8df324f638c293ece671bfa38ec93dc30b22e549d62468470a4db44846db526b9b8a48a606e80db0c0a1a2a05dc1dd03d2079c89081c701b6017405d92291b5a36e46e180eb061e499c936926b01861d8c42e879901b6033c8918281017236ca936d12103ce48a46dc830f03ba36b407580bb0d821ad413d83b900ba1c1438084171b6a0fe448b921ea4530774036926d245248c607591771bd548a605d81dd03d244840e3805d24ea0c3c89c922902e236546fc81af1af6022493c879d104648c293cc0db019e448c14080b91bd144e602e918d10461e74140800d000a44e2936c0bb03ba07a40e380db019e017493a830f24f249b46fc8171231a208c3ce9123050202e471b518d80ba1d443bd918ca4f349d418780bb03ba071c06d805d01d603946bd81af05da36546f4816d020e448c89d814aa4db49d418780bb038e037406d805d24da211c3b2879b05020a1c00585ed01861a2c93bc4d9222949b693a80bb24da161c93b48cd919a0a1a93bc1dd01ba036c38892739bfa49cc343526d8f2249d405d912103ce1b0435a827b0772077406e80db24e21c445e5926d06b61a1c6fe52758176079c0ee81e9038e01748fd8def1cc603ac0b880710e921d34436885d0ee61e3c0a8858b040149ce6fd86971bf949c61ed8bbaa4df37d48568df28b0f1e443bc81c700ba05c40a8858704011f6e42387daa4db071c0b881fe817702ec0ee81e72242017438287011b5a36e4075830f24da105c93183f9243e0f8c499521fa24207746d681e71b720fe40f48dc324ce071c06d80c30ebe21b43d983410d1a487a936d12103d2370c93381e71b720c3c0ee8dad01d6071c06d805d24d6030c3af886d0eaa49b48e98d76a28f451c3af526da24207a46e1926703ce36e418781dd1b5a03ac0e3805d01b649ac061875f10da1d240d78d93006a05dc038526b811a02246d9926985da35da933c4d109aa36fc8568dbc817707740f380db00ba0e648fd8def01d605c403887490e9621b4437875f0ee61d5c93280bb06060c2471f8e2d23f20bb416c809b1b0d49960f381dd1bde05c407581e91cc6071c02e92651b42041c0a6853b1cba42b472f808f09a2030a932c1e703ba37bc07581e91cc6071c02e81af1b0e022406184d109aa475472f52639c7e0e646da5261863247f292fd20b1855453e00980c3229e1cb23d3c8230f4d49767018e29012a454a92dd25b1bc5492611a9248a4b70eec71d47f190ba1fc292cc23505f11fee3ef87fa85db024417682d2a4af1a5c34351c5a38a030a92ac7610185494e07580e51bce06ac6bf52518212041c6e691211b61493e71483bb1c7d493604a831ca49748942015249812a0bac16a522982da48a26b6cdc11ad9491602e80e52489491e0b68d9ea48b026c0399243a33e1d62920c10f029548fe0f3831907e148f604682c6a477441408b81c4a473024c382801900aa01440d381dd038948de1ed83fca46b0c5416b5233a2421b0435a818b23c60eca918c7670eba030c26884d523aa37d2917c8770fa321c43e8522d80ba03ac0e581ff0296461c3c7522b908e1e926bac705220a045c0e28099224235d46c9922982ee36b2913d14d1ba1489643187e4863b08ec18e82d6a4471e9c009922190461cda90fd12101ba07a43438dc30e22371a6fbc047038937066e08dad02fa355a6e0c17502e6356a6b6cdc11bee05c46b6521d8d361a1a40cc8711031218e4328862a4371d9c06152199baa44846dc5217a29a455a90acdb710fb44846e948139026209c43e51ff82d60e0a87fc36707050afe15f90ff1ba647fc726521385ae38b28ffd1210e0a1c0490991ff0d821ad41d952138d821ad4906c3b324170fdc9069212a3ff104c8f8d20d1855440e0309123050202e46e750ff857e43fc2c68dd0a1ff1b0435a912123fe440c1da42bf857e1b0435a90ff23ea374c89091ff03ce0fc41da834f06b60a54595868523e22c9287fd0ff0d821ad49058dd5242e0d3c90a920ca42f482c6ea90ff0d821ad41f18abf242b) (ReplayFast.packedGroup 6 0x36d23f6c1511b620c248818dc324ce02ec6d5808b038e036c02e87ed1b7e15f432387111b720cd46d680eb01861d844378783100a36ee25b800f033d1fb606e80cf00ba42b425c8dbd083a10b42fb8dbb0072123423887f310da1fb4223525181ba036c92b510382a207b46db439781b6033c111822b05ae36ca0a8c6c10d6a051c0a88e17072e49b41e983990772440c94183d3028e02ec0f88e55021e0e6418780dd01b6033c02e925107764a2c14382810bda088c34582d7251b1c4471d528b838e1e74411877b02a6162c2c7828504222fda944c4d309ae49ba941c3992506440e18780bb01ba036c067927122061e5443687b30e22378c343868d251237440768340a513037406d868701761a5c6f05251a4a22eea936d26d1c994a1e3238e2ca50b0c4402e80ed01861d7c3b1886d10ba1ecc3cc834105061a3433085ed22c149ee18180dd01b61a2c34385ed0d1a0a0c8538340a4db036c0a38151066a37b292ec2d71bd110a632f8008872f05440a380bb01b649b41fd83971baa0cd46e443fb83c607bc6f7439781b6051c0a8926d250a0fdc70b80dd019e49ec944839706060c24188928724c50e6e240848900e90e5e944839b072e484c087814700ba10a4141879d10461fe492e8e5f09a20fea92ec0dd019e42b425c8e5d083a14ec26a84748853037406d80d50d6a1afc2f6868b1cce17dc7328e5d093a154424243fb8116071c02e87670e6e030c076925d07f6004c3f184270852216643888590d654a2690981c700ba4a24140879d10461dec92081751cc14a2606e80db019e0c0c18483111c7e4a1e7168e67250e0b4a93dce1702a2051c06e80db066a0fb41ca927b06060c241888deb1bd237f4892928786a61a1a93dc05d028e071c036927aa50b398c19a8df8a4db385c0a8814701761b0435a83d30772482c936927125060e6418781c701ba036c02e928510461e7414385ed0cde1a2c744528580ba1dec92081751d054a0e1cc830f028e071c02e806d03c649ee6b692410ef2211c3cd9278a4e3377c0f18dc8a4db0e6493883db24a316140a386b50d7e163c2a88bb8a2870f7c938428597960f8c611415182a2494470b8701050a0e541f6870503e6106c0f7817101d602ec0e3805d1ba6395408791431c0a48c43a4886d0ee6053429a8e52a28702ec6e9808b02e203ac0e3805d249238ac0ff914306121e44061884709a213543ad91d51ca148c602e9230a4a305440b880bb24a249ec9368dd4a4f7071c928927b02e203ac1879138a4f7494405d815102e23734936c10f245949469288e16a4a7043c0459253033949461cc8e4c82a30fdc0a8839507da49441cc926d0176375408781f3028e07c40b880eb038e017492e80730e9221b43b9814d0a5e166c2d3927aa4bb00cc01c925d1b0d49ee07581c700ba01cc3a6885d0f1e0802909c0db019e088c1159212a4db12249368e5b09223982936c0bb1baa043c045817101d6071c02e926d029a1dcc4368755098a474c6c3526d81ba03542978e610a6e3974215847ea4bb131472d52538f0a1e0c42e886f0eee1e340a682010a5e169c2cd525187ee05441ca83ed07be3862918c03700e1476e019809aa3b305c40758303227136262f6868a8b0f38ec9248e1082a30544142c70503e602ec0e0805d02e2071c2c392410ee621b43a48779108e1e6c0b880eb038e037406d805d227201c418183090622001401b925d050a0bb42f6868b1c75161e0b880eb0176071c06d913906060c246e882ed1b9d054638281f3017607040b880eb028e071c02e8dcd0116043c92087790eee211c42e87650f0a06740cf8151097e387a0a8c08b038e1b0435a857d1c4607bc1dc8e1924160f5c25680c28177071c06e80db019e1b0435a912103ce07a40ee80bb24da36240a883b924a638647118de71c1a476470991f905ae0b6401784b91c3e023c8ed83f924e238542c382ed108e35fc3ad809aa3b705c4706925303fe48b43c89251108e36643ad81af013635fa0a8c0dd01b6493493d91db1c1205428edc08d0112023c8c8cd81231712fc7194151a49a362493681dd03ce071c02e81511c5a37a4075817123b6030c3b1918b10ba000c8c851dba49a037406d8313060a38ec90e8e28a31749b40ee924d1bd205c4075914682a349b40ee815102e237b20a8d1db1b1249b40f381c700ba054400191fb02960c2c8c551db83ba01b4075917701ca476c6f5415183ba01b40a8923103ce054493f81c7250301748b8527f86160c0471f415183ce071c06e80db00ba05448ed914701860c2c186921d1ccd451e02e9146a48b35ec0d78d94a3b7065c15f81dd01ba036c0758d7b097e476c6fa4151832e0afc0e3805d01ca0544160917082a3039493d8d8924da079c0e380dd01aa017404d92450eb21d5c244885d10de1ddc3b08151018614bc29d830b061a3974733860d090949ee0f48e549b1307a46c48e54a4e7183434552658c8e39f26c4d26d017607740f381c701ba036c067805d1b12494c70c8de702e21ce470691d91c2647e416b82d9005e12e470f808f24ca21bc3ab809b1afe0bb470a83f9060a4472932c7610f1a030c1ee81fea3b302ec706873924da07746f3817103ce386492981c700ba023418591709c1b00cc01a8d7f035e36626c4c0dd01b63624704c4d909aa4454345860d2452)))) (q (q (ReplayFast.packedGroup 6 0x37bc6ea8e671c5a398c0ef92851b72030c087876110de20148d181c7250a030c3b1885d0fea397c8b190ad072a397429d80b28337054406e80db05421a1c21e83970542054406e80db0d0e10f4380870503e6105c0cd833f249a392405d916d038e017438191612232378c71d925b1b76308c61582f9223a12b425f8e80a23302ec0a8924d22da071c02e9118a2c302ec0a8924d22da071c02e8e67223319ac88e433f9c9a0ccc06e80db0d0e054492680bb067e30ac8f8925b052a458219fc0dd01b61a1c3318e5883371c0438281f302a2037406d82a10d0e10f420b924d01760cfc1cb8c99185a32d41618e3b1b9e38b4388819b07c638dc0f68db31c1305c4916439787f2393219fc151249a037406d82a10d0e10f472487010e0a07cc20b80bb038e017419f83970132070219fd16d067e30b465a867524b6399a1cbc3f91cce0e5c26984d724050e5e05d8151249a45b40e3805d0e5d0a860a8924d0e021c0c1cb9119087a1a9c72482a09c0f05c4920474da37e39e42678e80854338243468151249a0a8402e803700e21d3442e87b7067a382c16d8e2c8543054492680bb038e017492881ed054236bc7038dcb1c020eec92942a185420542928c2a11c1d484e3af80c29c1338240f68e54a23305449148e56a20712fc72f4e0982e236da6ddc3f907762b121cbc15101ba036c704868d01760544926916d038e01743808703072e10f43538e49249a0a846dd439781760544926916d038e01741cb8e4901861d7c43687b31c163932724d27f060a38b26ddc0c30e5e1d7c43687b31c1638b416d8e0687374464061439782a207ac0f9924d0e0a1c0420d83ed072a0e5c1808e2a872f02ec0a8924d22da071c02e80c30ec621743bb926b02e249046e941518176071c06e80db00ba440c1cb81eb03be0e6c343868d1b7605446e68de71c32388c39c808b01d6030c3af886d0f6639247058e149c9305441cd92511c49054606d839b072e077c88180cf00ba05447248df901d6484c72383f924f6088c11582d71c6d39266dd80dd01b60e6c34585ed072e077c05d81c7019e01747248dc901d6463c94582d7005e088c25c9127011e376a945d16d1b9e49be1159126a31f134426a918e9c9336ec06e80db07361a2c2f68687072e077c0e3805d0116392492e928b224e134426a926ea51703b434d8deaa4bb036c067822304564972724c0eb011605446dd80dd01b60e6c343868d038e01749098e492516030c1fc9119a2320d02724c0dd01b61a2c06784d109aa39241fc927b044608ac16b91d69c9339243018e40a517037406d839b0d0e484c34a8e48a427037406d921c82a336ec06e80db07361a2c2f6839703be07ac8818151038e017490c8def2426398c04580eb224e4a1626884d51cbe49d68568e5c9b77037406d839b0d0e0e5c0f580cf24ea0c3c18183091c5a36ec71f527581ba036c1cd8687072e07ac0678e1906160c147098e151b770d4c169439b872e07ac1cd87ed8fda0c441898e188fdb389c1878e6687371fb41cb81df03d6440c05d81c701b6033c02e839b1bc637f47338e89222a022c061875f10da1d246dd8e3b05ae08d4708923102fa3a12936c35b082d36ee05d8de30116071c02e911501861d844378783077606740d080030afa3a048e4912e87371fb41cb81eb220602ec6dd8e231cc6377c1cd8e37077649b426984d7232b465473e526d873638dc11580bb1bbe022c0e380dd019e017406187610ec621bc42e87a10fea0b343238e7d215a12e473a841d085a17dc8ead2751cd90e6e05d8ddf0116071c06e80db01aa033c02e82d7005e088c11a84b91c1e39f401b84d3224e030c2f685f70ebe39d4436839a9b771fb41cb81eb23aa36ec93692850e223862942d28503d61c44909528589b2071c02e808b01861d7c43687b303d6449c38880db019e38b471f82d305b219a419e52838afa390a936c39703d602ec3888dd49b771c04382839703d6077c8ea841709b202ec0e3808d1b7637346ea8dc91ba208ac1fc9284a3ab13643f680bb038e0374067805d23aa0afc6e6926d22da373c8b480c30c8e42b425c87630bde376420e842d10ba375c3fa9274a4db02ec0e380dd01b60354067805d05ae0bb401782231af2022401980c3224e1d7c2f685f710da37641cdc7490735475626c87ed038e017404580c31b761d7c4368755072e07ac388808b01b6033c71682d305da0b648ed8d869c371c447164dbb89b21fb40e3805d0116030c3b1885d0f321d8443788050f061d7c4368755072e07ac06e80cf1b7612e421684bf1c3649b48ea4e1b8116386c6bf8039013949b602e92698bee469a6ddc08b09b2071c3888e5f0afa191c6dd52678c8e31423f6c39703be07ac88180bb01b603ac07680e51b9237bc6fc8dfd1bd635ec17684bf1bd237d41dd86470afa31421cbd10302a202ec0e380db019e01746d58db11b86022c1cb92670fda36cc16b802f24da371c1889283224e03b407292691b694a0e06e80d50d6a1afc2f685f71b7a121e2a88486a4db054405d8dab2206370c06780dd01b61fb46d98db105a6499c1cb808b038e017434586870bda495c893830306a636d2893d12705051fb60a891031b86499c6d88397017636ac04581c701ba036c02e83090fda371c34586870bda0a0c3ce88230ece030c92bc0ed0d36) (q (ReplayFast.packedGroup 6 0x4a2a8d4c305061e38526c4c0b7250613b40e9808b00ba030c3b1885d0fea1e6494792931c6246a41908d88a52713b42d2852f03a6022c61c92911c26462c6d95291864208328d4c05d1c3a38c404a832123514a3e05b84ed0b4a14bc02e928d084a11d423785ed091e1a2c1908e34a51b1194945c0bb1c654a0e276921d863648728c5c10f073202ca743c5751ca939b62fb9126928b39b404581d307762512736c0e523152516744830d215a39d426b805d01861d7c4368755128a391c25f92411b1925168568e6d1d1239d426b830d00ba030c3af886d0e921d8c42e87f50f3225141528e86928b3a241868e7509ae02dc02e86bd0d6a388c30d822b0bee0a244a2847108e60e541cc80070a5e370c039927b82d20592736d0ad1cea123425d8e6ca4cb1a8c74352539c463a2435e86b51cea186c928c5f718d10bb618a82eca4830b748ed5223854a1842733c09709b6040c73384b8867f017473c833f1cdd458e07580ed22c637d288cc09709ce12e401191190d0d429e1a090a72245483607680e51b05458e8a68e42a2c302dc27086870d3608348b0916301c201a403591eaa2c7390c382870322c5083604a82d7004208328b1c0911b160be416e88b4a2c3390c71983d30e0a1c04381810101ee37d420b8d8b05f20b746dd5119812e3102106c7050e06025416982d701c208d41064e6988de01cc297816902c1399e01180e09be3138435e86b5064e47b41fa868b0752185a620c50501c1083607b82fc8337025419082d7005e139c25c41518bda449a05dc4e10d7a1ad404a831d064247a205bc0db01ba02ec0cd80ed01ca02dc6e88d79097e48746f840b783360394076815101ba036c91181e103c602dc2fa820d225e458c6208e631cfa3a241dd92669883458c106819b01ca02dc2fa922303c2399c6288c410e224462620c20d1cce036c06e8151033603b405b912f2446077c6e39161188214d47424e67a2c6036c06e8151033603b405b912f041a03942fa922303c607840ef86b50d7e0eec6dc8e671cbe191c2a88e691cc1458e06d80dd02a2066c07680b7225e488c0f181e1249a495a8b0d22303c6077c35a86bf0aa144be34392730d363902106c19b01ca037405b85f52446078c0f080ed01b6458c89791d5059a02dc91181e301b603740a8819b01da039489791d5249a45840f091630776077c92986c10d6a15f43238e8302ea290c106920d185544be9208686816f488c0f181e103be066c0728151249a1ad435f84650aae494405b925724ca0eec6288c4124d6191c8978e0ea4d73a2429d8dc6a4cb1afc35a84650aae398c6dc8e671b0e14ec25f911919e9495e7169103a51a38da05bd2512446078c0f0819b01ca03b4881912f1c1e15f405b8e46a25f44bc388918b897e3632707ce81059b1c4473e40b782a249340cd80e52446078c8c581e122060eec0ef9253021e494405b80bb22da10942be8e890c8e0b3414e8e0ea207398c6c3857d2205494e8f884bf1aed462e71b8d810afa462a928c6bf2446078c35a81df08ca155c0f0819b01da054492680dd01b61a1c92b92510d36493c723853b188149460cd80ed01ba036c343922303c60394920c69b1b06391c25f9282a447066c0758dec859b017401b822724460b3291ccdc71cce043c1dd81a2a45b49347155229a15a397c25ac6470969480e38892648ed31da406151f19b8615f46df51d59d1215f488951bf9b8e134c6df51a3a3460c2c1868e5d24e6399a8d1d24d1c5a38c4939860ca33b475c2698e3aa22b183488a51639cba398c856857d1cbd45868eb857d1c6d44663238e5ea22b38b41868e669cff05b40a64e7780ba05c40a6419b82a2066c6fdc2a51cad0e5e02e83969be3054492680bb1b8b0afc8b48de2896f191c25b460d861648e21cbc0c30ebe21b43a4805d067f00e424680748543191c1cb423186160eec0078011034612bc166419b9c7a02ec0a8924d22da071c06e80db019e0174118868b0d0e48a42f6860d0d1a0a84182819b03be078c19f80c30ec621743fa8df11d0e37148ce853b1cfe11d420e84b89be302ec0a8924d22da0c140e3805d01861d8443787831bb239d47188dbd0776043c0d1872f0afa0b742fa8e70867f39dc26a8e86833708c40a89229033637ea150c23102a248a40cd8dfb0462054491481e11cc908c60cd80bb02a249348b681c700ba10f472482a104620544926843d1c92066c05d916d038e017438287011cb24454061833f0ec637246f4841710ba0eec61587f50c8e37c288ac4d322310cfe0f18e590e223952118c151249a10f4724819b017645b40e380dd019e017419f82311bc637f492d81df03c6371c744810f222a030c3b0876310de21743c187f5034615f474090ad097239e420e842d0a7611bc2468e6e8463017405d8151033610f49268e49067e45b40e3823122c2191c88c80c30ec621743fa8df1a2320374067805d0e2219bc8b181e31bea42b425c8df3083a10b4238848d1be1458e06e80cf00ba39f485684b91cea107421691d4a2334a2426c9118846345b415f823122c337a40f1870f8e2238da118c1c707761c3c388839704621e84437876101864a2488cc4d703c646521fdd0ad1cf908c63808703059a0b2c1188227066631bc353863f0c6a31c48378c62872f15ec628433fa49a45b40e382a187f6) (ReplayFast.packedGroup 6 0x40c88892c781c24a9604881c09be34b1432f8df10022397495290ad24014b1674392a71cb2487473092c39cb20c9c05b83f10e0a1c048d04e619d0e004495380b70b4a16846f885a70a5e01b472e8e61257a30e48408dc1039236e40878e770ee621b48a552a58fda37c474380b7254e169429780110116017472e8c391b72398408781d102ea46160619183029937c674380b7254e16942978011011601748c292a51be2396421e84d71c7e398495e8307091e07240be80c30ebe1d8c436885d0e921fd4039800708dd37c62328e87016e169400886b50d7e0c9434586050aa637c473252a5a30a4a9c0088e87011601749528e5909ae38848dd87f510ba1d8c06181c900124af2952d2a708ca47a495284cf1d0e00440cb8705257e0c9c960d1b31cbd4afe23291eaa3d31af435a82ff23d14a9623292a700221af435a92a5091e398419391e8a54b119474380b7254e1694297808b00ba4afc061875f0ec621b442e87490fea4a9423752bf80223a1c0e491eb064e4af68408deea30b37ec8c252bb832e07248868def256f0ea41fa520ba49a169435a86bf1c5a0fd41d48552a30b119495380111d0e022c05b805d1296396426b92b71c421fd442e8763018607248c290811bea37bc8e9c3191ccd461623292a71296396426b808b016e4adc02e8e871c421fd442e8763018606640e487f310da1d54255920b23a639ea710c4d708ca02dc2d2852f00ba388420e842525720cec8c28472a573025c25c52b785fe0c3418887ed1c26025408192b5a2220382710c4d7016e1694297805d08de11d424785f71c414a8e346866918d746bc63551bb860e0c4470a40119d0e02dc36086b507a6004407180eb01da03948c98e7b077649cc04892a309be4a842fa90811bea37cc6f3806b187246ec1dc8dad1bfa4ac61cc92ad8c8e2f0a951ce87002203ac0729273012203b48c98e7b0776038c05b92a7254212fc90552a180d20c5c0705273a10235ea905c4650d7a1ad44a5861b210237d46fe8de70c8e49428c9d0811bd539ee8408de905da35ea735ce3b05da36424a5c6bd0d6a4a8a008c94b0021253e19291189297472c7434785862e399a165c48f091a39aa008c0110776074c743808b016e01748c984cd0b4a14bc8b082cb1ce230e46df8e7b021e05d40a6819d8eee21743c2819c8f4b0c9493942cb9d0e00448c99161016e13342d085a707760c2c0e9808b00da134c256894b129e482c950874d255e30e43b9877921021404281886d108e37f46b68c6f01c21e2c3d28317040a0b2c1998e4aa5430c94950520b929e252c05b84cd07a61b0435a920b23761d349568e2718720e641dc8bc2a4170f4c05b87050d821ad438092b118720ee49058c2b2567420420b52b187a61c143808e41210237cc20b92a987f230aa950c5010d0d46ee35e86b506361a1c345929f2541458605b84cd0b42169c1dd81d300ba1194267874d230a42048b08df51cf60c6c0be8e4307f201e48dd8204a327004418581d31d0e022c05b805d01861d8c42e8777255215ec7388c3909d236fc2d2810f0a5e464c0a652af816e4aac2d2852f00ba4ab4087814d02ea3a120a8c05d02a14ab673c8c391b8d462e0e9808b23154aae27484ed1cf14aa6008830b0116074c02e80c30ec621743fa876110de0eec74380b70af64a9c2d2852f230a11bc3c1808b001e0672953c4df1d0d4a960038074a4df0cec93752a386361a1c34592a18d2e185a008ce870022472e0cb8705236712fc84081c08023074c74380b71b1246cc00884d70e9a134c8ce806b1872025418e91bf210226d41cc8df523b2390c18a929e802346cc18981d31d0e022c05b805d01861d8c42e87f50eee00449268e33239638c461c84e91b661694087852f029a05d471a51cba49a109426f80b700ba169429791cb08dd4a6692682a51c7100468d983130116074c02e80c30ec621743bb8e87016e4a6c008927b0af639c461c84e9253236fa93dc0b700ba387461c84e91b621694087852f029a05d47104011812a0c4c04581d300ba030c3b1885d0f321fd43af886d0e9202dc23292a11c3e0cec141828704460044002839507320b5c23a80711b7e035c297927aa543022c02e80c30ec621743fa80b7084a4a846ff80df0b4a14bc951846e9bff02543af886d0e92017416b82351bfe00dc03a92a3891e3882950c425012a0174061876310ba1fd405b85f708ea14bc2d280df05ae088c893529f89d24a7608180e09cdb0174736529b8626022c0e9805d01861d8c42e87f5016e38cc709929b1c6230e427492991b654a6e05b805d084a17dc23a852f09be16928d9ce871b120f4c05b86c10d6a38ec7408095063a389c8d9874d095a30e41dc8dc72102482c08783991c1237f28d9ce3b012a0c7471383d30fda074c04580b700ba030c3af876310da21743a487f5236639e461c84e91b8e4a662d2810f073214bc05951b3884a46cc94bc48f1d0946ce04a80b700ba11bc03a852f006600dc2d28d911c22037c8d945878ec621743cc875f10da1d2471d8095063a389c1e987ed016e01742c38315044a48c416b828102d2008401583950732057c6e34d8989da36249268325251f1a2c3028e389b1302dc27681d3250646a46c4928f18724a447098e351b664a560ba9293873244e2947d28b017638c2945c465099e))) (q (ReplayFast.packedGroup 6 0x21bc7178783100a12ec21484b12519083618f820ca41f02e471e520b87760e645dd51bb87b60d02003c08b00ba030c3b0886f100a004400384b0a3471c4471148358bf6216441a5115816e4a4270dc6631a4d37ce71f8e4b0e22391a6e0c08b00ba030c3b1885d0f321d8443787830ebe21b43d987490022384c716927300ea17b400180050d06068c140868d07aa0d024a2ce470a7636d23c2cd2d0cde34a21cbd1bb1cb102e600880b7065602e40348317072e13343c2912f1cb2040c070867513711e16266831708ca399c90e874c872f02e418b80b7072e074c95d914d21020d5a1cbc0b9062e49340348197016e1c141cb8785229a0fd41ca83a9128a040c96349458116017467a8e75061a030c3b1885d0eee13746f94785872e02e418b924d00d20cac008808b016e017488a912f2346030c3b1885d0eee37043c289451c35370672c81031cce37040704e1b9c3638ea88ac4df09c239d488a91bf8e22381a88ac4dd1cb939d627084dd1cf133d626e8e30872f02e418b8011011602dc232839707a60fd41ca83a9222a487472c8e75021e33d472a85a5241614bc18680b2a22b0e5c05c80b7062e0fd41d483950022138472c8e75241e33d623286b50d7e16142ab8cf49ceb0e5c05c80b7062e0fd41d4924d0022022c02e8db31cce0c346df80c323164a9c3b04cf58116043c29d8cf50cee02ca1cbc0b9062e4934008808b016e01741cb921d222a030c3b0886f100a46fc045805d0172493418b8397243a44540618069002202dc73a8945877624f494e439781724934045805d072e138488a80c3128a137c73149458ec221bc40284e10172493426f8944872f02e418b924d0022022c05b805d09c24454061876110de20141cb91bf9c5a3964733918b1cbd0e5e045805d01861d8443788050f06004473a83bb072e068c3888e6f001e12ec2588e509ceb1d84437880501720c5c9268011011602dc73384b51c6538d62a985a49b83370472f4785862e49340348011016e381c2d292af0f0a38d41dd8c51127a191c94f8e709c6b14bc02e8e310a9236cc71a810f02ea0532703ce751c6e3a2485683bb24ce39f24a2c01101163a2471b8945231639f26f9cdbd1c0e37ca8c5c425096d26ce72e92291cb112d621284b086af074c0ea8e62817302dc36086b501720c641fa83b5096a0d5c18c8e5924ee134c733874d187239f225ac0b9063202dc8888011096a26cc0818e67243a038470f8e59012a26e43238e12936702e400884b5243a396418c80b7222226cc72790ad02063944070809524fa26e24d9c4b501720c6405b911100221af435a84651296396430d85f713664a7225ac0b9229a462c26f84b4a317462c26e8e4ea36745346f6518b89c2396470b80b701720c641fa83950116017418885f7119b233406144b583aa07246fc43fb8612448a05cc011016e02e408183fb099a487490089b524e90fee05c81030022022c05b805d07f6398c95e84df039248742d287ed136a14bc0618e5d0ec630e442e8db90eee4b2a1fdc0b90206004404580b700ba07541fd921d0fda3964061876110de20144da8e5d00d642b472f8dc101c20c5425a4dc1812a4a1c4dc49b59cb2386435e86b508ca17dc30d89af1366349c62780e10cc60c546948e2d068e0b0c58543fb8172386400886bd0d6a13742708e5d0c3639642fb8d270cc634a43518e648173004405b86c10d6a074c05c84cd07f6168494185a7231646848568c39077246fc8a18dc1136a0e6433a8bfc9b8301b49578e8521021dcc6e08dfd10da4b328d0c1970e0a46cc3a6518b899a02dc2d08011032e119426b874d1cce12ec27d83150596496c61943fb86ae49dc74484d709a60fec7434357899a487205cc1d30116017405c84df25061fb4061876310ba1fd43bb83571c4249ec05c84df03a6022c02e80b700224a0c3f680c30ec621743fa877706ae38843af886d0f1616842d385a50a5e01b436086b5231642048d08c39077236b46b69143040946866f98e731cc305f41004357816e1694297805d255e4a5c730423186aa0b4a05cc0b9243a46840e9808b00ba02e490e87ed018600441ab8465215a08c496483bb24063142964c06b016e4a963888e370b0f040c952423183a6022c02e80c30ec221bc40287a10f0600442c3823122250d5e00880b70d7a1ad430d8e87259217dc4d78d27189e0eec38886631c6e0d5c69452c98ec221bc3c181d30022022c2c392c58776068205cc4e10fda02e426e8e8681731af435a84650c3646840e9808b00ba030c3b1885d0f32037c0698011258a17dc62783bb07c61c4471b80b905114b160e9808b00ba030c3b0886f100a1e843c180110b0e136c7288231846212c2953c86f10094a9604a831501c10d5e18a8356a4e70174061875f10da1d2403a8005224d0d5e04a82d306ae038225ac4b51c59468671187111c4d3a1e73a87111cf135fe70982ed1afd3986232846f08e6107421292b906763a026f8cd8705da38b2214c1d30022022c007842503460eec9464011816e3a1c008842901c603ac07680e5257a464c93983190122137c95a44299d0e02dc3828701085237c4730832323420fc26f8c4291d0e02dc95381970e0a420408192a5254110a69628df1259210a2966c78b04094b2e0878e76a59337c474380b7254e065c38290810632) (q (ReplayFast.packedGroup 6 0xeec628893d2542137c90180072266068605c80b70022000c07680e5000e03ac07181a11b0e396404884bf1cbe191c4db820d09ba03841a1834b06922c346968c9708021fa43f5885520ad083670c8e590d7a1ad430d8e5d0bee349a0d1c8550fd61fa420141a1816e000c071801101720eec49e8939000e068c07086c10d6a06820d1cc510d7a1ad426e861b1056313a05cc00301da001c07580b90183464c6f940b9800603946f89299000603946bf80eb1cf6001c73580b7002202e40608e8700d64a920d0c34907620a12060c6bd0d6a11942fb861b135e4a9205cc011000e1af435a84dd0c363a1c2fb8d270cc61c449328784800f000c07680110e0a1c04270921d1c7e0e6c05b84e1243a000c07680071c7e0eec00880e3241a024449c80e1064a0c72001c0b9034600240d18003099a02e405b865f064e0fc41fa868b0d0e0fdc1ca868d0342446414a80c12586083416387391c450b1e02e90a6841b390c2688e4683430c9c32f80b70342446471984d1258638da0d1c00301720044382870103460b1c93b820d067e0eec62886751d12420420b8dfd096f0fe4611433f80060b1c93b92011cc642b48d042c78346000c26680b7058e01a43d2832522320cfc72e84cf1cbd0cfe2668687016e00441dd893d18810b1e0d18003017e030426680b700ba01b416384b7250a38647318e5d0b4a4af484085490a5e36e46b6810f1cee1dcc3bc886d108e1d243cd8071234e00e42f6833e896f004405c84298e0a1c0418e839b88260a1218ec6c10d6a0ec2163c2c70346000c0cb8705099e135418e92c11cc50c7600184d5099e02e400883bb063a472c8b0431d857a1c143818e7d097e0be46c682dd15950b1e00184cd017202dc1638325225e44642678e42858f02e471f8003002202dc38286c10d6a1c041638e4111a2134472390811872105c1dc8285a2860a12163c0030172133c26a8e432396391a0d1c0030172004405b87050d821ad438081a324ee083472c84d709a6467404a831d232a42048d08417251242b461c83b91cbe0fe4142420da302392a0d1c003017202dc0d08e2d0346475c25584d11b1238da0d1c4d52516472c71b41a1899a4a42003d2911c51000e05c80030012000c05b832707ea1384345829500060c9c05c80b7241e001c18081a109c21a1c34683f107ee197c045805d2586388c0ea839a8343483c0038301016e000c05dc32707ea0e541f883f700ba448c3ca886d0f660d0434684e10d0d001e05b8003017213848f6820d1c71000e90780b90022022c02e84290006493472480c30ec221bc3c18805000e02ec0d089b30852022c96241a18176001c214808b00ba483c05c8003249a3924061876110de20143af886d0eaa00440d08e592316397c25f92411b0d068605d84290116017490780b9000649347248e2e817748b400140078852022c02e920f0172000c9268e4901861d8443787a10f060c9400380bb09c21a2c3028e6481770c940348011011602dc1dd893d0346003416382dd09c21a2c070860501ee363a003c325249a138494740038852483c008808b00ba02ec3f680c30ebe1d843b1886d10de21743a487b30f061e8440287990342001c0018e5d1c3239648568e5f234e12dc2f68421067f167c72d400380221fb4214808b077631440d1800d058e0b742fa800321e6389a001c429011600441dd81a30006041449c80b700ba448c8d38071072a37fc0b4815f2471001e0d084290116017405d87ed01861d8443788050022001c72e8e19215a397c19f859f1cb61084258433f81861d8443788050bda27948934007834210a4045805d01761fb4061876310ba1ddc0038e2724f6468a003c1a10852022c02e80bb0fda030c3af886d0f66483c0088d29067e17b40038dff8cde19a48dd8c50800f022c02e80c30ebe21b43a491131cf2001c2cf80751cde12447424d29834202ec0088e3b23ae12ac94d91be867f0254061875f10da1ecc4669127072a088c8a182d505b20ce20d0c4290116017405d87ed01861d8c42e87990ec221bc3c1833f03420eec70c92691cb10686008808b03410cfe35a80bb0d7a119430d87ed0852483c008808b00ba0cfc70c8e2d1cb202542fb8d27224e088c33184b585aa0b64397433f817610a4045805d0fda030c3b1885d0fea0cfc7138e13096a38848d144b581be37fa19fc01101761ad435e84650c3610a4045805d0fda030c3b1885d0f321d7c43687b3241e386c04a833f0d1a1cbc1a082d922860b541ca822305010cfe35a86bd08ca186c0088d2900221194045805d01861d8443788050ebe21b43a4833f097612d47404e1b88ca38ec8e885f707c6313a694c5f71c3634a205dc4290172022c27080bb24fe445470c822b02a21a0c34a8e64a22b022c02e8e2f81861d84437878300224b126e0c05d01861d8c42e87990ebe21b43d9912302a20f7c8fb40bb89c202e405b80bb252238b205dc4290176138490780b9060a44548eb8e131b821a5471c4dc181160174061876110de201427080110d0627940a8442983a6072495e8356817702ec05c927f241e0044045805d01861d84437878308524b1470c44298ec621743cc875f10da1ecc270805d2246469c1ca85ed0d061a3434a83412286399205dc465241e0044045805d09c202ec8f48e2d03a6030c6e08761091a) (ReplayFast.packedGroup 6 0x448430280b7034e00ac08281170e7211943a6805d189e030c3b1885d0eee1cac03c80110fda05448908c4f012602dc0d381050c0a11943a684750ff247e416c8944989f1afc35a84650aae1af430d808f1d0236fc73e833b0a7626924a2c4650d6a1af430d805d1ada447439785f7235e0f5446647f99c86498c6da8945011e02ca23ac1510126448430280b7034e00ac08281170e7211943a6805d08ea440c3fc808d24dd1ce606f82d7189d05460018dd280f3000c05b84e100f2054403483250f4a376404981a701c2045c6f4415180f2138400880031b8244840a8848783ae073400390811b59054600884e100f237040499121016e18140d3801f022e37c419081052352017424385a50a5e05447098db11b32387c046816d029a1de442387650e72030a0a8c4e1016e121c2d0801100f2370404991210c0a069c00f8117005a46a40a886831b22141c240415189c202dc24385a50a5e004403c8dc10126448430281a7003e045c6f88321020a46a402e85ed1bba469c046822b0f3a0544411877b0e7236fc1cc81528e731b0435a83b90022000c15f87050e0212b49598284890f004427080791b82024c89080b70c0a069c00f81171be20c848d4805d090e384c7068db11b32388c046816d0e7245c2243c01109c201e46e08093224202dc30281a7003e045c6f88321005a46a46ee8d91090e369c6c944878d6a1afc2434da78456023402e85ed02a2469c268879d1b86369c411839902da46326f8c0b71b4737a40704d919b7a36446d14de98e0a37c26eecd9b1b2236ca6e0d1a9000602dc6e88ddb1bb237340768dc10b4a15246d58ddd03ae4a526e0c003016e4a446e7822b011e374407680071bbe463c6e0407989c202dc38280790126069c00f81171bd20c940708df1820203dc0e24de989c2119403c91210fe600443028093016e069c08b91a9257e0c8423a8de19c3e364e6df8da51b230e640b691388fe7000c05b86b50d7e38d4003460581d603b48cc920c88eb1094267808f2352024c05b81a7022e0414890805d01861d7c3b0876310da21bc42e87490e5a1ddc3cc84750c0a1cae6d88d990e5639fa302c093016e069c08b8105224201741158013006a364c1cc912288eb024c05b81a7022e44846cd8db308ea384a03cc4e10006376c03c83250d1618146f04079884a133c00880031ba203b46c88ddd016e1694297800300ba123c23787f310da1d24840807902fa37226c8c0031b9a4afc1908dcf0456133c047830501da017400391271b1b37842f686950d0535fe93f8e491c5111d60b689dc8023000c15f80b7034211d46ea8e590126069c01680110c8e1e0e72f858789b612e2008c47500220c547164475834202dc3c18475249a0c5c19f8d7e88eb1e0c00180b708ea161c04b90ad0972376401681a68b0f11d40d087ed0f06000c15f80b700ba161c0499121034e0cfc0828117062a36342d2852f1b1e36443238e1f1b7e36941cc803502da053c3b9886d0ed604ba6c8d1211c6636cc0eb882a9b1f01746e38e3b1c4e075c1cc912d1a51363618a8003000e1fe441589b38e224652415c093016e069c08b81052242000c15f805d011e134c3238e131b3636cc0b6839902961de44238765018603ac0728de9035636023fcc003000e024c05b81a7022e0414890805d1c763a24694808d24ee1de442387651366030a2c3c003016e376467a806b0b0d11d60d087ed0f06000c05b805d105616942978d8d0956025c25c802f005a10748828de31b9a17bc26b84750ff2208c3ce9235000601748d38dce9b1b1e0c05b882b0b4a14bc23281a10fda1ad435f8d8d2242154a6c6c4650e9a000c02e8de31b9a376c67a85f7084a492423a8dcb0ff20894411879d050520ae0d08783000602dc6c68097097200b4882882a9b1b068423287ed0f06000c15f80b70e9a24e419f8315220602349018d6d812602dc0d381052242000c0038dc724d6389c1cc80b3136703ac07289b2867f1c1419f4cf5800637123c1c003057e02dc06f8d6d249a1e0c67a8e748f07037c06c81a1249a35fc89080d3016e069c01587830d7a1ad423292229b1336cc7048de89aff000c15f80b71bc6399c8b44d6d8006137c06f80d3057e02dc6b68e751afe069c01582d719eb33d43238e6709ba39c26bfc4dd1bb135b606f80b71cce000c00381a10fda037c06982bf016e35b489081a70056041408b82d7189e03ac07291031366191c6fa81ab1b1535b626680df01a6000c15f8de31b9a376c8b4808f05da0b5c6bc822301ca39b2627c4cd00060afc02e8c4f011a030c3b1885d0eee34a43238e1f1b7e26dc6d24d2980ba371c6d489b71c4d313e26680df01a6017403680c11c2636cc04783990186460c8e64c4183ae371c6df89e58c8e36ca4dbc399238526ce6fe81ab1b2126be71d85f71c2524e6001882b9bc620163888dde8f4314ec73f47838d821ad41d9829a8beb0c3c709433f8126069c00f8117067e0382200c035073705b4038433f81ea03fc0e2431d88de076e8a887488343138490e4011800602dc6ea8e2d01260042060c003016e376c7198011a336069a003c1d703b6370c8908dde800702dc00180e3000e00449068091001202e619384e125690046003800301d646ca003c00301da03ac00380c11c9a02dc008800303420c5c73380b901c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f203cc079002302ec0088005017e0022111c8470ee1000e03a8003057e477432391de817f001405b91210022197c19383f107ea0cd41fb8395258602f604980b7034e04148908075017a38240ec8df8817b36b40e78dc28177004403a80b5017a001400180b700ba37346e880bb012a449418f82d705b20fc41fa822322b502ee0018075016a02f400280b719ea02ec6e740b989da252a03ac005016e01d405f80b905820b164a7843c8583001403a80bf017202dc19183f507520e541f883f7249a025c8a68151034e0c7419f810509ce36241868e58817f001405b82cb23a6181205cc075012e02dc00880b9034e00b425c80df099a139c1cb80be817301d403cc011000a000c6e68dd1060601e40044075800a000c15f80b700ea493419183f107ea0fdc1ca83a90172458c1658093034e1814082914d03423624060c6471cb102e60028075016e0c8c1fa83a907e24934382870101820e6c04982c1087a106c10b80b885830e6c04980b7034e041400291e307ea0e541f883f700060afc0368705229a35d49198d89038a0b1416080af13e10e6e0018cf51b9e0c040d08dd08183001403a80b706460fc4034805d0e0a1c040a88093034e478c082831d0836085c07084cd0736030c046808f01810e6e00280b706460fd41ca805d0ec621743bb839b248e052a1cdc00324290c7604980b7034e041400291e306460fd41d4839507e20fdc926806900ba453419f8d751b120334266808d2292030c6ca8035228d01d600286c10d6a01d416591210c0a0bbe1da9260859703b407580050006489c6e44075800a02dc36086b500ea0bfc1fa815122420ed203ac011000a002416584cd00ea024c05b81a7003e00148f183271b450b2e002807523ea02fe04980b7034e04140159121000a01741f883f5066a0b5c1fb83951aea362404680c30ebe1d8c436885d0f161ddc0ff814b1b5901d60088005000637446ed8dcd00ea134426992c31bbd01d60018ddb011e001405b805d0186457c3b18cf51b9e217419387990be20fd2008c005000602dc36086b506320fd443e83b4800b000c05b80051baa024c0d3802d0f06000c00292191baa024c05b81a7022e36840b680110c0a47ec15f808f00ea38649268e2d1afe191c72c80bf250207640e592bd1cc502fe26684cf0f4a397203ac08f0006001490c8dd5012602dc0d381171b4205b4008860523f627743a5886f0eae01d40e58def035602746c340758022001471f80032432375404980b7034e045c6d0816d0c0a27743a4886d0ee61d7c181808f020a0174061814d099a134429785a51cc500160088003016e0014856807500d249346bf894f017e073400384e50b421fcc89085b51b9102fe85680970956000c05b80bf222637640d3802d097213944d940bf812e02dc05f8401000602dc02e8dd11b5645b46f180ed09ae030c3b1885d0fea0bbc95c841d085a375c246846f0a5e14ec2d28dde817f000c05b805d224237448b68de301da135c061875f0ec621b442e87490fea0bbc95c802d083a10b46eb8039091a39a203ac005215a000c05b805d073602d405f800709ca169495c87f30a5e107421691211bae37641658039063a01d21cdc0112352001485680970956000c05b839b11a2376470e80ed2242069c08b8d90873700440028097016e0e6c200c1a7005a161a1cdd1a900f212ac001805d1bc637446e685ef09ae03b417792b9085a375c246927322fe002c14142ef89ca24e203cd0ad000602dc02e84e703364ae4016842d220a375c6e88dd91b9a373c01c848d01da01d43a4886d0f2a36348d3400580060afc03c8005249a33d48908c4100f200149268cf5012602dc0d38117002218148908003057e183423a805d05de444c6df8da51c6600d40b6808d228e19d406142ef80f200149268cf5012602dc0d38117002218148908003057e1cac306805d00da1c14380808f0ff20bbc06184d109a612b46d48e8902da420420b8dfd031a0fe452542ef80060afc92687f900ba1d7c436874905de191c2008d9a85df1d7c436874900ba10046d4400588ea01e400880030fda12d48908487002201e423a87ed096a024c05b81a7022e18148908de100f21fb40088475096a1ce400284d31cb100168fc808f012602dc0d38117020a1814890805d01861d7c3b1886d10ba1d243bb8d29100a00147068db107363662002c08f00ba030c3b1885d0f321d7c43687b30eaa0b6400182bf067a19848938287000a08941cc809f1b5e0bbc6bb480580ba36d46ce89b71c291ce604980b7034e045c08291211056363a25ac003016e378c67a8dd11bb637646e6808f09a612d40eb8007187236aa25ac0ed012a000c15f805d01861d8c42e87990e7236ac1cc88cd0502198411184b48e73000c05b8c39100911d603c801100060afc23a924d19ea44843028c4119ea183439c80b72242119435a86bf09be38d23d0c3f903fd1ce667a8093016e069c08b8105224211943a68003057e017439c808f01861d8c42e87770ff21e84323926b1cfe36a23d0c05d1b361e8471b47f993ca371a39cc05d1c6636fc6d28e7d011a05b429d91848e57390c71486471c9511d6232800302a2448423a800709be1fca23ac01100f21fb40a88093016e069c08b810500561ad4890860508ca1afc39c8e3500f21fb400881510126) (ReplayFast.packedGroup 6 0x423205ed22d00e902ee6fd8074816f077c070409f9c9a1c0438280c1082e01d492680030e06027c6b58e431bea38cc1fc83bb185602ec05b8e810cc619bc6168c290c521a9a05bc325063a13b40a88686813f1c0438280c1082e01d492686c10d6a1c0c04f80b701fa0cec05e849f053e0bd48d283b3054206746fe81f11c2102f603a80c10e021c1420b809f016e0cec9268d7f0d7e1d3405e84c50a4907c616d8dba817b0eec0e9924d22da1af435a82a7053e18440f880bd0e0a1c0c17c8e4b1bfa35f46dd433ba49a0a9c71c40bda54602f205bc07501821c043828417013e0c9418e84e10d0e054405b40bd817a0c5c6f580e91af50c5e07780e71b05054627e815083e3018c727415181fa1ad435f91a50a020c5a05ec0c30ebe21b43aa80bd1c06360c01e82df013502f66be872e816f0c94270868701fa01a405b809101c207c427e91a4813f49340018d63013e02f419284ed0d0e1a546b840c180ea000c19f807500060cec06080750546054218bc5530b35054692680031ae605446b040c180ea0c5c06084ed0d0e1a5c1518357800635c2060c0750006030419fc2a31acd0cee1518d6a818301d40d082a301810c7627587a4859b07b461c407580ea374a165c04d20f501d672680751ca106761dd819c858b0b84074911c85830b6c56542a18e56493c92f407580ea15ec214428380c20a0a118c0950e0a1c0c8aa82d2817b000c6b98d611ab6191c1dd92a88177308c3808e7d0b1216ec61240b98eca030a05bc7050381027e0018d611ac6356c84283bb096d01d603a80cf01b6071c04f8dd51bb637340478061061e06846e28de324920bb416984d31b9635e416c803d00f2039c3889270813f02e472881a10fda02dc03a80db019e1af435a80bb03c6027c92482ed05ae00bc05e808b0006357c6b98d5b1aba354c03084d3007a083607391c8813f1b0435a820d0772068405b86bd0d7e027c15786130e790676323925e81771b0435a820d0772068405b846500ea036c06786bd01760b5c01780c1017b0abc309907c8177440c1dd82cb17862eec32391d4816f02dc05cc003002102de35a807501ba252c35e861b01b6033c36080b71c3e3a0419d819d01ba252c74081ed059902de03a80dd12961ad438286c1041a0ee405b81e31cb202e417681c081731ad435e861b013e02ec15780bd1c4902de36086b5041a0ee403a80dd1296036c06780b70182495c15780b905a5083635a80750e0a1b0438081df03da0ec420a8005050906761dc8dbf07322f0460a83bb07b6198c7198bd10462305a05ec39905820eec6d940bb817a0eec956409f800635841dd80ba80eb374c001801100ea025418a82d70042027c08184dd01c1027e03a8095062a0b5c01081990342383c03a8095062a0b5c01082d30342067435a82af013e1b041dc80b9841a0b1405c420d8d6a1af430d8e250d7e1ad42ab857b17f62fa48cb926b1cf106760cc80c0813f01d404a831505ae008404f81998206054e26f80e0813f01d404a8315013e0b5a060c0031ae61c446b740b9869e0a1204fc02b00421b0435a86bf076215340b34079a38a027a03ac6bd0d6a01d403c8dc503a607441ab8e5f1c3238b472c8db91872191c30d8e5d041a17dc0cc8c6880f302e46ea81d7000e01e46d540b983a607441ab8db900f330e405c4075a2da000c03c81a11b8a030415080110d821ad41dc80750776067470f8dbf1d020184115810f07322f0c388866f1cfa0a2427485a50f3a14bc411877b02a506761dd84650d821ad41dc819d0af631443fc86470732389a165c2c51c0e1c4472c42c58afa47c41cc8e22833b0eec4878bbb178615f43fc8647021e3a2495585a50a5e06740a942a18006004435a81a10d7a186c0608dc50d8201e41dc83bb0542387c6df8e8106760e645e042a1818206846e286c10d6a01e41dc83bb01760a8435a86bd0c36385c160c3991b7a371c3fc925085432f0c32382af1d1502ee0018d5f1aae4ac46b940b7816e02ea060c1a11b8a1b0435a8079077201d40018d611c5a38cc7098db31c7601840878399017a1c3c27485a50a5e054c3bc88470f360aa47008225050102f635e86b51c62186c4d7857b17f502ee36086b50772000c6af8d571ace421490540799c5606846e280bb017a030403c415187760a82060c0fb215102fe1a480e0817b01e407d80bd1cbe39744da857d1cc6168427d91a4817b1ad435e861b01f6019c1dd80bd1c3e39c474085f718d625241a580e0817b0eec35a86bd0c360abc745864718d2465c71240b7877602dc323871124a502de74482af016d02ee71581a100f2137c26e82af0176383c72f40bb8176398c74483bb0c8e494a05dc57d016e030410640b78e223a2a03cc0030d7a1ad46af8d671ad635cc1dd864718a2421461c861b24a235a203ac07506160c2470c40758bea38b2008cd67055e3992002c57d1ca9000e05b800500ea004419183f107ea0fdc1ca83a9000601e48a6910d017a139419f40798006004400280b70589000e002858d00220014001843d016e0544049832300d20fc4380870507ea106c10b80e109da0ea403a8db503b2391a001c151000a004405b832307ea0ea41ca83f107ee49348a6833f000602f42768e588023001405b8011012e01e489081a7005a12e406f84e507e20fd419a83f7072a)) (q (ReplayFast.packedGroup 6 0xebe1d786bb076d11c68d684708fdf07548a247ed81124592162c089058901e604480788fd7018489347e980c223323efc6d323c90b1e18182c68fbb072c8b947d9860a382a150c1cb05411f2e0e58e768f8b072c8ec47b18112476a3d7c3091a951eae001908480e30174038407780ba01da039c05d00e50a0603082808143022405042c9811a0b220cfc08b033d11c603184708137022404d44b3811e12ca237c06308dd11ce031847285130184144428780c20a1a0a6c05f0299053e02f814e8297017c0a544b1811e12c204ec08901391e9643288368f3b2194408479990ca1f2a3cac86510591e4e43887aa8e5b2174396476f90ba1dba3c8c86d24251ca643687288f0f21b440147858fd61fa23c1c7eb0fb11e063f587c48ef71fac3d84779904e20923bbc82710351dce41388008ee3214c420476d90a620e23b3c8530ffd1d96429882e8e6b21d439a476390ea20ea3b0c87510651d7e3ef88168eaf208c424474d908e208239ec8470f211cae437872a8e7321bc3f7473790de1e4a359c85b0d651cd642b86b28b0720742c140138e6e004a398c73500251cb639880128e571cb400947298e52004a387c3bb03a60c2c1f243fb80c20fea34bc6e30df518f604a90b8859f025416746258e3618f2306c10121150a6e034829a85af025416b42d1812a0b42169c09505a50b5604a82d4890301ac240415f80ce057a0b2c06702c9059e0338166810b0194042416380ce058a0b0c06702c1120e0358482890b01ac242447f80d611fa002c4ab0009181637086248beb10cc84d45f180d2414a2f7c0031add161e0018d6a89cb000c6b444b98006358a25bc0031ac112d60018d5e895f000c6ae44ad8006355a243c0031ab111d60018d66882303bc0848177006a1042214c6590e1910660ef8067030644fa208c9dd08031d2c437876d025d0e6e42987ae867f03b44ee433b87920bd218ec65d05e90c5e38e82ef8dc61bda176c30501de0fe419c42c18792104a0f8c725079214220d3c5b52125030e0f185a4818348ac3c340bd90461f7203ac4190e121042002c0070d821ad4002912105dd00160038319017a0fd406e83ed0d7a1ad403a800501760d6c15786871a5a184c0608e58800b01d415f8007063202f400240759ba6001c05e831907ea02ec06e83ed0d7a1ad4061835b055e1a1c03a41518b162be2061c007063200161fa81ef000902f605d8007229a1c1405e81c0818319a469340bd81f6001c35a86c1076a07ac88883190122038427791a4813f1f7c40540758c2639643318784802321b43c040079ca2393404f8075035206ac04781970d821ad489083b3057e1c04008870508260bb414284ad000e49346bf8db700be075c05e829f1afa38146cf8d85008203a403c40bd802238f2003c075032e1b0435a912107660afc38080110e0a104c14284ad013e0bb404981dd034e04140d5808f0e061afc05e80c12352132c84082cb094a001c37d855102d208546db814b0ef2211c3b280c302a203a46c241519c8e391429a904f17e9027e7268075002202ec04781970d821ad489083b3057e1c043828413050a12b404f924d053e35fc0a88d7f1c7a37b40eb805f01de0fe48bc911c82a3023c8908dad1b6a0c741fc82c0813f01d40cb86c10d6a44841d982bf0e0200443828413050a12b405d808f012602f406091a9013e0ab40a880db01ba071c0f483171c7a07c46f6915301de0fe488e80c3176a1d8c161885d1b361ddc15041f180ca1ad403a912100221c0c35f81af0462132c0f8855123d610ac83c4317a24236b46da80ef243d05460a880930e0a1b0435e8703034e00ac08b81c5071a02bc13c84c50bc9067604480e905c200f404d409f8e021c1420b9121017a1b0435a83b9011e065c15f91a9050a12b4257831d03ae0cfc06d809f1bd6379c6f2839924ba49e43ce88230ece1cdc06180e9248a041c0ce409f83ae46a489080bd013e06bc19d409f862e08c404f83f91afa447204fcd831c0638a416f809e867f448405e91a9063a024c0d38105022e0cfc6f38de51b2a0e64112804105020e5e00992210f390cfe04981a7022e075c8d49121017a0cee19d80ef07f2030c88e875f05b221b48fc878b03fe05ac6cb82db1b350cee05e8e151b3a380c9318225227a0a8218ed1211b5a36d46d781cd01de0fe488e82d905b647e46d942ed811e06a40d591210006358c6ab91c11aa63554182805f03ae00ec176809b0eae21bc3b080c309a242046b742ed80060b6416e91f91ac10b06926806312d636f418e87f88543041c0b5814a8023000c00882a31ac9068604981e9033106760208012802301d400881a90d7e149a060c0c11b6d02ee0018d648023000c008807501261c0405d80fb034247e418a82d706a600ac88280dd03d2067404185bb0a1d068603a81a103e21c1435f81c5098a14aa0f8c197057e045c88281e92206462472c419d8d7e0b2c292415180921c146fb40c18732385a05ec05f00c236c205dc197057e000c6af8d6b1ab60184187808f039a06846b984d30c8e35848fc924905da0b646ae8d5301ce027e01e807880eb374c726809f00ea49343828703017602f4060829f05ea394484083bb1c7a39542be8acb05b63812060c0bd077602ec04f8075249a000c060917b0006358c38287031aba0bd416040c18006) (q (ReplayFast.packedGroup 6 0x416c2944e4989d61202404c323256d1d5e06680cb0d1519f6259867d0eae2022723c05f03b2486a722c18302c113d61d284f49c870f44720d23b038138fe430906b0bb138f628c86eb0d9138ee2e085d89c731bac2a84e379c6e1d942ed86a90d5e1bc487883849c6f1f0443383850d561bc271ace59064e1a12310c5cb0c4138ce1af87951aeb35d41c1413786ea04dc1c8445b87a2197405782f88897112c22d80309c630f7c1ff4e2f9f423ebc3238fb69c5b1e544274e298dc2389e38f86f89c4b17042ed898b931620c2701c091012a380a4cec26707251e7e3cf899d1c1224fa4cec581127926667eb8f1305ba3fb245fc80d0a7d1e7e704879f117e27442c089be8c4318842f2491f85c23bea45fc91f13320f2c38f80d3019e024404a80930d2e070445f859d1e223dbc7ea83bb05ba40042048fea9333247c3bf86e3133216244ce491f8a5e247c06980d1019e16741fa89ad07c640024d6c58f0b1626b270ac6950a1d247e7048e148f3f247c3cf4df7843a106a492d0630e291e7e70489250da638241e580910126070c09381430f3e23da48fc0910126247c6fb809101260f2c0e181270286160444e88ef20ee388e43087bd21fd38862ed8e1f8eca1f0270ec8610de1386e1e48091012a0d547004e198122024c0e14e09879602440498e089c2b249448fc581123d384e1af92049c230f8c8334e0f90c21ef49024e0d8b82176a705c0d1019e025c1fa80069c13086c0e04e078586192a702c6df2189380e1a782f29bfb0f346fe4e018cae0be26ffc7710fa937f613382fa8e8b1b4c3a24df9a18221e23a2c3a10de61d144354db1806636c40394df78796084c0e047ff8da60dac1c187ff074137d60488093042a07026f9c091012607026c3c3c91b0d37c622b890e9bdf1b8c3bf4ded8d521ab429e4deb8482090c3644de9811a0c0490d4de780c208943944de58daa1c526f0c1e101c1377e27584849bbb012c042487390e6217a6ebc5e11bab41b437843a580ce0e926e9c5c10bbd374661c864a9b971a446e4c74110cd371e10c905c9b8b16fc2e38c0e9b8714642a943a580d6153a1cec39d0d560e926e0c647102d36fe21585249b7b1d6c04e4dbb90061d626dcc6590bc936de021812e9b6b025418f80e08803124420080729b671b1c2934db18e961cec3d84daf80be46126d6c059006136ae2e886e90d9136a6210841f1fe9369e0f2811d02cd369627484849b470dc41e7838c9b43079c18f83ea9b3f1b9437d4d9d8d521c4a6cdc35f0fc936661f190fc9b2f02bc0e24d9586320fd26c9c86f0835364683187129b1f16fc2ed4d8d8bfa36263b088289b0f0d3c20d438b84ce0e2a6c2c13f0719360e38f870c9aff198c38a49e18a4a274e36185e4938f1c6c43649b18b7a193a40cc81913c2274c38e89c70b0226c24e9c9d3103227846bec5251af71ae437d49df8d7214924e9c45d13a610fc4ef85c1188217643ca883e9af31c6c38649a58d5e177a4c5c781070123fe0f985ba903323fc40c85271af214644c5855f134935e647f8d7788a614b240cc81910c2437a6bac6af0bb1206640c88ff0a4e022c04785110a3226c44d2857f8b1e15fa6b9c3db078135c6044808d19e935be37585569adb1bac1d94d6b8e460d6c3534d698e421c326b3c36507be0e826b2c5190a4d358e22e852c92d3115429648ff91fe26c24a3c45d0bd123fe0938581138e050c47f894712d235863e9835f21fd1936331864c92d3022c04683c307820d9c1e983db11fe25a41e787251abf086c20a4d5d8dd605642a84d5b8e460d6c20d4d59863e0fc26abc7230e19352e6a583829aab05042954d538b9e17340184d4b8d561bca694c08f011a193210cd22507fd082e10c820b01c1349e0a1839099eb0ccc1724c6b88ba1492634c3670785313e11a82d09883023c0468bb49873218c41f4c2d869e104a615c8630de52ed62e0864e878b0dac1f183c493cb0c7c8fe49dd811e134c3c8415383c604040a949b78076017c073809b054245d43aa49b5891a123c7f949b38cba132a4d7c1d70732052a4a7c19502bd214e215854910a5205e16d8227102d252e0f785a2929302bc0e044378baa1b2221ac437086a1b224a2c3cf07151036207840d0e1924e626e8480921f146429247db83c20fc2387c7db0e1d23461129231226e0a02466c371071521f62da82208d4b07b40af40b780ce02da34fc6a50d3e1c3243ac5bf0bbd21c6072803300e121be18c81ef033121b632a870c90af07bc42b48658a3243aa42ec11502cd216e04e873b0f19208e276882290af0c9c84b485389d211fa008c011033d1d76077803b0eb921263fa8070908f0d9c1de475d85ba1d72420c4dd08fd1a861c087bd0fc60ff2144d13b05111a76350869d0e1920ee06580c907e120e63a4833e906f05348ba876a90670b2c296482f8f22452a416c20110061e3a398c12f0447088c39840b3872a02ca415c39507d5209e84e8278904b10ac2404823864e1a22410c4230bb120760f5881b822a057a17bc03b01350bce17b870b05e5205e180909f05912046262852c90170fdc1f54805a33e01c2401c76f025d1d7616487a70eba026a218c78507fd10be218842f0d9120061cf87ff8f8e1eea3fcc71b0dfd1fb6181803d81d200f417087ec8feb1d2c39d809c8fe705841dbc6eb0761) (ReplayFast.packedGroup 6 0x194011801f0d7e1ad425692b9220a155c29d87ab132d268e6e4868e913f172c2f2488390ce1bd233ec2c320a916ce33485fa897b19a41ef8de4871301e47618491200d01e6247848b1d81001636886f2800719f403c8585074a122406c80c700d6019c87980030a1e3854002848f1e9614d42d940058b0a0e94035806900ce403c7a68fb1203e14ec2fb86291345000e33e806b21e6000c00280790b0a0e94034806700ca016c44f8f2f201e3d347d88fe909aa123425e81d90a760c0c07690090e12220c2dd879105621d542f181b907123c3c16c87b0913f01ac03c8585074a035c06a806900ce01942478fe51e963eb407681d902ea14d41819139252622641ca8ffb032608741f5467d80f216141d2806b00ce019444f80bb1d863a94763853309163b2c76084c30b6619f44e4c1b7211126a68f084b8913f019474d45b389120364063850f13361a342b289a91355001603280051d3600142d9848f1e5d16ce0358f2c800b01e400287090b0a122406c80c700d6227c2d990f2913f1c242c2848901b2031c0328ecb0b671a8c28781b70b75001600280790b0a0e9424480d9018e01ac03380650b663b0c7528ec709161a7c760850f0986422433ec193222a3aba2d9c0050b0a0e9424480d9018e01ac033806521e61a8c28784bd201e3d2c248853502ea401c44c84c32112064a25ec585074a019c032848d091e3d34804853b098642240c990c1113101e633e889f139201e4246848f0b66000c06b80c700d64024261870d21e61a8c1e883cb06c101e644f89c9091e123403c9008892708ac3f540798cfa227c4e48079113e27242478fe90cfa227c4e4848f092616d480d4493913e272424984c505b212f2249c89f1392123c24981bb097a11741c48f0f05c23e721c4c01500420e2413c49b584a20e1c70f85e0897b123c78780ed091e019c019809b0eb2467c860807080f316cc247848d0006035c034806700b6008438684c3207a3d747dd89b50b6a12f407683031f1240ec0e5865d098e133c1688f1b00f23f724e4c06b201e19f444f8e6f0b6a16cc24480d901ae01ac0338065092243cc80381931cce140422e88a9139222642af88af0df61b8434488a70cd2405203cc03300f116ce0358ee1091e16cc80d4ee18b66404273ec87307dd227e33e889f00d601a403380650b6616d47618eb71d4a3b1c75781931cfa445434b88af0d9a0fbc42f906321fa1c4c2fb88a69db33b647704f298cae1c3276cc48b1db13a86032800509713a7e3698e9da236431a4e4d0fd20f2191244fc0651d9101e616e8078800b0364034806500464ae400285868cfb3a7433e8489113e123c4e489c5209218a479449c9891201a474f8fc51c2a3f1c33789c8913f019444f8e871dc53a7e74589cd0bf317e42fb8d918dde364442f4e9d80d6403c44fc67d1d162734249856b0abe227c4cd813f1faa23cc37583ef12423a5e43086198f7a431a249c06500d63a5c74e8f39092616d479b84911e6a423426281bc892719f474b8619091203640638e8b139a143c31489c50926157c6b2899a89273a2c4e686cf0dde219c42f8767101a124c21f852b0a221464877899a9d2f3a5c2478d651e7a3a6606c80d50b493a5e6b280651d4212248818e971fd63a7a74bc06500ce3a5c2da8e99222a3a7a117c22f045a1cd288ec6ef22331cd442f511582e614dc44c510380ca3a840338e970cfa440c74c8e9f0a6e16d44cd510380ca019c0f9818c8cfb01942d3867d222a3a7c2d39102a22b169c74580d901aa01ac03385650ab226ac2d0854ea2073a2c88180650cfa3b1a889c5cb0bcd444636186b70aa50836045820ca21b12c49538796a20715942b3813b115d43f63738fd4a093123c74390489e771ef41c3461980d63cea30ac6190d6e185233ec48901b2035c063806b00d2008487990fd1f62403c246850f1c2a4024346901f0976135c18885f7202e109433e864705ae3f4a87ec06b01b2035424785a1202143ce80e90d3891e404a860cf4d02e23e0285cd00b091a404a854c69d0d3e0ae2853c6b10d5614f284fce3f0de9426e36687129cc70894731509787b643da849c4250961423606a801f2209422e3de8380a10b16fc2ec4e239c461bd2840c2510bc136ee6dd809ca0fb194c2f2507b87920d5420d4e7f80ce019473f49a98c7e26a2713c6e51c4d1a861b286a0a0f31b8c7ea50779c3e1762829c98b1b1d3fce1e983b89fd73fac7f9899b0ace25fa7f9c55d0ac2260a7f5c89f112a156444c4fd580d6019c6e14ea980d6019c0328ee31d5214dc76f4e8b80ca3a1c7648e871d153dbe36a8f109e530364063850e9e2319a48594e8b80ce01ac2a7901b20223d3c247853712fe190c8104e8781b203542d04e7d9cfa019c0328e859d8e05cc7524e7f9cf639fc74d806700ca3a060b58ea49cff019c73d8e7d80ca3aba73dce7b02e205dc7924e7b9e5205b479f4e798796088273bc0d9018e19542874e7581aa031c11083cb01b21a742874e71a02217dc8114e6f80d6404244dc581113539b61ef90d71cd70ff4734c78510fd365e1e88d969ccf01ac03380651e963b0c0b88f7c9ccb172c30b4e1581b2031c70a4e6386061faa72fc1d103a6434a72ec6c30d8e091272dc41f091611ba728c2251c9f0c441414047808e03c40424e4b803a008c014802f0a53)))) (q (q (ReplayFast.packedGroup 6 0x33f275dcd9b08053ad63aa81929d5b31a4864920490e721cc3794eab88d617ea328c5c70cde1942750c3db18cd3a661a782fc8d331a646744e978c46179a749c6630e8d39d63c083829cc33a5c82e4e4f8f02431a722c77110f61c526f1c46104ea17a26edc86307dd37663348de49b9f21841f74dcd8c6a179a6ccc3db236d363600188e49b0b09ac2f54c398d9a41ba548cc390c990d461a882fc929f0f8c8f7922f0e292026548846b14e11eae3378baa8ebb1b646cc45ef83da253a2d9c6d50b65161e0758e608aff0c043ae42c781da0b1a272c2150b751326289857e896b00ec26444ad8e4641ea243c1df1c890cd60f5880881670f1c6c2402387be435a010c08b011e376c8568dd9011a373c9268dcd0336378c35e86b51b19007e01080d705ae007c06a910522da019c03284ad090e043c03584e50046036495c8587099e3a8403484b506061eac2f785a50a5e0744003833522ee02cc1fa4e4983d2048a71fc71d0d2d37a609c8da280a3014413c4de78c5219042404da992823646045808d18d113b6276832101c136362fb861b103123b612882e691a3218c37848818caa242432c88f9120a310441e884d1073198c34748378c864242415c6d70e25202e2c088ec8fbb1ba41da87d98d8a185a3d3c6931b921bd23acc6c707691d560b2885d03290bb616d82ec8ea307bc2d046998cd2198c6724685844a0c3c14046838d9210bc31ec5d3006116de3668d90882310ac420433f8c06392219ec0fd09520212188c23b0c79048e091910485370f443908f28846708cc14d42eb8d06037c34242a18cd21c5443c87990f4a0e7c35785fc84fb16fc6c786691b1906b639b8796831b0134253808483171b3c2df8e3f0de101e688c86f080e317dc727405ba2560a0a00ad23d0f4e37a2001c00300ca016c00a816d02de3b1a00ac01500ce0194752848f1e99016e0328071002a016c03c8ec680b7000c032806700e23a9408380691d6e02ec00a848901b2031c02d84c51d2600ec25d8ec5099e10940c5850f031a3abc150877504fa074475581ad21510a86044806900ca3adc06b805b00421cec39585b7044a3aec75a82d105b20bac04d80e91d7909f603880650006019c7528015020e053429b8ec6831b00ec04481070396132407387590eaa461c396879104fa052a0c5c00300ca01c42628e930076019c7528107031a3abc0c581cb099214bc3ac91870299063603880150006049c03380650b6a3b1c0c883a51d9214cc44c418b80ca019c0388ea5002a000c093818b1d5e4454763407180e2039400a848d091e3c3c262900880e3000c01a8071002a000c01a80d700d601a4033805b00421d2c39d818d21723ed47a881070976131480c8f13084a026c2db82d905a23f5a0c6c18d0542005424780671e9a005424780650176005400181270912019c0c88e750b6a0e9480d853b11310a863a491750e96000c01a8015091e049c034806700ca016c0c588811f023d347d884bb0542072c0839017099e1094188872a83b3076429d814c862309f43c8418d802a12342479008802b0634001806700d63d2c0b6801500ca1394093848921e6403c0c88e750b6a0e9474c901085e30ccc201401580d63df40358067002a072c7a54015831a000c24480d9018e3ab4287801505e20c44035806509ca1a7434f8177006a3c847fb84c924860cfa188c0d9018e12242878e77097e01ac03284e50e1a1a7434f8699208e0c440bb80eb00d6016c81f8ff713ba20e2178c0d9018e1224287806b00ca1394034869d1f7d005624480d9018e3ab4287818d000601ac034801505e23eb4351868d02ee03ac01a80d701aa01ac033805b00e21d243a5875122ea1cec3dc84c91dce3c2415087d906060d041ca880b1e290bc600a818d000605dc075803500d601c43a5873b09923c8200ac0d9018e1224756850f031a000c0bb80eb006a01ac06b8067002a008426284bf00e21d243a5874f0ea244d439e87b903fe0cf417883cf05a209e431a84111eb6041c0974411806a01ac034806700b63efc7b0903f1fbe041c41b433d81d601ac06b805b00420cf41a9869b0d460b443ee8411208e277481f441186220c247f0433d8d1a03ac01a806b00d2019402d82b50d2a20ac19e8fbd1f820c1c4ee433d81d6035c0108303067a0b640d982d1082120ae0358ff5011e36a2208c3f702ee03ac03583f906060cf441584111ec920ae18180d701aa01ac16d88d110563f623eec06b00d2019c7a18fbd1f463e3c7e0808f061a134c3ee4da980d601a40338fa71e8e3fc47cb81071b52379a756c18d000605dc07580351d5a2016402878e9d5b169c0c6800302ee03ac1004e998a6a226274ac1270a590636035806500063a640c68edc906f10842dbc08d04561caa264c0e7013906e632a85e6831b019403580671d4e05bc09388371d2a06e475681ab031906e6032806b00ce3a9c0b7810703a205343ba913522b220dc74a8127025e067c0218ed709823b6c2be8edf037206360c68d65113106e6264806500d6139406c80d503721c342db8d650b3920de032806b00ce3a9c083908d1d5a074441b8f1a9d33019403580671d4e14bc76e85351d323b7a78dc03b025d3b8635c85269b7700ec0738dba9d8311742f28e678d8614aa70ac06b00d21b9c30b47ab8b0a036406a806b00ce) (q (ReplayFast.packedGroup 6 0x1c52315c6e10e3a18aa947c50309e2038281dd28f19f6433c432903aa51f157c2b1928ea5232a0c2b18cfaa51f334c9288a82a51b156c2b48a6c9ba721146e9528b8d86146c8e852338dce1b2431ec5d10c793fce2e992328a7f203483185130b1e14fc38b81471fe5477621f91dca513376c8f448738d9a21ca441c8830bb5454e39191529857481c6158878917f22fc42f498b8a5610fc2efc98b1ba50d7e3ca835f070e0e0409386af0bbe14aa943c51b0a4d09b62ad856914d1097612e826d006111de37482950ba211dc30b52858dd643ea28fc51f0ba245fa441c76511053fc67f89262a0db41b437a40158602005288ec6d322394a0e377906da0da38328a5c3ff244a4182492c4df0b39212e492884a8e9b0f7c331914a817302e43a68594a4ff0f7c5fb527d8b1e008a93dc0ab0389492e128924aa4f3065c0df52778efe49d635c90cc9b3b367432552738dc618928c0c90f23023592938c43f121d177e21f85dea4df16242c58cf682a316240a8526b8046432c89e519384a2464a934c43f235d499e2268524a4cb16242c58a689c8b3914931c5c10c9549861b2925f84a238920d1c1a30d251f9e19990570fce0ff292ec58116bd496e86a92579b360e0a929c1431aed494622991ae89ff13bc27f524f9c3e177a925c36520a51f9e3a087e6a48f07ec4fc52458242058a921c51f0d91474e33191d6a317474c8c5405380a6070a920c6631f2d48f636a8cc0a4770ccc34852398ec2212a8b6c1cf22d948d6331833323ad43e68ea8dc921f148ce1478616a233194c88c522f8ca617aa916c635245709c42f54dd19ba21bc2914d0ad0a99118632c801d0156118481e52278b8e19bc32542a18db20a82911c3650da60e7a910c4192105487e06280d30a1d48760018894a43311fc30a52158b9e097c2f452138b8e198432552118da61b4459b520fa41e28342ae8b6ca41f159c2ac8a0e93a7149438389d296fb162c2c48b7ca41b4834509856316fd48362b4855b141d482e0f081bea407198c2db52019502157467c51fd8ad2156c2b28a58a3f7031406782211be547de8fb85630ad632f28fbca5d0abe29aa8f8c6d30da22f22079c1bf038603cc110503da07a132a8f5c33307f90b4618a82d0a3d3198c84d51e59346437a8f0c1f300e9477e37482950b96188c30951cb8a221ac48e54d798ca635e2735ce6b0e2920ae2c7882aa3bb144429251db8cc6218442f883d20c619342b9909aa3b3163c84d51d79b960fba8eac6690d1d474e1f7885f20c615cc8b151d18c2e184c275847e8c43196431051cd8b1e1c4a8e5d0e90a55472628c8c6a9c5318b4714508f8c5a423a8e2d0811c5a415a8e1c46b0b65470636a86690b1642ca8dbc6cd236d46fe3788669134540fe81f8386a36f0fbc83788610d5e422a71bc2511c6e049c8db91bb887e14b28dbc2511bae4204355898aa367160469e51af827614b25cdcb910b022e6a8d6c55b0aca330a7fbc5891fed46a61ef9206a34f1ba42e986c8a34b34942c08d38a347163c2c48d02a3432e342c08b96a33b300c2c08bf8a337324c2c08c9ca333416c29251978b1e33ea8cac55f19f5464e1af8795070a45dc2ef518f887e37528c6d06d0ddd462e78d913aa313049c86351858b9e097c2f351838ca6172c30e85e4a30310fc093917aa2ff1b9c364517ba29a374a8bcc28f0ba609128bbc43f22e7049c29551719c420e1a8b6c0ef1cc545a602c916580aa14aa894c66f227644a46f2473f8e7e1bc2350c3df0d4137566ea8e3aa28b0cac8a251638cde1b54389511d86ca447282cc35f20b145862c587128de711ac2af86f310ce1db42fd515f8b7e1b3c837515b86ca1b7439a51558b8e19bc755515386b6104a8a6ce1f070d452e7358f96a2931ba41da514784a243ce879905ca1c31c6c870514583e6100a870c6e521c1450e36786f0a27f094489ec365070144ee2e3866f0c91139e273861aa273000c48c512386ca448a89bc2950c3544ce26c872ea25f387c1c2512d86a60bd2893c32b05e93c863378b648bab0f7c790443b88761752891c247070144662e5861d0bcd10c6218887ea22b09ac17a51038006260a879c365242143c625d84db0a4a146c95c50c18abe297a846c4db0a1d41ee87f838306ca2efa74cc3c91d3141e637a88610f7a43fc1c183651785412609a8030a07f43c437a503d89b64ae280bd0172077334c2b58a82a02f15942b48a5ea00f03741f94ff78b1633c27fac45f1aa930ae3668c2a9b070f246c14ff1907e1e5471d4cff8aca157c67f4feb87aa371a4c9c0031325255e00189569fc30f7c6e34fdf81761c327eec02b005a0b5c06f92b89eb7036c06e8f5a9fb30c7c7eac1e707e13f1e0cb8c689f8b0d941c244ff89fe03827e0c71d0e193efe28f80309f7b492c3794fbb83e6365a7d3c35305f93e8e3b1884a9f2f1b641ef87149f1f049c0cb81c29f1304040e040798b8e1b3c03c4f65a192211a7b0c3db07de430c4234f5da1fe43c41f74f5b85ae3d1e01792b89bb7376c43c4f43a1961c52310c4550c413ce633487469e6b0f7c5a04f2d8202143a794d2110de93c863df90c69e371b34468883e9e2b18e46c2489f8c3e227a784c83d1dcf21343474edf8daa19a43894edd86be0e1a76dc6630cde339a76bc6630f553b2679d88609d8b14843644ebd8b1e) (ReplayFast.packedGroup 6 0x273686590fe939739a497c447189ae089423849c58be6156c4cb49c380d2019c7e183991ec5266e3e888be9147062c45149978b02265a45fc367077d00164398399117e00124c1c5f30b1616244cb495d8b16226248dc58b12352486391886c8be7440c4e685f3133624844e2895d139619a46ed85850749257600184fd130524862f9899b00d6019c00189830c5e444470a48f38d221f766e486f08be717cc4e288f3124201ac0348003130618bc3ee48f3a69214bc06c80d50b4625741cc88f292bb01a42f989c500d6000c4c1862f0c2a197c9a4852f2206273406c80d50b461d1c29a85371cdd23ce9a4806b00d23eb429d8fb28be7440c4e686d112ba24842f988f306ca4d3403480652262091c15b45f3a6924d3488189cd00d601a403282b7048e09bc7da9013138614dc2f9888292bb4d3488189cd0da201a4033806505720ebc19583d31e721cfc4ae50458d8a1adc1da4f3980d2019c1d783d300ca4d3415c93490a5e440c4e680d901aa0d6c2d189cb0bda036406b806b0d1a19a479c86890a6a14dc822535186ce1cd29a7c7bd06ce472c39a534da69a440c4e686d100d20194158832b2206273400186f11306219c32087410d26272a9a6d103139a1b4412380030de2260c430863b20d6363c4e147dd80ce1f729a4c06b00ce4d247a5534b824e12829a4c0670a5e036406a8f4d0a66168c7a75103a2063a2c2c2806b074a266c29d8535201d440e9a4864322054d260338f50a68f0dac1ea839ea68b498c12382bd05e94d0e32b872306aa1a9a9a0c32b08254cfe32d8e670bd14cf66f582d6872f08941cb868484fb1b5413e533982d64ce24d9c0af13650e4e1e7839288ef18bc23b4de38cba378a78ac65b1e29251e32c894689cb1c7427242f781ce0bda98cc65b2631121e08a8486a67742b4003480382de200a8b3c05f22cd397e0e48e5e8fdf022c3f744718bee11c4038533983964c2275dcebb21fd4cde024808487170f341c5533588d6403a999c5e5230a112a998c10123cd4cbe1e885089b9b194c6e6421984321bc292bd25725f13cbe7978ec702da3d3298fc58921ad349e06d80dd0d0d1fb67f48f9d1e1e1fb47d844638ca618d423183cf04de179c3628d2688c7140423150bd87b639aa231c4630ca618d48c290bd08ba26142f585e5048e1b0c36286b70a5604d404b803100ce035406b83f107664c7a04bc091012e132a772d0b91dc94cb60ad8553034a1542995c6e9052a056c1da4375a5d60dd2994c58119b505560aa83b4a64f05646ae86c71ad948b61b383db0f7d42f631a86530e4642f4885516b8dd20a548e849858b9a45aa450c3db1691118e32984632459225e45085650ad2225a450c8a10ad62612992c3cb04360712991c5850b75287e1ed8a1ea6431ba430b531f9b1a255c4c980031232440c1ef926b06ca43cc2d687bea63b35640f081e703814c6e70c813b23f54c662e782630bcd490e90b80069a3b07748824cf9a34633e468e4f438dd6490a1a3c2fb05fa0d1c16b41bd827608542dd81bd1c92149a703c66f0b8e381a6d5c3711b553a061ed8f4324090b8e16182e29cf73e7c78982df1fad163673d8eaf1d023a6a25cc58d09710f0615e819707813f2616d83fc9f230b6c423491f9f92247c7c853179fa63fa416e8f0ea62b1c24353531387b60efa988c31505a5486695e9218a61f0b0c1de530d9f3a3c3c1708fe883cb07940b0530b846a0b528f1c1e5023a057a08bc01f038207140499301022e478c02b8007085a00c2984c10702994c1e1aa82fca60b0c7c16b53039d8a2ab2980c02f005644148a080dd25734ae400352ff876a0ec40f581608f7f1efc1c052fd82720642743ce8707494bee193868a834b13a42404125834a06fc0ef81249acf1b646b352f987b60ffa3f9c7f3075d1f167a68ec71fd23ec43e28f80a5ef0b0c96652e98dd24bac36452d7a5ae4ba297ac3db176d47f662f858b189136be08381cb1b5d47de8fe91f6a5e70ed4978c1210d914bbe7f48f9d05b63f4a762cb5905862ec21bac6eb1d890dce1b9837500614bae1bb92eaa58b01a406b92c4a5db07b40c952eb86f200c2974cc2f07c62f5a67cc58b19f104de09b839106e600c2790cf2116cd4b9e638866f18d94b96289858f21dd4b8e82d8031026a149a970c159075d0e4e09c8392a5bf1b1c1d852dd87b60f7c5dc52db9ffe3fa41fc8f80a5b30f6c1de5265a4ca29dc2c78a6aa5af0f7c1ed8bc49adf05746b752d58f3221e2969c11902361b22968c0cd01ba0882967c37907614b3690283db1ec94b2e1b3836517794b2670783eea58f0f6c6ec52c580ce03541f883aea137028c0e04ddb9bb6426a859c663216545c61289170a58721dc8358e3aa5834b04574856b13ed4b062af856313e94afe28890e6a57b1b9c30946a58aa61a942a652bb97a6294c0a48c8ca56f0a5429f52b58b1e47a2959cf851fda0fe480152af857a4aba958c71d1b3d4abe255864ea55b032c06483f2a5572ca41288baca553091c15852a5851a0ed2951c42b09054a862e08648a53f0ae46ee82b28a7f1b5c29f50bf8b1e42fa94ec1491e994a6e2c28022a5330f7c1fe4dcb8cc6372c86f50bf8a2642fa94bc43f03153aae3308eaa9dcf2cbc1288bb28d6741ac773457184a21b6489f926b06ca1e042b886b2a52b21e438b52939cd2))) (q (ReplayFast.packedGroup 6 0x4f8e576858115d538b62df8e2c89270c242494eaf82061552742ce851d5d4f86330868ea3eb47d41f853df8cb617a29eec0ef0e5d067e1d0853521ad03069ba91ef059203040cf44ab887e12ac4d953db87c60dac0a485630e894f2616193749f9b196c1358e969bc30c9c6f04f998796355a51ac0ef2791287e50f83df07c628d220bc3cb082d3e4e7c98fcd05be3e627c9c2e105ba3e4a9ecc31b0d360d829ebc3c721d94f2618391b8a3cf10ac9e4460f8206479a304c6090c1e1b2224ec49d1081479e18d91e6a7ab03ac0be8072a7a710ac72553d18d36143a9e7c1eb02cd4f361518074a5e3047c97853cb839a0c143c84dad885e36b2006c00d0501124e0468492a793126c19f435d86ba03f415d4ea19d4232b2614cc29179e0f8c6134c2987be0f6c5df4bc198520f7c1ed8bc09d5f3e0475781751e7d4f1e5e683e3184935b69758d6ca78b057471c516783be05826d8c08d22cd28860728db0841f083c2dd4a1f943e288255ccb3b1572094460153c3a3fe0ffa9e0c3db07be2ef29dfc0fd266d4bd61ef92f4a77b2dc487f8c34a47b1b5c91e53bb83f63aca1c7c25d071d4ee628c917ea76f094497b53b5852a0ae29d7c017004e09e49d693aea76319649d850c3a0ba430c82a4dfd812202546fe53b38122024c9ac53b188ba025a9d6c017004e4eb29d7c3d11c0138661e781431c314d869b08022a75b0d4c13c53ab8e1247ea8b3c30b22cd495e1a986a69d2303440678e909c03024404a8e009d733dec0b88f489d670d9c92b4e9187ea3ac2747c6e50df9270e32989c28bcf19642f34e8d9d1e3acc74682db1d213ace16e82df1d651e7e06880cf0f3e0faa3ecc6bb0fb13ac604880950f3e0f241a78c2d0e0e0be2616c3c918593a3e7478eb105c23ae29d4c64327014e9e017802d06f50e4e13383929ccf117473389469ceb38ec6ea88310d5639d28c6d18d1c754e9687584530a3640f29d1c13b1b2d4e862e78263128d4e7e22e90f1a1e226ca949c3db25264be21ebc3d725f14e7607c8ddca737363c2fe824704f60ac2845ce1b0f3d269683589a52115053e083814e845b08941168380a7331b4c88d913ca72f1abc1c04815a2a2205203bc07703b7076c29c5395843616ea399c7330bb14e4e0eb93088b2f1b4c10c44f58b2e13d29c8ca1d04a22a3a9c7c21303290d2e1a5829105714e363409330a7171ba41dc538986ce0b0c1e14dd18b8e19846e8512787aa41541fe82bd224d4e162e093850de14e1e1958982a70b218442f8dd5087e4d3a885c6230b9619648855173a2e60e129c1c26b0cb6179a1bac37500614e0637286f89d4f0174753537f86d20e0a753c05f00c63a9a9bec70b03814dee28c86eb02b2154a416c107039620b2216d2b9085a001a6aec5191ab94de63668dd4a6ef359402b8524a6eb0f8c1b583bca6e7198c32553718f2e1cec0ce536f8cb217aa9b6c30f050d4dae29292df8d724b7a9b4c6e71fe6368c0184c2998520f8c5e8536786420b5a9b2c4dd0909436682a83d521b14d8e14a82b28d631ac42a053619cd238c23eec7dd0d254d7e19386869d0b3a140be81711e994d76087814ca6b7043c0cf5359879607029abc5270a3a0582402c2dd06020ce22f1c5e300b108164028204a6ab12642085353806601ca9a6c6d30da22f62090c12102cd296629b8a58877f0dac1df5349955643fc56a534583da05929a0c3a900e93bae046808b1dd544be897908086830c041a052a99f5a0e647fd52298dca4372898c643008d440e509858b141d03ce07981df037d079608e81e497b7194c5ed4e978b963a5a84cc05f00c20e8a7e1c04705610cee32b833a9f17461c396851526113dde08a81629ec707ac0b24f3d84260f2c6ad405980b209e279cc6e30df930ae2ad8c2a9b8f15a46e34da38ba211ec30b481f8286368a389c6cf0cde1c4a2cac595033e456440f4f278cc61acc7064e2d8d1e38b42ec4f0987a63b8e6ec89c5938a21ea754c639212139be83391d707a64d0272dc2bd108d38561f480749bf30f4c13d83b09b931db443d48cd878e23324e2c66913892f6e391835b0c6a1a9a4e2c7410d1d0b061ad87230581270e1ad8723223218d435384e10d160c9415949bb8c7e42424d5cdd90ffa363a4cdc24f2409265e1098074930717043b28771268a176a475cf090c91226e84c92288f1317dc809454d8db237e486b415382a613742a645f997b616045ee45a3a1561bfc38d850e8b0f135472d4539899e109423744738932214a200c5ad039e161a1f2c03508010f5e4cd87e285130cac954422f9f620e647ff416d88a6472a0a5c3d707f902f636b8df9240d001600280d901aa168c2f9806b00d2019c05e86cd07ca437c42f906308e6162c9038ea920823f0c7b18f2713860c3c29c85f9020e075c0b6814b045e0a22239c0bd07ca001406c80d50b46260c001806b00d2019c03290411f863d8c7718f3d0b6e21cc2fc84d708e6041c0eb816d0fee42840a643e5938a02f605e89ab13063a2a05ec5f30b163a2c2c089ba800b17cc4cb89831d16036406a85a3000a26ec2c085f2800b23ac2f9855b00ce3d8c754813b000a05c444d40058dae17cc2ad80691f86019c7b1806b208214e4002812701aa031c7c5822103520fdc7bb81d1021e16040cf878910e602f487a830f07c923ae2f9858111d5) (q (ReplayFast.packedGroup 6 0x1792888c1a5222117ae6a982750bd535b606881592092243c9bd842b25d635b29bbc08b0afa134405c515d84b609a40184d6d8dd645746b6535d83e64c8a6a5c3ff0fc61f943de88631a954d4e1ea83bea60f418c6f252f3a85a437a185c30f06163e824e6c9cd212d36661238d98a4af0f6c45f52318d761b04363933ca403047c9e751d78a26163c29e51a787c6481a09ec3e321ad04ce099813d00612ec60e48bb0a30f0404a1851858daa507a5d1c1fb1745458631f9256a1f31b5c8b0480581d2201243ec1e310f9424e2679092a1b7040c9e850bf8e4a4e5222ac65d08a91fe631f87f88ba31b9c2e850af82064f6283ec0e526a50cee1aa833a9b471b9c6d145878a66161a6d2c6571b493bae0448eeaa09314649bb4f358d6a1af4175861709d642b49af80069007041c4014f1586f24bca1a3c657068d39a636886f2822f1c1408b4e638dae42fa136c26d240136961e493069b270ddc8d34cc99976162c6644d8580aa436a5d8c0e7040126be0e8935c801b461c8e7800d135d1ec616e87b0975f0154018827908a24662205c40508161c32190c321189d1d6635c87589753050409a863c97474be491294009737197c8ef4b9186561a4a5c2c3ed20052dde32b907496cf0f542e24625a1d61ae431245cf8cb211744c2907d0d86173c2958ff520912d5622e91ae9683117478a417f829205fa2abc5190aad2aa61e58359042e106a50cc6311c4d241e0a48902920b08d49b3490387c60dac05e4337852e091203ecb9b00fa0cdc82f8bb080fb0cdc5d886e3170a01f419b8bb11203190c855407d8a5e2ddc19b8bb100fa16142808baf0dc20bac5d48da50cd211aca0d90470c722e8a3f4c36310b117161b58e048b271b5c1ed92371cd21c5a090c12110ba149a24bc7250796364c6af439d8c7646121b6c12724f10cde03e85851cfa2d541e983db1abe2d9a12bc5cb128d01f6a1b871d17621b343928b670a022ebc480890509f62ddc5548ba300fa15ac1f790f90f4e2184433885f10d60ccc197833720d61d043e387850d1e19ac1ce92550e6e125c12b90af0fd6398c2e2906e84af1abc1b6906f0bb2110c12b44978e3a2ec41f7886b0f0a0e745d48b41052a2ddc38e8bb10ad624143f48fb0873b1c945b381f507c20ffa03ec4fb15522e8c1ce8b8514321404a1b871d17621c945b38baf0b4e24044828903120e0fbc433885f10d61d04831878523aa1a4c3478ba9065e0cdc335807d1682008c24b87910f1608047184497839e38c21cec501286e1c745d88b770d9a1c945b38baf120a157c37790f910ce217c5d487670e82418c3e386930d1e0cbc19b866b073a125c1ca8fb10fd20f842c98872892f50dc38e8bb10d9a157c377885f20c61c945b38b410046163c5c8439d8abe1b34480890504f60a545a08f3500460e7c1ce85930d5e14ec8dc906f092e467c918407d8e4a01f2554c501286e1c745d8872516ce2ebc5548fcd175219a4a1a906695531404a1b871d17621c945b38baf15520ccc1f791d710d6197c334878517524a64a1c445588aa18ec6c253f38c764fcaa1dc295075d50dea1b939516cd50e68ef8b40a86f50dc5d888ff0d9a1bc4435878525f22d52a1bd433175250e4a1b8bb0a87314045d791bf8daa46faa1bc501175e19a436a884b1b3e3cd2a1ac3db16a950ce37086faa86313846f0529d8ac64a72a17cd650a324884292542da44a4be2a15c45d230550a631f8316a22b196c1e4834f2229509e367818b087e450c430934f10bd50961289052a847176c70f8384a84350846a7866f1aa1508633186691a993ae675c8ebea7a313849e8415f8fe6057aa0fc5c70cde17f2a0ed36705e5506e2df8edf1b9216ca359c6630d6638ea425c84b0d1d50663348e2ca37b02348de5221a44216ea8bfc5cb22fd505e2df887720d621142ec40ff81fe0882a0ac553022a1a92a09c27b06560acaa08d0e515b10e161b38384a81f1b94a05540d8c72389aa05c6390df950267bc8f4102e23ada38cc6690e31501e1f18ad69e170f4c785540586d621629cdc5bf10ee21e483587a52735500e3d285b2a72f094483587bd272e176a9ffc3db21be21cc43585ab27fd50062b490dea7ff1e1497c53fd9c1e437a9fdce13107d4fe66bd90cca7ef0f6c903434d869a1c8c20b4851847a0dea38cc8510e314fd60e58200a4af1c6c92b53f388aa4dba6f6c6db1bda17fa9f8c09905ba247a9f7c43508fd4fb63169380902b198c931456d89aa16b4299846f102a15b29e6cc3503f6307a1f2c10907c94b8616192129f7f046c7df50fba79a0eba1c7c13f0a4e1b1c28d851d071d37fe3258dff07793c0e38d869680fb1b9c14a90fb25c2056436386c10d8a15442a9883b09d207bc23d80e125d20c6403e8f030561186e30d865f0b6d4cce96e8bc883e31ad40f84fa78cae09a47d3522b8a32146c8b55185a66646146a9844b2455432e89e90cb1f2d4fae22f852a9f270f1c466805521d93c2e15e83bc8c230f440df417f8dea05fc3a188688ba3174423d86109e07015402581908777400c7eb83bb1ee13bde7c98f0b1dee0b6c78153e98e0e1c2c2094cf399e6162c68b53e7a4de346a9f2ca690b0229aa797c1e922093c969f285269d373cbc74d8f2502f63a9274dc17502de3a6a9f2c6b90d8e0eca300c46b0c01357e39283cb1abd) (ReplayFast.packedGroup 6 0xc1a64d4b800636b2307c0030c1d264e0018de0931f000c974498d8006354a05fc003017d26260019198930f000c9b4497f80064e324bbc0032661054e0018152873b000c1ce497380064b8a1b9c00306e525b6001928e826f000c09b496780064baa27fc00309fd1a0e00186829233000c6da420b8006082a42bc00310ad21be001886e8343000c0d0419980060662070c00301c100c6001803091cb000c82d48bb9c523372457c251284522a61fe88a7857a0cac22d4895848e0f1a38cc3d50da60d9c25087df0e7e165c0938197066607cc3088aee827304e46cb4691848e3a622f9c3cb138d128e32a9070881719746c143eb8b02334a1e3c34f07490e3610a8d96868f197405782fa845f1d049c38690832302bc0e1417f8cae458207ac57d1975035e07a8360818f213491d406b8bd650d2034cd1d0389019e0578d9703860d1c0158d1c80cb04540b0401fa5e20582001c0690b0a0e3400180d700d61c7c37d86e100ca229c1c6800301ae01ac00f83cb1f8216446af865506560f4c38c88a880cb0e34035806700ca086c7424069871a42fc03540058b8e3aaa001c00300d2243c10c84fb000901a6229800380d6000c10d83ea800717cc4c980c700d60d6c0c8832b000622a444a85650f4d000e00180c700d6264c1a7801f117601a4204840b1cfe050c47286591c6e261a034c5f3132615a40338069075e24640348067045d03662b1817e818f031c0358591115d031e063859100d5031e4b3806b078e031c2518218818f01ac00f80d9018e143c73b8d5692cf01a403282b892c317dc80f495d848e0e923acc7590a55246e12390f2871b3a1c48d806b000a0f1c6d9838c92373a1c0a180048b231c941e585909223161485f439192220e42103c1431235080e2c5901a816b081c05a820292af3b8485b49458cc248ea48dc94512231b1c29548db87aa3f2482a48af9d0e0012451c3d105e9223e367888e91330d4c1d2488f8cc223ca43dc1271ccd1a4e8168f568c4f0cac1d2c3d1015e197417e428987a2196c7e040d5816a01ca035c3a5032201ac34988af0512226406a92c5111d0a2648790fd1be210fc45188a6832304ec0c840d780ca019c10a819281ab0a2406b80d5072a0f7c1f98626874b019c0328e8501ae03540348067074a0e541f9887b045f08bc7a6487b81ae03541d2839507e60194144806910f605d475f83991d6d0e9603380651d36049c0f98289074a4b1446d8eb3122121ee03383df1e910e96033806502863a6a10cc143079e14ac363838c80d70a243498993000601ac0348067074a0ebc1e983eb10f64dec4bf86d103e6086243dc2890d260e941f581f3132648740338069075e0f4c001806b10f6049c0a18d8d1a96158c4bf86eb1b8521ee0338069075e0f4c0018d65229625fa1f5c06700ca064c03380651d0a48721d2c003074a246406b80d507d6000c4bf828907be189a34dc5371f61189e03386271e9214dc7ff43a580062464349899305120f7c1d285851cf91a4e96286930c7e255c48d869b0d260a2403286d90006263c4c3895d1f2e21ec3a08691065618b49cd898892bb198c4c6462780d601a4033862692af18e4349491b8d3644e248ac5bf08d617646c485b28d37190c349c28901ae0354063806900ce01941f990ab1e7217cc745891b0d26257411081fb28123ae41cc8f3e8d272454033806525f9189e9548f528513255c31389730d36259c34986430c7625dc4b085bf22860a24330896c851301a4032886110ce41ac3a085db05121a4248ad0ab21351a4e31389730d36259c06b80c700d20194a0582b9048e0cac1b0826b12c2363c835884d0d251a6e313897301ae031c035806900ce019431786150fb2502c32f82b906560d84133944f12ee1a6c8a48914a89f18ac84dcf3900091a6e36988f28c4f255c84d89670c4e01a4035869b0c29502e0348065056d426e4ab8641213601ac034943ca137255c32080690d37019434d82b89eab40b47aa4fbd842e426a029c05700a506460328067032102ce09f8db3016506060fc8fbd01da0602760c36b06ce2cea4e9c6591d8118de31b845713a61bda888c65f2195441e371940a8ccb199434750358d72441a7a1d2d30a4636125c5cd350586315a5becb7d22222e2a77ac2db1de93bbe044808f1ddd0dd67a18374a05b40b429d8535205540b68168537206946d66d58f3e9e8b018c26b91b49b573d241fc8f44887310e46d54db183ae36c2a26c6392701512e3788861107a23cc16d864a9ba31b3c6e85449990233b45bc8f611879511e1158309059126761e6899c89db025427654458a6a26baa21cbdd180a11ac5f554418192037428751118b1e2dfa832d05d20ca3e5a84ad111212950fe322901ca87b40943c48fb4a147428c4d75439811a0c048dc54378206143a2f5c52f23ee336c2ae8a668897196c31985eb2632112a12ec6c70a36147412e8944886310c46ec5435a3ee29d466385671a0550c629985351ea51aee35d86c50c2550b6057865d2079507e63586c3128d0f5e0cb83d6a83b160450853d98a3214949bd8d5d085606926dfc5191aca4dec6df8132a7a337ac17953cf87b6489294dc26b06a648bc3539319098a50722eac5d5218e07cc3dd85bb20c64a6a9e2c59927894e5604882f2a64f0fc4993522587fe48941f745eb8bd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x419426c8fe125324b8e0e793dca58b11444b9444f8b9a113c6dc52218b96399421591d08a431484910426f84de507a4f0c65913c14af628e886e873b274c09a839ca52b37848b584510a494a3e39290708e8f19bc3a3527987a6357a919c34f0b2121be138825f0061105620a886f0b7548ae28c93c4a44b2d3c1ed8b60a447115c8d7415787d2055c1d742998dd21a0414c8612a4431bac99649e188ba27828ffd3431b120b0284ac5cd212913ce28284f301c13e4686f886b0f0a21843e883db27fa3e4491b47218e4206f28d6c44912e5465e8cb8d14a2ef121c1d7516d841210528aec72327d21a9a66bd1ad19ad451e7fa8030a28313dc28580e0a25b1c2c98a509b87a20bea719c5630ad630c2099ce110a4e149422681329c23146c472813308be14b2707c4f901c123fe47f83fe9b8f13749f74dbf83de03826d9c58f212d366e24385269aab47d495c4cdb88b23552667c6c31752149a664c21f06b201d20aac37902a931de9028d9b246d30ce0a089728107020c09d938e974704d42944b6f98563222576cf1525fd2bae1f480e08fff0cac3ff4a5d91ca45da416c4c3121d1ffe1e9915c8fdf05ac41647dfa31235923aec24721951c663e392228cd7091c31345f981661fbc1dfccdb0b023342060d3451e9902ce1df83cb0182422c39187ef0bf219ac0598719219a1afc43647198ad2160452d40b38d9a30d4669836b07c602cc5b88f3d0e321d7487e87c910ee359466a839f0e2a2ea4314827b0cbe4af2059c143016635943ae466b97ba413c2b490cf144517e686f885f20c617e43ff83e30fbe2bb498f8a5d07c6437c43087d116de4ff48a38847048e19ac5754a5d87c6437c42f9063263e21843668ccf0b822974a024aeda1be1b344308cd70b82501452e871916e1297628881430a5610fc8c647ff986a160461947df87c6437c42f906319a64c7c665475d94ba4f6c65e466b857a0cea1dfd139077e1f7c3f7866b18f230ac63a90cf149215a43ae858918ed19ae33587ff219e39f466485890b1e32f24e6d0cd04bb386412e47ff80d6359409381430ffe297450689cd0b5a3aca3ffcba316e21ffc0b98eb28cd70dac82e92f30cd61d1443081f302d62e8c3de87d1277a4c4c1e7814324f11fbe28080c08fbf030489c83bf183e140461a8c2b1862433c51b93cd1b8d1c663de87d1227e48149ba8aed048e0af432b83d1225919ae1b5905d0eba4194979874510c221ac26c87d10f0a4dd4989923706021fba308c3d112910efe89c80c117be2edc5e383bf17ba2e8c6158a23219e2f621dfc3ed22722edc5e38721037a482c59a8e4d0536383c28c8d65024e14949108585139903060608ce317ce0efc3358b7b0c223342336c1490179184661f836b07c61b642c08cdb0e4a19b40de8cc70c22299a336cd65121e049c85f843f1c66161494a466b818233441df80c119062dec61f8ce317ce0f8c36c866b0276433c663858f0e2e49ac43f82471dc236fa335c0c107da30fc5f3836b07c6299c8018e4d0c22191466385190dce03041df8b7b19c626546b29049121e049c09a8683087e26d41bd82371d162bda308c1490b1e15321dfc0c10286265484d40c1a4160efc1e586110cd61c641f180c116f21f7c7ae8e37032e049c0c88af481830f8c1b586d307de384473e886110be19b43e890630f8e4dd48f783a1073e0754087822b01811c6659a8e37236e2254559466b87962f7c5b983e30fbe3d740cb8127037e086c6d94611986e2d2471b91b7112a2b1a1dfd20b22721c641f7886110be1ef43e890630f8e19ac30886d306d60efc1de83a1073e0c240e8810f0456384473e84d901822de464085970e7e47fc3f7c0ef0fdd030673e83bf0da635fc2ba8b6f1c6e0302308c3ef10c21f4459a91411c6e3d7445f81f31566049c0cb86108cd70fbc42f87c720c644e461e8935176e2d2460f90670da646dc9118e7d1bb2165c39f866b22d948763318cdea4270b0c40a520b9c32050c84d51998cc630ea8c3c34f1f863a628b0c0af1f7d4576392821b082d37de3928df6a2971ebc911514587c60dac366906520ba3fac430885f10d61d740e787d10f8e1e1426c9375073e48dc0778492845f198c11744978436382424b90be8ba3197c2e8514197ce48945e35139a5ea2f1c97a83e3183d44766f582d4a1fb16fca13509b84ba149a830c2c324c5383e59a8ab3176e41841288e0ea0c32f9c511906117b1354e28c8d52879b2394293439185862ed2139c3cd0a560e4428e851b04e60984018505b81960c9404282b49f93077c0b24fbf8a4e14740344fa386ce497a034c06903853d5e8a084169ea711340184f43a27a431c12381271d0d3cfe21f91cb22393b863c28e869d570b0c33092131f4648ea745cdeb068d3a1e6cb9145074939fe836807c9b7f36fc5bd434787a20d1a38ccc3719c6338463d8bdf0e322dca73bc0fb010903ce8f180f29bc31b0c9154dbf84a22bda6dac1e7241506f60de813b102136ce6698581199502fe1ac80be8007000c7a14529800614a2276c00309d90dd600183749b5b000c6df4d6d800635b26c2c0031b090976001825c9b1b000c8ae4133800604ca225c00308952ea60018ba89b13000c8c344978006125a2e7c0030b9d2ebe0018bae871f000c1c74d5780063efa31ec0030c79354e0019232869b) (ReplayFast.packedGroup 6 0x3412453c00b19e61bbc43088670eda217c3e38125028a0b643de8fc3114e47c41b2913d2132091c2fe88ab1fc1229e7e1800b024a05142e38cf30dde219c3b686ed111e229c2358e69029217fc3c4939f0c89229e2e38b871e7e42ec22e8d08911f3744453888e8f133d443c48f77255f4f4c2414fc3801633cc3778861028a21ac3c287bd1f863d0c50b4fc39f86002c40c8cf30dde217c092814520c60a0c13bc27717550a0e43087bd10be44f414190c69f87002c67986ef10c2051443587850f7a3d0c5c145f1951234145b38c6082cb0bd417e85f11f8504960058cf30dde21ac3c288610f7a05147a1807c823f058c0b2811f02494a6e55e8e3718194a464c28482a4032d745b2800516d147c650d8005141d2a8655080051555475e50b8f3f1511470e123887aa2bb117485dc8610f7a217c8e5915aa12b43cc1418e60a0f327f433e8a3e9f7b19bc7344f8b8cde1bca777d2f305f917f62e38dd10cc2223c15e85fd06560bcc13d8fc29dc311ac8094e51982a306c5f88e198b7e470a6b8c6ed287d2ee665580051911054e06f8152955f18d494d499f8b964252033c3d100cd26761e48fbc92df1b5c8eb47b181ca1ec2132ce1904c925ae319915c8b3348ac2cc49278e3e30b243ec10110f9239e0458eee91b70e9c90048038e0a1c0c1a1419f8dae067a088c1111f150e5e030839682a7034c0a9459583aa16523f5c03510051d0e19593f087cb05ec1f2473781de4f2a333c1232199173e9d885ce800b1b6c002451da0d638dc2e08e3b156a2abc21f86d1269d002e83c800a87c33ddc0b183dd8a3a14aa1bfc8db18c5016e37a885f0f8e38dc02d8ae281e73ddc079425993da19f450441ad90c220f483585c11c7606067068131887e00561238228801726740054013981e38dc55f400ba216004c37a886b0f0a219c3a088610f7a04c400a81270302002c6088bcf07ba05ae74382471771002e0098131002a060437a885f0bda1b4c87981ad0016258c52782831911002e2f6800b04920d94435878510be1f1c83188670e8221843c9816b04b20a0c9c68a8c850701043e3836521324a4212ccd7113ad05ae536899f1a12199485d923b05e2199c0fa816b0fd60e8a005c9fd00162bf20d6d0f30da6060437a82d9035a293c0058c88835b43cc12381270dea3b84435400b8082217c3e383652132218441e812902924cb41d1800b1a5239440d682588303049c37a886b0f0a21843de906b10be170471d8e0d1c6e3cfc21f824706fe472c39a86d123e23a1c55a40158262004c37a88690e86219c3a088610f7a3984711937f07061abc355828318222f3c5158665030200541eecabb0717198c91d4015924e2f3c37a8861107a0b647498dcb26e60f8400a42838dea21843de83830d5e40fc1238e231cc220f48358e3b1c6e10fc5578229868e4abc4d94131a416004c37685f90dea484414183730217049c42f880d10c220f483585c11c7638346208441087e011429585110e6a08a408581310ed61ca402f80630a82239a141d20b00260a0c5b493cd16650a0e009828324160dca141c01324161bd4433874110c21f441418ebd07162d0c82b8a9887171bd443087bd26260e2c504905d13d90e2e42f87c710ce1d045b3905715350a0e37a886120d6004c71d843f21e1004e885920b00fa1bd442f87c710ce1d0443087bd0bda0e2c0098ca91a0e303c5458d470da20d948798149025638141d183dd045a0a0c3cb873720ae0962009d20b0dda17e41c5812700fa1bd4435878510be1f1c430906b0bda38dc8db8255048e09341bf844100263a1c02dca01157e2c045b38ad280271bd442f87c723e24aec5298bd312de25ac3a283a30252004c187805a888311042e185d8a0f318bc80e4f3f8dea21843de906b0b823cfc71d4dfda37638ea4cec62920390e2e83c807c86e72cf45d2922f16c50d462b5855f14e1029e32e80a706a10d0e17e82fb06860b5a117c3ef045e219a0a2c65d1bfa26741c581450d8e499c1b94a85a6220aca53fca7f0b022a12a05d337056150268a785170a814ff662b858118994fbe1999236a79b1b4c37793bd90ce1d0441c539b87c61712358c1490d6238129c7d2d51afd4a46094932ca51b4a3494850f98cc643e29c6ca8b2482293a996c7c7029238141d18225061e0a0c3cb872b0b92145439a522f8cc6419213bc07d24822d92132c143040e14ac13b82648f571eac03e519782c63ddc28e85269bef2e1c2b18a1a88930f241a78df684e728ac1ef8a4e84cf3d240ba8ebe826f050c13984590892099c09b515d88ae48ba7fbc0550a593e9e7fb91969773481489e8bbe8e8f1d1c5d040a987a202a47d34ac9988a2b2489f8bb89d7b01f45ae8b4b154219f459b4cf38d9e4cb2192ccf30b123af2119c35b05760ae41198325064645729c3d0cf08f31b9c23c8519282a35929b7d0f316c14da603e825121e648145e15359956209445e7533188ba4dba996c6d10da62fba891d12307494a6e32b929a84cb0994472531f851e239298ac6ed01654c4e730934900fa2da482e8b56a5fb01f455593c916ad16662cc942ea5eb011c15a52f3808e0aea8a2cc9d228a315a978cd2707e94bae1ef8d7e8133065c04c9358a5d3131408b928e9fc30f7c8328fe110e54a661f68c291ffd417616190c29fc319dc82e886b0f0a)) (q (ReplayFast.packedGroup 6 0x2a61a9865702c9016e33488f2802b4a0c2e081312319002e054810b002a05b4607800b182a03cc0548cf30dde21ac3c2886120d606b403e84fb00b506b694b821880b7301c51781fb181e016c201832b12ba363a0b6c16d24a602a20b6c0f3002a02a40058cf30dde219c3a088610f7a217c0b681ad0a3a407459f8a990c8225145a1416d99e62cf46068dc502da4d445df41ad801633cc09bc1ad0ddd04962e0825c81e700540058cf30dde21848358bd117a62f3c6e28e3b087e0864377886120d62f3c70682471c7620f459981f926b10056054810b0152494c09280f3001602a4116801519e61bbc42f88a703ea466c79f8a0b27b62d1a00accf307a24c6c09b84530dde00545b18331194d00563778861107a41ac00a40f3824a08b4054800b19e61bbc43087bd195203cc571845304324da2079cc8d14a60f440794125845a02a40058cf30dde21843e8906b024a09dc1b79253111e114c2e3885f0f8e21843e890bb04b22d9c1bfcb4f0b022d321b7c2831c7617c421f821885072bf433e8c4484ef049411680a9001633cc1e8931b026e114c13b82828663171c85d42778dde218441e906b0662171c85d827723410cc63778861107a41ac42f8789002b38342e080148507114c3778861107a41ac7e185c7217609dc5c041258152002c67986ef10d61e1443087d10f7a0494229821900fa016c89e828186fe2c7a09bc3d1026d08b627d80a8821718ec80e40d98b8e19c423685fa8153002c67986ef10ce1d043b686ed01b202a45e38be117c64c540858ab3128a118c5f2410b8dda09ac23185fd17c902a606c800b19e61bbc433876d2416042c0548283045a2f24002846b08822f52116c00b19e61bbc433876d01b21bb4905810b01520a0c1b787410a2e11ac22080d9021602a42e3800b19e61bbc433876d0dda1d04905828306de145c23585ff1cd219cc22188610f7a08b4140912b0ce20014560893108ba0cc228bcab5128a118c5f94443966e00142358b430883194c31a89850906404a1b7c5c719e61bb413584630bfa3ef45f9428399e61bbc141836f08822ac471b8bce8883171c67986ef10ce1db41d1846b0bfe1d9c43087bd10be39a43388673045a0a04895851d12522aec198843f20990cc6734846b0dde217c40688610f7a472c87785411c8e1c44198873e87472fb471b8ab486df171c433876d10c241ac59b88dd11b22cf454c846b1cd23834220824b04a617fc3398b3105021e5c395851706de2162141c5c719e61bbc430906b07463e2c14143a3887e4a8c71d933517d90a0e41e906b17da09de00a8e0c84bb04c471d41f9887e08a2054c10b0dda0364905800b19e61bbc433874117a601f405481f9157e09742318c1a84bb19a491d41f9925e0512054c92f19e61bbc433876d10c21ef483580131b8a303c0fc80a906a60e94123825b070e29742ee41f99ca2303a085c6ed01b2482c0058cf30dde218441e906b182a2cfc5e8810b03f22af412e8463182d097637788670e820e2a0fcc92b028b117432d826b27be4cfc90a85cd1865042e60a8c0d2536042c70685c10261042e6068e3b1829036606c920b02162d6c63f90f31cc23cfc12381271cce31ea085c6ed0016051406c920b19e61bbc08581f9262a118c2e388670e82457454f894516f107e667986ef10c21ef4579807d1c6e43cc86391c319bd042e1418ce481b305140058cf30dde217c06c86b10216229c0fa86b10b8e33cc3798f210b8e33cc377885f22b614448738e6083eb171c43087d116ba17c485d845d1911042e377886120d609740a1826f0a5610fc71d8ca71912171c7c540d98dda036423180d924160e8c13b85c7028a002c67986ef021639a48ae88670eda00143d5410b8b8e33cc377886722ba1d043b68b87128a2a8206cd20b074609dc2e38145001633cc377885f0f8e219c3b688610f7a2a242358e690bfe19c4339806104fe03647f08a1516ce2d4206cc6ef10be2034430883d0fa241ac71d8c4108823cfc0858259088603640a481f503f25022544c8610fa21ef42f88afd170219f456445f19e7e3af213bc3a3028a002c67986ef0dda17c44478463111e1bbc43087bd04ee23f689e91c3218d09de42f906304ed223e377885f0f8e21843e88fc30f123cfc12c8b6716a51e2640c8a89212a2e822f8c85f0f8e2184835825d028609bc295843f1c7617c21d1c145001633cc37786ed241601f48798e6100b6091c093888f0746118c42f87c71516341c5b38c6287470d94733885f0f8e219c3a08a8b1a0e2c7c3228d47029248ec3c483a2911f399c6a04145828a223a141c81916ea29841418cc0911f4e7c98a4145801633cc377886120d61bb40a286b12416223c1a9846311fa171c7c591f1191123f667986ef10be229e40c88a716c9223e0058cf30dde0514358920b10ce1db4900836511fa01e444780050a263262447c88f191d23f60058cf30dde219c3b681450d62482c900885f1032229e528909519151ac667986ef10be20343e38a5325763234657846b0d6215042a186ad0e221bca0a2c00b19e61bbc430906b0dda04940a288a706a6118c47e85c723ae3ef45c091f192ba38328ebc8610f7a217c7f0d0c7257e456a47ec6ed08c6475c376846305b233cc47e40f381e64a7247ec8190d1a1bbc7e1828311fa3f827e1cb831e7e) (q (ReplayFast.packedGroup 6 0x375202dc05b219e002a115c71910bd04e610a813880b7016c06cc9cd0015016e02d80b396aa002a02dc05b001602cc11580d90da61bc44338741027613ec141852d262a10fc2af8dd51a120e2c57e40d98da61bc442f9063027614b421f8dd508a60362115c22b0166016c91786d30de2217c8318d0924fa348a141c13b071908ae00586d324d2463206cc0d919f6159465f40d98abe46a466940b38da6016c37888610fa2002c376813b079e100c05980d90abe14b48c7828281b3016c00587210da60f3c20186f110c21f4437680b310be418c835836f06fe110406c85ed2352451206cc00b02d208ac82e80d9154d08ae36986f110be418c8d48c5681b34e6436986f110c21ef4863804110be1f1c1b2909910ce1db43e88d9120ba0f549a98feb21864d1c58e87451cbe08ac2e38e6900f203640888a3488831b4c378886b0f0a30a41fe437f8da61bc443085c1231a3cfc21f85250a2250141bf440387a204ec8b043cfa4a2002a13bd3b127423844635413f827e358a02dc00b16aa016a132c86f1d2d088e38481bc80b7016c005822304530f3c6fa838e8447002c02d813b09f60e3411182290abe4c52114c6d3027613ec377886110ce41ac3de876d219a1c842969315087e38ec4b28b631956324c5dc83650702329c1238e11051e397415e91da82df188c6dc40a987c63a4a008c0110ed5016e369800b0152414402d8e1c8153002c054813b02de11747338265048e4dba0b7c13b08ba399c132824721e64972054c6d30dde218441e87bd20d605bc64e85c11c76383421f8247040e08a4054416f82de30a45b7416f8da63cfc9418dd5048e10fc2c0820716bd016e8d7843f20d638ec911919a8017002c02d816f145e158c2b58bf117c6243c23c8df1087e30540c58c0e82df09dc369805b02de294c378885f20c629c493e8a7c82df05bc13bc05b0da61464905852704df01f40938e9c82df002c2b5856300b61b4c66191970de221843de920b00fa431c093816f0a5a3a6c2538f5080b7016c8e4840280b7016c1378a2b080614649058d650a4a09dc503440384de016c0058a250ab628a42af84fb144509be005805b0ac615ac2b4826f08824724201444197d637c45ee426f8016016c2b5826f121e10fc9bc886517bd09be2b1856b0ad209bc201c4fb17b109de093843f1ce909be6018beb17ba11e44879297180906b689e824727e5016e02d8277001609bc22084fb239206b4198d39904b3091ca0f41ad941e157c506405b84ee016c36983310de2218483587d1035a1464292843f1c7641e20d6c33104ee016c005920b088213ec0d690c114d906b636986f110c21f440d68258866309dc527827700b627cc930920b141509de13b91c900160cc42018e330016158c2b482770662100c27d8443a392310a198c277001615ac2b1805b0da60cc46f88ad90de221843e893c9183d0cc63698c7512d2049c37888610f7a431c9058b5c84ef482c13b422396ba2b6c9308c88835b1b4c37888610f7a431c9cc885f0f8e0d9484c822280b7482c0d6833100b5088e02086f110c220f42e08c411baa093442c810d0846088c6db405b8da61bc4435878510be418c43087bd0dda3d0c4468131142a016c9758a1a82631bc4430883d0261110636986f110c241ac2208a13241a159428c8a0d0a4a115c21f8e3b1429110636986f110c21ef483590c7024e14b46b291f71bfa115c94644038da61bc442f87c706d60f541d081730b2d04c62e08dd5026241ba198d39f04ef002c2b586ed04ee13ec2fc42778ad21b4c37888610f7a41ac13b85191aca1494093843f218e38ec5cb42778ad2158c36986f110c21ef4835920d19f6431c0938dfc835b09dc50583650da64e7c0d68a4e84ef002c2b4856b0ac61bb4369833104ee0dcc37886d310be418c22a8c81227235fa1b9c4fb08c50cc6005856b0dda17e427d800b0ad2158c3698b61184a3b04643934b1ac909de6438df118f106b637888610b8237548ee885882db172c9dc41659cce251c085c141026a263202dc4630c6625ac2258457263209d45d1400ba416002a00acb910749002e00a81ad17a601f40058abf1f222f0a005c00b002a06b40b6827718360f44135865b1f9a042c60a81650d9e0cac02d427780fa1bd443087bd20d6303c4878d65087e049c6ba416d826e00540d6816d002608b6905807c82db195c1e88015035a2f4c116816d180d08b69ff8bc283eb0b0c3379262835b002c8e486f510c241ac487843f1c764a620b6ce531ad1005690586d3002a1bbc43087bd00161f7c03e4015802a472400541378c6a173a054cb61227e2b7a00ad20b002a002c09b86d30dde21843e887bd01521f7c553867d16a104de36986ef10c21ef405487df16c502a636986ef10c241ac0b64015802a07d400586d30dde21843de8137015206b46b28127218e0dca0d6c00b0a323fd41e883530c5206b4700825b12e6174483240a9826e0f44376943f0152091c9cc83df0e8d04de369813683eb2194005416da4e238ea079d3bf091a3b2a00ac00b10ca05b428c86d30dde21843de906b1fea0054123825b1c1a2d8c4b280f2802b0f443778861107a0e940d6832b002a372c65541ad86a6195c3148eee82db14641e886d30dde21843de906b0dda3fd4a1f80a9275e091c12d8e0d16c603ce7e281270799) (ReplayFast.packedGroup 6 0x48c29340098d9a199c4b486ef10c241ac0938bd11c7610fc9d980092506091c4ef8ba9028204d41939125031610f498f88510d91062e2928e5d11c9002611483cb25f6062c391886d06b600220c5c3cb07a6199c36689690dde17140c5843f156a049c6da8ad0956b1b344b48ab50ddd2b465e981be8ccf0f2c09d81bf1b6a199a55accf310ce1d044308bd127c2217c3e388610f7a4d249cb8bcf16862ad45c345c590be1f1c4308ad1142e2cfc5c185c516a52b463e887bd272e2f045684bd3824614aa5e8c07d272e43d45694bcf907a4e5c03e8a0914364b8450b4bc99a4e183a5e3c04709952f0e35a870c978343fc1b688be97730fbc42f87c710c21f4436683e3270a43f48a58846974340bc2fb8fb896df0f4c8f04b658e4a1422599c3ef10ce1d0441c8ad496630fbc43087d120d638dc03e85c11c1a036497e8b429647363c983882895bf18a422047ef8fde0e820cfd0630f8e067a4b4c9691c6e4832564c4e90ea12ae61ad862926c52ad62e28b568a4300b4290400d8732003219bc5d3066d18de28d926687eb40d431b42cda15a001c0f783190d820b3435a83f51bf60ed2558d1f501ba0fb414a92fb087b37ec21e431b8636416a413d20b104d2a860ea9376801b0c3c0064a8993ca4df2441c4d9110529c670f908094bb33fc66b4a538a264d4251ac0df22011fce1e582130835042e361810b0a550b5e926923105ae00ac3f943dd87ba0582517c62326c50cde1bb8336944b01d40c383ae93e7082470a41e78796079a4e6c2bd1ba1266e6f192c4931b0d3c00440fb81f60bf22d2c7250b7601d40f785a48d33196c17e42258d3244e42358bc080e308949b8807092e31c340e282150e4d028e0518f8892d710bc21b46dd87f63464a234437a13a10da36dc6dd17ea1b6c60c46dd8dba1b7c688496992d215a42ad89f692d327ec2b18afa92971604589459780d6165a498ce890e1903ce80980f3201505de0bb82f092370a7c48d80848fb73f543ed81c0925f031404247478e8e3522495c0311aae04542a8491b90760ec2194d1f5000d02de19480b684fb26ac6fc827c91e71b443678d0491b3219494648a780164b5a447d3c1278d220e08785948fbf49fc64847dd87da40da3d7d0b124751eae54a8663152d1e8e2938d650d724a2a3cbc90f00d51e266bd85268f0f11ac3b5c561201d1d9e9768eb48e8f319c1618b228e8b42342654719a03a3e140b98f508de70bac80246b18e3a50ca352c0df200d1a6699983e325ba308233eca97152626ac547467393fe280c4d589fc84cf099c7ff46719eee3a122ffd421204517f60be8f8483cf357c2c8821b251e36540f384c70381165e2cd85968be345dc03a45d18c86389a2e7c1b50995165e67c901a8a83160469f41719d963e140b88f508a3b16046954517a8424092256c2eb095911b60d2848108da1542256c3892049129e85686a5005a226a1e7c3cf1dc911e636c838a88db037440d445798ca2a3460893db1a110e8e1d1901c889707841fa4441888212b21bfd43f00d70dfc03543899db61a621bfd1f706fd05d67d881751e8104fe1c4813e8883386c8ff43d99f1a3be416f8fa0864f0c9c97843cfa1723b621d1d0d31d950e4e685858f1a490e2e331884a86ff0dfc2b3855914e90dfe54385611a050976937825c8593162c808413f827e4022140c14918150976680858f27cd08a606f917c82d707bc4a580df07e904fe763848d201d04e64c689671c7904c62b5855f14d903663668663289502ce2c187870961004632b801080b70e941a383152679004e9fb8c6080230d4c14a862925ea0bf2005c00b16aa02cc00582290022016c059800b042a01f49d180128167016c0088c070b022ff2008c0b30022002c114800b219e002c02d801101b22fb436886f110ce1d045e787210506304482b8aba81b30364487843f26f1036602d813101b221848358e3b087e46bc005413180220a0c00540118022002c09f805b001604c4008805b0dea21843de800b0276399c12381390b022cec9028bbc82732ce4088d2051775004600589cd00b6002c098811100b6002c37a886110be05ac0b490cf002204e20b5c581233a2ae483640118fa21ef40b58b3d15762efc83d938913360b0c0848847025e0f64008416b8a3a2ce209ccbcf0a3a2cca088c05b00160444098d251219e413a088c1110dea21ac3c288610f7a04ec09886d1219e04ec743921117da091c8db4131826205ac59e41118dea218441e906b179e170412e888281b31bc436883a32421016e06c800b027e016c03e86d30de221843de913d048e0d9425081271cce036606c800b02d2016c09c837f00fa4e6436986f110d61e1443087d105021b4c37888610fa2217c3e3836509424e6402090991c6e09344678ad307aa4d4c82a93470e7e0e8472f830105921ebc3d185bf02224d421bfc05b19520dfc1c5800a871b0f8c6ec438b92e20e3a1bfc05b02722b8c137ce3700f904e602d86d3001604e4378886110d61ef43c28f43072601f209cc00b219e016c369800b191a0dfc6508215027209bc6cb437f8ab60dfa13ace6708ba4e8413a852886ff016c1bf8cb50da61bbc43087bd00160e4c03e87dd0656448a1bfc00b219e016c0058c8d0e42016c0058ca10ab604ec1c98067123601f21b7c09501220bea0c0c5c10302)))) (q (q (ReplayFast.packedGroup 6 0x14601b829503320fa401e821f08124a7c0768189010a063400c805081db066420480370dd2171414a803d056203b42038b6481db102410f929f07d202fe13c85e300320154028c1610eb100de0cc83e9007a1c9487283950342361c0288047006e0d6415482af010a3e14789801b0032012416781611e6239ec4db8f50806f014401b83e907ce081432280fd253d014601b83e907ce0e54028835b017e19142668fb5056e3b2c7c28061249203ac7eb808d07f60c248e791b9039607247a881e51ee1014615c82050c8900de3928d8707d20f9c1fb8335062200dc02382a3054e0a7c028835d1c1d01467898f851fae03b47f68f511f3e0c0402f81cb058900de3928d8706220cd414683e907ce0f4c2d3803700a208162868e0e806f0fdc152829d1f0a3b2c7a881711f3e03ac01b81cb0409014632282bb02e2091c02889990ce5068601e8199043e439420481a1253e101c322872510d9068601e821f03420624042804d0a5906860cc83e907ce00f4392840921ca101c14684f30a120a1a0ccc03d0e4a43941ca8c2d042201d41ad83490b7606640d081ed28760ebc87d8e850c8a0c447c28ecb1ee203b48018f511fae03ac0878db0842300f410882c70dd20a54a1d92cf02c10b1e01e821119920b1c0c480850032058479242c7807a084487282c706070d244b642c78e4a30b466482c7075e0ac40b0802b003209e2163c28d0522038427c82878c8a0aec13c80591fed03b626684850d12404c26b9024807b43941fb806b07961c3c1f4803d287e17b437482950b8a03b41438047038a050404287a306b20ab43f642879f020b1c7d88ec7050e03ac1a782d1017e3f4c2668492858f072c0e48f4d03ca3db2143c3cb072a21bc3e240ed9f620f9c1fb839508123fa41818287239e1edc0768047273a1fb2076cfb11fd20c0c76382b101da0ce416c8c4f00a24c5a01ec3e907ce0f2c1fb872306b6356c5548fe901c20b1c7638047273a3c3c7ce8da5007a44941808fd2858f13347f487230d1a0fdc1638fd3265e4492163c0ed00ba0e5404682c706020d047d887b50f660cd439d87911e9a1ec40e88f0f03563db2387c70f22a650fa387c2951f621ba42e285ed07ee0e547ff943b10a24db40f2834f05a21e6c7b6870f1fa521ce14e82f890df079447545b1972216c20eec1dd01fd204e2c58a2e8eaf1ba489b44f589ea038230ec8131dbd0ece38e944c84e309c41d9444f89fa18743ab42718c6a4464138844e8eaf18d41ad8bdb09c21a2c3ab92fb05220d2c512929e889f0a546d18967265621ba1d9c63513862f6c270844f04e21bac437896702b64bec1d9461d8dd2460c30e8872945f1b5c8b18dc922a921ce14a922085d30ba49ec48698da21b3c67e47798c46172c94a45b18aca437c434877910e62dbc2d8489f8c46172c8ef8295264213ac44f83490d0d227e14a85cb0dd2188c8ef8f351e2a4c842758a2f10de10ac2f2935f27d11be631b941f257a31aa30fc6e50c3e1be4383889f22261c042e582951cca3c54215886e977309e402c9164956b162466548eb80ca06fa472c6e915691ace43f920689574ac406980d1019e168499343458d6612ac47542d78e3e2cfc1e480af08160e941a38e41068a485c16b42e98a32364c6d640998f821eec1cd91ab05d2026445f45f58dd2171414a86370bea23940188abf0a4d2e8e383870b08352d4e66d85c50879014e0a080530a552cfe1e583e922d92bb636186c715d92cce33192c30e292cc67fa843c8fb318dc4b9845f028214b23d1cde10dd2171414a87a30bea149455f92ff006210ac3ec44598c5e0a54374801900fe116497f82b70d8e459255fc379022a2afa2fac0191fea1b1c97f44118bea104426547fd8ffa421258bc62f27692c061118df495a31bb42b2858114b621941364abf852a452255ad149022a4bfa427d403109d2a6604a809105f1277e123812700cd262614b92fe92d34c1492683b090a30a54374807528764b3c8b3469181b603743454667812a4e522e2c02b06ee0a3497f443da35a2622193c2f5249a0ac2160c877057f1ef43e88bc083cf096c1348ba31b19062e0058009a4160022054c0af07961c8c1aa886d22ae0b02004c3ef10c2079c054843f20d638ec004865d015e0f2c366818b0386065c15f840d074a091c6eb418b824e062a0f3c00907de21848358d97024e02a421f8e3b03171974057807d0d223cea054d0f100130f2c0048213042e02a432a872310da41cc7fa852508a6021405d40a9831614b4004821b04260fbc430885f20c6049c48787bd12d20c9c5988b330b8a02a47ae8a988247130c974400980121c940de83cb09f6048c0f3928f087a02ea2e2cb312691079e004870303cd10f607e8084801300240c5c3ef087e21848358e3b00fa4e5c5698bb9157d002648780088247050493d400980120f2c091872324d9048e9d983cb07de218442f906b20c6048c0c5927b064e383471d8247087e2b44295852901b61b1c1699178864f01f49cb8b1715a62c048d38abe83170fbc43086cd024e04ec4b48bd110c21ef459893bd2691048e1f7886120d6048c8dd90851c762cc4592412387de21843668127027625a45e888610f7a2cc49a4916f134500261e586670246049c36689690dde2184835800917a219543918e3b20e62112091c1bf1b6a) (q (ReplayFast.packedGroup 6 0x481c43b906b235e423c201843f19ce0ce457a45998e3a124c61e92b117ca0dac2cc8231092e32042e581bd14c9172e0a48e050a9a1e642c287e511fd166638e83170dc64ac40de85990a32149ca1786371036154c27fc62d0349124e2498be507c630f2249cc3d07b64394640419fa81e124c0cf91070461067e61e8ea919020fb45f283e306d613fc5328fff033e1eec3f090c725f2049c0f9818f028e240c2a68cd90b0a139227fc49305ae30f21cfc6d9073e4b5486b446d86ca0f7c92d42d786ce0b5c38e92b11c7e2f9411883e31c0a1f243de90c7024e1e2216bccd909fe320438f836705ae1a5c5f2823107c619b2228c5190dc6243c293845108da505216bc2d715ea0d9c9588cd909fe3204a068ce124be33a216bd2b119b20b5ca26871f0b950b5e1b392b119b205a416b85cb990213fe0fd8eb309f2049c6b2823085af33846748e25048e0b5a27cc9cb27ed124e9058b78851333845bc8e3715ea0a2412392c918790a26057865d0dda0d1c15e8e99289108c624984ff18ea0a2427c8cbf08c613ac27c8cbf051213fc63a846314322f641b2823119822ba466185c70cde30c4161859787c637fa144c23109fe31d427c8cbf19823314334859705122ba466185c718620d9c1618dff07c650345ec42898b2e08c46608cc50cd213e465f85cb051217461758e588b9732ec2c08cbc8b2f33146638231237e330227fcc31046248f427c8cbf06ce0f6c27f8e810e2a091c43b887f0fa21e1496c9237057a0cac16d8ae90cb6228a27fc231198219bc66144f9986213e427f825125ee330a27fc231198230c427c850d198a13fc574450d87b63b8a27fc97d130208c4660923d186213e427f8cc721c2195c0bf8bd90cbe432c7cb824710ee21fc3e8878507a2449a27fc3db279e3d8471b90671cfa1cfc07781cf061a19a489944f998620d9c118923d198231d427c8cc70de24b2471b886110ce091c57487d10e820f248ea8cc522a63c2c19d44f998620d9c1188cc10e3e26ec662866920a609445748c2d1c6a102a275c63f0881031e9cb80c68463423c1184493a4162db2118c231198a124c32f8cc704af1b344d186f0846313e412b8cbf0926197c6618231198e1b3427590670de2091c430883d24c60af419d8c7507b630c2118c4f906a6124c34084f907a202bc4e3823108b513e6574920b16da095c65f8e37211e331a12bc7791f9a2ba4a158cc504ae331c7148c7517b2188c2e585e70666482c5b682470d41095e5ec84930cbe4d34905825716da091c89e87bb20c61c541f18c308927482c5b6908f198e124c2758cbf23be4e645ec44eb9986170461c4493a11e331c661824707de219c3a084930c5220e46624493998e095c65f818b052a1ba488486150d76371a242c6d9271e0e7a22ccb3504a22aca20ac017125d10264508b5a880f162c2c94405a80e2b0a1fdca1f20050fa60c586e905310dfe8db8e7e83d707ac03242998316175c32a82990d860dfc04b83cf975214aa1bfc5d703160a6436190cd08a610fc2eb818b053216f46678501112e427a14cc6550c520f3c14a829906fe4c84309845308be1134275916b1bc2433c1f4898f0e0a0d5c21680470fb50fa690580c50a024ebc04290db05690f3e3918e5720e10dfe314852509fa37821aec939079d0d6611a920b04f106860d08c0086931ff476f430984a20c221a0c3ed000d0ce61288874859f1c9421441a18b02302c16781a1044704ec11182150389068651983390596130c0d083410b7206dc7ef4341859e28cc19c82cb0342050c5a2812708ba304c21f8e85136a478c56183d1038106866b281a1232e163219cc3390cb219746098c1d158617045e2852d0432049c4578b44867313ec5f3890f059e104409f84fb277e14b2167c4fb098a0b3c8d780468613482c5a242cf898a46bc51984c5121e05a440881b50ce10b1650282c3148d0ade9058b9f0a32149421f8d65024e472469c82b718160b14163ce4f10610b1671d8d3c856f359443282b7157e148215bd20b173e1464292843f1aca049c8e48d390c6e274469e82b71636363416283471a7e0af43318ff0856f094415b42c586a636341d242b7a2f634f214ec5470a964272148c6031bbd0a1e86686b90df9087e51483df14990846a18869283bb07140ee81c2840b4b4479641a19d36077c9ab407f8bea03b48fb86ed00fe40741bf80bf1f621494951900f0b36406c34a8961064903b62cb86e50b8a1f6203fc28d0fb100f69858a84806f1be400cc497003200dc03f803d08ee0a544b388e5034100f600c803701da0a8c01e40ed803213f41028019006e174405f91b10566091c0d0812716a61b2c2cd80510de203b48104205803200dc146807f0879068603f83cd051a02fc2934037803200dc3748295162e18bc2e2834f056e116413c4037803200dc01ec0bf21d500de01b828d007a00620ccd391140900de01b82a506b600642e8832b0b36014476590211e62499412e817b0f4d03b67648b7c817f1ae45764037806e00641f483e709fd0146175859b19f217fa01ec141087900de03a803725be366c1d74037803227cc14884fe803306641f48037052a014401e8359055e021400c801d02c241148b5403d8b2200f2028c037007a1c94028819907d202fc2028414817f1c946c386e90b8a0a549da80bf0561) (ReplayFast.packedGroup 6 0x3d9c7a0810f0a6e05343ba877d0e721d7c222818b0add04760078f791f62038c26284bb1df23ebc212813f02c63adc24781530ada14bc08e4163830a0b2a0a9c48f02c504fe25d8faf001e3de47d880031e8204fc7da813b091e063475b413f8a6e1094071856d0a723ecc3fb84df0b4242840f489af1ecd003e7d8800f01c6385c09f84c508a6148c26184bb1df21c347d781530312060c75b8f4102eb123c29b816383b641f20a9c0e3000639e40f181df1f66420c932413f9f62038c7d585250a32069c0d484871f663d9c7a085352146161a007c13b001d02fe4208fad091602fc118411d8ce23eca05fc53302a5003e38480031c2e04747bc8fb1001e0b2c262845309763adc77c8faf006602fc7d684dd2152143a05fc0e30006123c21284cf27aa15b43a48fb322a21554237871b0bd5003e70b8fab0a4a1ae43638519023602fc0b18f41027e003c0ca8eb6801f12247d8803927aa1d243a591750e72111c00787cb0a6a054e2cd8fb2827f3ec40718e17277e371c7d6813f14b1047608e8865090e3d040718fb1034e3ecc29a93e4823b038c08e84bb1f623ebc0a98fb303523d9c2be8a7714b615942ac8a8114d23c0c6f7820482a721f4391860c823b4efc38487071c2e04748548f2c823b136c2e740e38006385c0b480e31ef2047475b8fb102ea05ec0ef8f2b090e106437581eb036e088473c851902a607920dbce1701c63de408e8eb702ea3ec40bd8f2b090e06dc416908883d7038c7bc811d1d6e05d47d8817b1e56219424341e592423cb208ec169023a3cac9df819589523ed208ec16905963a5208acd77008d038e08e80e31e5605e47d840e382d2038c75b800300920214229811502d2243c0f5936b02c505ce292890f017e491208ecfb102e63d02001c0f701fa3be475b811d10e2000c7db80fd1d6e06547d881cb8922123c7d58fb523ce3eb20cac74b0e7604740018fb701fa3adc07b8ef902063e94510819d05b20b747c683211f41047607e8eb702023de4071c17d1f61000e7d880031f56040c7d2830701fa3adc02e80f71df200cc04481011ef2038c24893d50e9204747d984d9039e1e4208ec0c9019603144b690a48007040c7d2830701fa3adc02e80f71df200cc04481011ef2038c70b87591f5a135c7d8848f27aa1d243a591510e6e1e4439d8fa9039e07240e58fb31ece3d04001819d1f19000e08e80fd0202031400181950bde079437583a7053a352a001c11d018a000c297854b0a8e11bc20e8d848007047407e8101019203143aa88db075a352c217823900051d6624c81031f4a0c1c07e8eb701ee3be4019808902023de47d8817d0eb2214c7a0877909a61e6e25d8fae8ef3072c07192808eb303f475b81011ef23ec40be81031f4a0c1c02e80f71df202240718fb30b5a13640e7882e868b17041a246bb87b60d9c35d470f85861aee33183bd1bfe1e0c354887f1afd1aae1718e130f591a8617590248d2738a4275892705d62632344c1c3057a3f1a2d7c7a70b5e068a1e1d0ff0f7646ac1b383d1068e0e9415e832b07863aec0cb81f312910f561ea83d68ce721dc0f982be8ce307b4492466b8cc60e9422d8247057a20547229059107d18ce2e08e450d5637fa30acbc90c270e94482845a8bff0f6c1eb45f186661a821dbc967076d130632d86bf0d6a1af436087051f9a2abc135938305d617fc2f8800709820bf415780ba8be31b0435a898d23ea0fb455891f2889f3d6c882437386e631b21ebc3d7024e43fc3dd87bd23561f8c454884687af02bc1e88d97038607cc1eb43738ce2113c659861306560dcc96682bd08b62ca41618d4c86e7184c1be844f19660f6c30a88470f061f443f185f11a7618cc59492ab066635141b98d4e8c6719ac3094615848e184c15e82db068e2ca2309c37d089e32cc1ed83fd18ee1f8c3de87d121fe211c09382bd048e0d1c9558e671a8917c62278cb310fe4fdc68883db21aa433c549457787b602bc2bb87e30f7a1f4487f8f8f117d15de97c923703e60cac4a483a5032e366228ec72316ed113e636844f0a3a196c4f18577073b118c319839c8aef113c28e865b28420bac72c928f0c2914766a2851d1a9a17042f88c1906d6508436c83e30e2a21dc41e8859254215dc695451d8a3a140469d444f889e18522f8c615103e2eb42f88725043635343098d871651184e63690ff2192184a2f8c5f10c2b147469d45f1824e4c94057844f8c2a2ca2138c271089d08d6926837127ae233411a924912d24c1437585f08c2b1854338d20b175918566a68c6d058634ac30987d50f061dc443f85011a9e508432685731b39184e1b382c324f20ef2301c6d70cc647322ffc5e90e061b22108c2111ea917d626f8dbe8bcf12249b245e3942a506450d45998cae228a249cb61173a0ccc552447189260abc15182a91f3e3ed4238902489273b342fb8ecb054a3ada1a6c03112ce4a9210bc34d042e03821c7c24728250a260f78918833f067c676920b0512482c5bc819f19da0fbc43087bd071e091c9028c3c871f482c5bc819f19da30f443d8f5c85af3d9487f419f987a067c532920b05ae2de20cfc19f24ee32020cfc4930b3233648678231240e21fc3c288770f7a178c5f2819f19c20e3c5bc913f1e862bd21c7c991071d178e2f190cf0461178e6f48b790b323364249819f19c2))) (q (ReplayFast.packedGroup 6 0x287204ec7050e120272050c2c30c6502761e5932f141627b450482c301370f6c319407387ee017e005839500fa282c36683ef10c2219c42f906b107a1db48318073142a38342e0805f142e19bc8c28de522c617ec89d868509aa10942b9910c80bf01f402f89ed07de21848358a0b001620f442f906300e6285470685c101b2286c00586e907de2184505883d10be418c0398299142901de2808a1280e701cc50b91df0cbe0172039c07d22c644ec2b98a1080bf0b641f7886b0f0a217c83186cd00fa282c445888914120f6c9e78039212e48dc6bf81cf0cea19dc9ee405d80722822027c58f192500fe1e880af0d120d1a01dc02f003a09e201cc3db20cd00d62e3866f05860dac2cb403387a21a62007d2d71ef5000e001800f013635949aa400380663de40078003006a061c41940359f5a3adc01f800f1e5600d401c809d1f5e3eb40718076807300cc7bc8fad0a5e3ec429981a71f65000e7d68f410d363eb404e8faf1e82000c3ba92a7212600e47da82ad1f1a00ec2bd8f668077018c04e8faf011e003c7958107084a0104395800f1e56010489a873b00663de407181ab025a3be412480a0800702747d78fad1e8210942678039001e3cac0838063011e038c0a781d9135e4e4c1ca8fb31ece3ea47da82ad1f1a010400184b3100e1cb411389e51f41000e001809310ae02744f28e2e80733d047d6809d1f5e003c79580e31d6e00d401d804f007214e2027ceb71f5a00fe2478fb080773d0434d8fac80731fdc3fd90a10ea60354984403381363ec401981cf01c616b401c820101ce00fa01cc78d0e76131400780391e5500ce0f9809d1f5e003c7958fb31f6200cc26784d31f5a3edc027803b1d6e00d49ea874922ea030c7d5849910a610ac7a0811d267100ee0f98fb3013a3ebc01984cf1f5a003c24f803b00ba152408a405d801e3cac0f980e31e82063c08380471b763be2027cfb1001e000c24481cb1d6e3ed4148833f0a9200740c7808480770394165403380763edc7d8803303963adc0878489009e3ea40e68fb303e602747d7808f001e000c0618fab0596063c0f6885309da3eb47d0830b00c6486c7da87b9055a0abc7c682ed1f4900ce01d8fb7009e3ea40e68fb11f6602747d7808f001e3cac00180331d6e00d407593d500ba1d2c3a7830b0e761cf4276807303d23be47b383e5027d00ce01d8fb7009e3ea4087805f00660c1407a8fa480bf3ecc0318fad00be3d042a4800f08e6127c08ace4b1081043e7d981f3001e039c0778ef91f4a024430781ed031e0452019c03b1f6e013c7d481cd013a3ebc04787910f1646e43f880e3105e00cc2d38fa521b612940878faa80e707340078f2b01c60bdc01981ff05b23e941fb90ae8077013c7d481cd1f623ecc0f9809d1f5e023c0078f2b01c6197c18980c31f56053477c803b01ce01cc02e8eb70596063c2398fad00c610947a289dd08e21e2c0198fa480bb01740a94073801e3cac0a68ef901ce030c7d5804f1f520c4c0e68fb11f6602747d7808f091201cc75b805d091e46e47d687eb10a63d02039c489029a3be40078f2b01ce030c7d5804f1f520c4c0e68fb303e602747d7808f00060134042818f08e63eb403192551f6a1cec156807305ed054e88b93d4829b030c09fc4c51f55043e04e8faf0842003c7958043088d013e027809b801e14b2027cfb3009e3adc7da81ef0006137c48c8fa1055a0abc7c68fa5013647b47db409b844e02747d7800f1e56191c2bf803e809f3ecc0f7800309be24647d08fb1013a3ebc047800f1e56038c075804f091e072c7d68fb726aa11cc186852f1b5e3d02027c0eb001e3cac01a8fb303de000c26f89191f423ec49ea874b0e76131477c809b0f620f640278fa481eb0abc7da40e590a6063a061c00f2375027600784bb0a5901ce7c682e11f4a3ed40078f2b0076038c1578eb701ca2122027c2ab1f6900e625a8ef8806703bc3d0400f813a3eac0198ef9036a3de40d78f670392003c2d380e3009e3adc01c80eb04021e3c8cf807309223ec2027c0331df206bc7b381bb009e003c0018fb10186127c04281851e82043c2d38e17097e131c7d790871f6615f429a84d10b29030e7d8809d1f5600cc77c81af1ece06ec027800f0006385c7d6848b097e13ec2638faf010a421c0c28fb30a9e14cc07a409d806600fe2628ef8806705347b381b1027e3de40618eb7007e3eac0078fb10066039470b84c3013a421c3ad8fb30e7a10020a6c13f1ef2030c75b803301ca003c2d380e310b62ec209fc0c31d6e00fc7d5800f03523d9c09f8f41090e14bc10a80e500ba169c07185b509763ecc7d88faf02a62a842be8fad05fe227426e820a827f038c0e885b51f663ec4a22877522b24d6c2be879a818700fc7d5813b059500fe007803f01ca039c75b8f7909f6062201fcfb1087e385c0618f41007e3adc0c28172807f00fc0718491027d030e0a6852f0a6e14d47d68fb309d200fc00785a701c602743ad873d27ea030c7bc414d807e36f400785a701c6428439e89af27ea3d9c0d48f78827f41f407287f4823b14bc29a847f09d23eca007c003001e3eb426e811d08a6167c28786291f69047631b85250a3212747da40bf99f2062c7d3400f8c6e3ec4071800f1ef204747d585250916107c28c856d017e3ecc277859d038e07bc0f481ed075e) (q (ReplayFast.packedGroup 6 0x23c447a922520ce43dc33c867b030e4be4971923683cf2d045cb41e58ff22e740dbcb61138a4b1c0c340e381c62e7c0d381e5173a01f45cc8661036e1a843218aa503ce37bc5b08eab030d079e5b88b97029e2dfa0f2c0e3211e2e7a0dbc0e3173e23dc0db81e50c3e2cea0f2c07d034e2e740718b9f036e38a4249874d16c106de0718b9f0c722e640d38b9d00fa198435041a7834e2e640718605173d069e0c3807d01c62e7c55290e1006a2cea071c1a717321b3c55281b7173a1bc4430883d01c5076e0d381d0836f1bb40d38b990d9e23dc3788861107a07640db8b9683b3194c1ce41a7a216069c5cb41d387c61c3a0e8cb9907de21844338741107a457c12381b7015e00546d28b9c836f061c55281f500f9069e1f78861107a069c552818707d22e740d6d21300f9069e1f78861107a41ac366818100f903a628c8b30808709442e083670586481475685df0f821eec021839b0ee246ac47682e30c96193c42380e90626134c0e991c6832b484c12893fa830f06540bc81a718ae062c0c38c5e834f05e40d38195177a482c5a781790da61bc443087bd0359069e1fa8c5e832b05e427e81838306317c914817883073174366818302f2243c6f8843f18ae375462d418387de217c8318c430306476462541838cc6316a0bcc16b221605ac62c819518ba18d40c18c5f02f21b3c37788610f7a4cc4123920b169e0e1c09389d2832b060c62f81790d9e1bbc433874127c2316a0c1c16b186a24fc31c8183289a1c1c30f8f39252231647708c42830705ac31c81792122069a0bcc17918be05ac0c18639211e06520c1c17918be441c0b5417982d630d42af844282d730d449f8c5702d6317c0c581b7147a05e42af813318860ddc9ec815926f6357414b8ac9271505e69058c57169e05ac62f81b7147a07440938179184a38dc37a8acd10c221ac83587851d0e091c0c141798426365c0bc41d183a230941f78e3710c22b3444a8f3a83a340fc71b86f5048e2b34435878502763a1a0dbd20b18ae05ac62f8c35169e15ac71b86f5159a219c3a081b718ba07368db81cb848e00520dbcc3518ae482c5a7816b18be15ac71b8acd06a6257437a886120d638dc566893f1e5240fc35781270bba4a1c21f81e700cd05e671b8acc82d7482c5a78c5702d605e462e81b7159a09447148c5920a60d8c96581c78dca09f20dbc65d036e091c0578e98836f2d3c62581831052418c62d86032302310a0c1ce0d18b505e662b90e1036d05ae8478c5724162d3c6128c3502d6438462e8c590cd2031c566865d0dca24fc0a78c430a321a5c6b283d10c6e148438087d9015e36140c1416ba11e071c51e81cd18ba31645de920b169e05ac371877f184a223c1f681791ffd071e0e381ca839b18fc0e54179897a10c443b81790c31072e848888f1709071e31c8c570c7e317462c92692831061e41b86430dfe061c5c241b78ff2062c62f41838e0237ac17d416b947a05ac0c141a7911e1f720cac3f5186a310c62c846b26ca404a0c1c59b0305061e38f888e8307310c5de814902d2060c384871f111e06160728f488307310c5de814902d21bec35c81831eee149a0b5ca3d177a310c0a48f6302d6060e7a7858f189505d61ed8cb882e731245238149178905b631d89e082a70a04681410f821e2b0a0a6c581150104fe32c911e82331604543409da416017a039c81f00bf01cc50d813f00be283c88186d7216601f202fc14d013a285c31680731436223402f82ef142a1c1c380816d130a099408c8d64813b02740398a1b029a17b40a9805f142a18e4747845082a71b540398a1b027e440c788413f829a02745068073143604fc50a86b1142e054c35c86e30a4a283c21f891482a70534039871d0d62367c5038a1714361dfc50583df1dc5053e3348e1924721a3a0a6ca1d00ba285409fc88d0df1027627d941d142501de30e92e480e70274312814f141a285403b8072813b287402e8a150a0211748c18a1707de217c831813f22061c4c03e40738912140450980732206053403e814f142a02744e3859b1d05053e31889e0829b2874231805d142901ce039920e827f01dc8e48a1480ef017409f407380e6283403b813f9e06287203bc56500ed01ce9398a1d00ba37c450a405fa83a284c2eb868d121e0c5c21f85e30c5a285a02ec6ed00be1bb40c5805d142e01f42e08073143630e41238ab880e701cc4f683c900fa197411740738dda0b64039405f80be287202ec07d143a04fc505866f00b904fe50e914310ce1d04430883d00fa1704367906f048e01cc337864b057a0cec8ea8a1a80e728744f68073141600241f7886120d620f403e85c11c1a091c06c8a1b157228240fa8a1680e701cc50e412da0663d6476a8f19205e05d481b411fa4162dea08ec66f00f9034e06880d30d15045656b83db15cd043e1848c1281eb18dc8a340eb8cc60d12073c9e505f103967bb9245023d038e03e92e1169d03569058b428167038c5d2807d0d9a02cc6ea843f235e243c6fb40b387de218441e906b0d9a01f40718ba5031638ec2e08181087e2aac5ab82c320c22ed476b867508421ba414a80d510be218436685a7121e02cc5c385130fd214fa071c3ef10ce1db4366807d01aa13ec8e48b79170e45548858baa81ab2e742c08b928187198c8f2409d813a19bc50b860507d2) (ReplayFast.packedGroup 6 0x64c27882af0b4907b638f86fb0d72149c34b90e5232e21740f682fe83cf125c90581e7061238a42c5871f0df61b2c35a85f300fa42cc5d543098e3e38a434b8305a4162e0a17fc21d0e3e16ea17bc559203503062ae80c120350bbe093871f0f11092631c8b3c8433482c059406b83fe1594124405da41609f2008c2ef00d613ec31b8223002215ac17b843f043250b402e8e3725810bde03582ef044613ec008937906a1004600885630461088e8d784c504450bbe03584fb052207fc2af81311a0e125c39082831912342491a8afc849346540ff406b80d6092492882ef0ac618dc2298d77043250b409380e315f6061c71b8367251a1284310886885df29ac36886f110c2114c6bb87bd0432049c02f826da1fe061a124c6ed0b0215942ad823124a209b2035c6ed00d6297409d852d05de159412442ef8d9a10fc6ea845d20750bb628c941485d348140c342e19576002456142dd9c1a01f214cc02b004a04ca10ac3651002431a0bfd397109a415a01ac03502fe061a076c6ed245203b201ac1b9006a20dc01a82150a0e291210ac1b9006a18ac52086690daa1c749d48a1f109500d6905805f148606e438e8215147e00d41288f270a02291210ac6370cb21174635852d207a1afc0dd8428806b06e428080351489081e706920b04a2017a0dcc207037228fa103c207148e290c03984fb030d081e10a8867053229140088a43040e28e43b680052216290214cca470a02061c0398a42842b0fbc52342078372472451f41b9a416291c02f8e3713e20fbc430883d20d61b340c08a42813b1b4c46840739b9e20f404e906b0d9a06046e7906b013a383412385c10bb210fc1f7885f00e61b344f8934f040e017a04ec09d1b9e01cc37681b9110e07644fe41b9a41606e42c08a79042a017a0dcd39f147d02761f788670e8220e404e920b07de217c02f8dcf20d61b3454685c10bb210fc9a78a44813b482c02f82c1042a2912039c5a705b201cc04e817f8b0228ea04ec7d10dda4f2456885810b6e480c44e8a270cde29fc53d81d90dd20a6453c40738dda162493289f91476027443088670fa21d049e48839144e219453f846314f24e5c039409d8d9a2b443774035806a197404e817f032b1a4c6c1417fa5620fb204ec501006a249c71f871d013a18b49b292b1143e00447fd88090cc61bca04ed38107f500d638e80350d2e27da01ac0110a02280c38e86b11b3e27fc4f7803510521eec842843f231214b201ac7611c31004653180350bae482c02f820b013a2924008863902fe067c30290e314c21adc337875d037105fe1b283df0cc61d34242838f219502760088ea9006b004401a809d1c5213ac4938a611e12067a04ec011013a1b548478a60813b292404e83db146d0276905805f03fe292404e819f0cc600d4735832b0cd50436331924106ca1b6443b87bd107a21648638649084e0434398409d813a091c524803503fe0044870835302fe288c32f83df0db2391415e8598813b292401a920b00be004404e819f21c205fc8888a22813b2924905805f03fe198c51b8e810dae4604118403583fe482c02f89f504a200d452492f7146d00d6905805f03fe00d40cf8195146d00d60088e2914c243845118035146d004604e82dd033e04dc53381ff07de17040c58c391c6e219c12389f507a2195c1a98011130619bc53042dd94ce0b069de83ee853b453419c429783f613e2051c3d1014509d69d8827485234ec437c428199e61b6a13ec0b31765012e025891a81e7122407942658e020ba2124c55b046108be38084c0841707fc102940f0416265437c4215a592470c7ae420b8416442c1f788670e82067c1c4868e84174384231420583fe278431a86390c46067c5f391bf17c107fe61b820b040a07fc63d83db042a338c36692c91ec21cfc12382bd06560b6c2cc8aee842b07fc63d82050a0208148708bdf042a334a0ffc205045e13ac11782050e46338c36686f1259207fc43082470fa2396c19d422f840a2bbc1178ce30bf21b3437892c910c2091c41e8ab919ba381c66f422f95de08bc5ef8cdf006a22ea117d0e1040b089c5ef820518f6332c124822f21ca338a124c2490b0a081463d819f1bde338c90e8dda8493081463d90bf07d508be366819f0de2217c8318231256a337a113c20518f60e5498a8ce30e3e089c2c28ccb156a163c669942f0461089e1028c7b24162dcc1e5822719a6086c61b83e3058204f2113c39524162dcc61b83e3027a21dc3de907b024e0e5498a8ce3040a31ec9058b7306ca49dc6b28a5f0cda08c210ad20b16e60d941ef8227046202f42c5866d028e08549b042279aca433c093846d14bd08560f98a5f0276063a105d20b16e508169058b73033e30dc1b383db07ae2bbc3878cde84031c749f641ff87a630b20f5cc0507be327a0e8c1e7173e06dc0f28b9d0e46038c5578b9715be07420f3c1b703ca2e7427580e283cb01f407181eb01c63f345cc81e5036e038c88a940d057a37445cf41e5836e038c0f28b9703ce2e7c7e69115139a2e620f3c0e303ce079659d81e516fe1b7c0c383e30715079659d890f030e10fc1f186d9166506de03e81e5173a038c0db8b991f9a07ae0758b9683cb07945cf81b71732038c9cf83e9172d07960db8605173106de07181b703ca2e7c1f7886b0f0a217c8318b6105b2))))) (q (q (q (ReplayFast.packedGroup 6 0x39a016c90f005a35940d481af219e00948f18865022e00cc2cf83d10a9e3abc32e90868067359401681a9035e433c01291e3012621941e8804b133e00cc131899a80970bac8f186450e32012c03a800b0a2d012e1e989e502920be41238ba3001619f2016c3531aca195c0d783d105fa04d402582f9005a00946d080550e361c041238da1028204d404980310286065c00582bd274e4d9c96b851f036a401202ad075089e001a016c72306aa00b2025d25905f900b668e8f56801f0fb4007402590ca056407d80e9015a01543758519004a012c079843712d610d4295851d0c8a00b2079c7011b0e4e7405d404b804a056407d80e900aa1bac28c80291c7a42744b5843b136500b607980fe8053012c05d402581f609a402a8029005a00940ad8d64805b00a41e885090cba01546a98a990d3e487c2dc8df2805303ec0ac851922d2079c0f78029005a02ec156829f130d07be35e86eb042a4ae46e183a903de02ea10ac0cd1bba02ea0f7c2ad0c2d079e23d847d02b2079c20a80ba83cf4ae40f387510a3203ec8b486eb0a4e096c49541e78a324f144b68319063e116a0acc05507a24dec6ae84e910ca4f6423d81590e060b3495c8751153207bc6b6896c82b34dec28c8609250903ee07d81590a32219432e890f03ce149a07dc8651aca197407d890f03cf0f441b780550dd614642a98e39085613a40d2815b059a4ae417a831f0ea207bc4b6415b975238f207dc3d106de0154375851902b6243c02b80fb017610bc7458030827337ac84d40e988aa412402a8519045e45fc71e85cd07a2196c135836f0a4204e2056c0c100aa1bac28c80ad02b21a5c25583b50e0208f46d640ad8a32243c37580ad089a02bc44d9243022d02b602a86eb121e10bc71e8d650a323fd41e88135018238fc34b820923f61c1c11c8deb047e0edc17a9045063205741f8405586ee0de407480ad0cba025c02a8031086626ca056c0ad0a32085430841b586e64b9c756811c81d303a41bb8379036a02447a941b5815a14640da93c51c8506d61bb837106f20f4428c88650cba03d49d88343243e4eb454c40e986ee0152056c37701d201561e885190cba02b49f58055068503a636083d101d2142207fc645095903a62dc870707a203a44b38a99081e4c6a074d2870e0e1b0407f840d06ee00a407487230dd60f4428c81b505f24cf406f8f2c81ff0ddc0148dad0e0e0f4410e9287036a03fc06d815d03c248c443983ae81ff088407f80cb03cd087636086eb0a32016a10ac3791e5e35bc88240fb808e03ec0424209a3f600c20f6cfe51ff60fe47be41e7a4620be20d0c091012a024c1dd89991169046e03a84130e0a39e427a803681c3082420b4049854601241538723053e03041e5821b04121104209831101c2024477b901d11ae23242b4888681c30c8c2794049854e1c8c14f80492682106c89684e115724bec87d4049809220ca026c52d009a0f32024c3cb054603845d1829f009202bc17e4049853e507c07082a324160a7c20d872504f601d41e9811b034200246f9829f03ce012421e823b11b24bba0f3c047202e4c320d0c27b0546482c070807507a6106c3928127018206840e881e71815068607082a3241601d41e981ed018206820f6c12704f6030436c821503da0e7c1b58b5883db16245ca411b824e030408d8ac3155a079e36c821482370304a0f80090e4a0b8458989fd154e08aca0040e180920a8c14f80f9031207b408d851b0412079c018828b09de03820f6d0eb0311079e75886670f3d07967e493450b75064e538913e82930bf454482f281831c7c37f863f2416064c38f86ff21ca030412481ed0326439406081e70e3e1a5c59b86ff0c86053c59a40c1906e064c38f869701822d2c0f681e707c63b8a060c1ed03ce064c38f86ff0df61ae40608639044e2d24a0b838c818307b40f381930182017c8e081e505fe1614517807c8183439438f8697032607b410e81490182125c0f240c182d2162c060421d83ce064c38f86971dc60f8c5a541eda41649dc10e819303ce0bbc714871f0d2e43945a1805f029207b423585610bce3d7c7bb8f36843b064c38f869724162e1a0c9c193061107b641b819e83271c7c37f863f03da08740f3871f0dfe38a434b86430c724a8c0ff8d0908d61dac54681931a6e204c6a341ed887e087417790e5058e26ec0f689b515810b1e1b281e70b7e10fc1779077070508760f382ef061210fc10e830b058e4212185c71f0dfe1a5c1858639092e3e9a185c30b03ce3b7c43b87bd05de1c7c37f86970c7243fc622430b83ce3b7c43c87a50f3a087433483090d1a1c7c37f86fb0d9638a434b86430c724a8c113860108d609ec2d986ad0a8a4aa480a88232021087641b8309087e079ca0c871f0d2e38a418492a3043a079c87282051d5228ac3c38bec843b1c7c37f821d055e1fca10ec71f0dfe190c18483130e3e087434686fb0d6a0c2c261840c86271c7c3f9430b8e3e1a5c87294411d69087638f869721ca0bfc10e876686131c7c6be41e78e3e1bec35c85250e3e1bfc31f81ed087e125c0f382ef0e3e1bfc37d86cb1c521a5c872863906120c2c6828d430b1642cc6a0430b8616420471d8b24861720c43c0914d04a2431c55e4309980a34cc58a836504a244ba0f6c71f0df61ad4205419383da1c7c37f8697043a) (ReplayFast.packedGroup 6 0x253203dc83d000202346e88d291736206203ac7d12416016e6d488f8809b013445b8933241602b2029c001011e023454883ee809b014c000804d0de21b440128958809b01d41be8917000202743e9804c80a721843e8920b009b23846c889328097022c04689511ae625d2000c00112a6012c00089792416242c02988d5011602346c8804d1d5a1f4409382470fc63a1a029c001009625e4045808f01120234905890b12a6364475687d5048e09441cd877113b633d44f58dcd1362279a000c04b00b601ec00080530116023c0448f0d1ed606cc0d790ed016d01ee00086e500a601ec0478089011a02c41e980d31e1a3f440d583111efe0ec41fc824105a23f9a069c08b011e3daa058c08b011e3dac047808d01623f647e840b1811e3ff2000c05300f6022c0478089011a0d041f680d3000222cc48983df1ee63f6c78b81b3138e25441998fef062a035a000c07b00a6034c1f683410116023c044808d1ae60f6c3c18f731fb63c5c43f81af03563ccc7c3800120621c5c72486cb2239000600089230b022472000c08b011a35cc3e9879907b61b641b580b1000216ac3f740d392be16044ad40b780f622dc49980ad91c2022c046804d1d5a094409382471cce258a029c053097e02da029c05300f602b416982d501be3d1a056c4bf1dd501ee04780ad011202bc47391211dd2034c791808d1dfe0f444d9931d1e2e00cc03d93550a763c72056c0af01c202b41e88089011a360404389c70c2902b60578eeb015a48fc22d40ad815e034c05640e183363d6c6ac805301a602bc04580891de23bcc3888eec81a702bc1e8907f03d2078c0e040b78112023477d40ad811202347828f010e223bf203dc95907b624da03ad20b11c101c63c186b280b71c7402d932f0043023c044808d004202bc6c080531b15016e0478089011a016c01091f92321016e025920b09f61c74044808d00b6238444088b11f82237c280890919ea1eb40de80750f32017c4748b672562237202dc05b1f82195402d808d00e222dc45988d30d76233a038cfc100e224cc03d877b10aa415c32a895080f702240468cf50a02254202dc71d037a016c03acd65121e06ec0d884bb11cd016e02d807b00e201d449b8561126901ee045808f117a22cc6c887d70eee1324461407580e21ac449a89370116022440c936508d63c7c0d98f7480e3022c044808d1b22013475687d5024e09441cd895700e233d431c896280e318fc31c89d680b702240468893110a22446c887d5073633d428088aa8097030402540539fba113a025c9e72416242c02589db1882210c3c18d9112a5012e9cf88d513ce012c044808d00a61ea4172805586561642029c04b0a0227ac047808d0ec61932025c04b018216044de404d9ac23642025c0c1139d011e02380091c6e207c0ed83ef10ce1d04430883d0b022d3403e8581107207d405983e9171d012641c807c808f011c71b920b24ba06da023d20b0d9a1bc442f90631c6e07442c08b4d007b4ffc2d49096803b1c8c0708216802f005c05d87230945005e00b864106b605a401e801d00ea011c8879336808f105419e801b009900760248017054e000c3208169008e0ab4060835b01f20634042801d1bce14043cb86951e1e3e748078fe900e2407a024c169002e190420a8048807b190420a803d0093037c06e84f2807b0ab432080471b4a0d6c19e801b05aa01ec20a82a70d2a00f41f38aea807b01d405b83ae802f0d6c00b816901fa00f427e929e807b005c0b48048802f005c220835b05760ae405d93b5051e0a4c845803d1ad6182c303804b00ea25fc0ef8e9b25a62eba025c3351b123a1201ecba308964fa200bc44106b600f415d823305720a34025801701a62f6c13c404b86b600f415c82330696014c1d483ab02d2012c05d82bb08821c8c01b805517b61a9c01d8ba3020217d449c855680ab00f4119834b0f99014e220835b22a601d40d0912d0d2225da025c233069611041ad87230a16012c8a981a102361a44896404b809608cc1a5844106b607840298d6b01a64502029c2b903c20a341a582bb0ca609e400b9140807b13f401e404b86b6356c03a912d09ee4bea01ec169007a03f46ee403d82d2011c220803d06b60fdc7f68f131fae20143da873b033a3e7a01ec311007900b613681d0801f0f440168191015a0f4443290cf005a1464029805500660094025800b25ae003c54a8a9708f228ca007c3ed25ae3ffc75f826702fa1064007404b8c6e00947488519009604d40738d8500b5039e0f8802d004a039c20c861081cf14642929083015a00b44ce88650aa902b61e8804b0066009428e800b07da4b5c34e9002812702bc3a240558312021407881c08097433c43280250a32382c35a9415094e001c887881d266e15441668857135100ce86780250a321b8c6b280c1282a00cc1f6933a8067243c8678d65004a14643719415085604d406083d1005a014c997871d275608246c28e8a805b433c01285190126478c6b28141026a06bc0d4802d0dc6243c2a9811708564cbc0188d850e0e04e2016cd65028604d40a08093219e21940128519005a1b9c31e80331cee02ec9dc837b046e016a019c3d1004a35940d781a9005a00cc00583ed00964b5c726404b812635940a081350c7a1b9c0a181af004a14649dc837b046e4f42019c0751746)) (q (ReplayFast.packedGroup 6 0x513459a400180020512025c70b0e06271c07440018cba047c0008ad918fe497c1b38c1e80031c0c074870b0002271c0cf40018cba056445c8af30b82198c0258ab306ca0002025c65d02b21c1c07493ed15e21b540ac865d15e6198c3858ac707b6012c9634159818e09441998c772331053633480c6800349041ef90cb029a21dc43f8255049a1ef43c293c30001053692092d51acd051632c81fe823f0304074c11f24160514074807d07de219c3a088390a02067a074c11f029a07fc1f788670e8205148db824701d2140400a819e81d3047c0a681ff0d9a38dc1f7886120d6217c5798e3b0b8210fc9a780e8829b047c0a2814d0bae0cc4105414d8a02067c0a4d20b058201f20a2c14502920e541054149828a07fc08f920b040a1b4c37888670e82118c0cf83310091051608f818b07de219c3a0920b028a067c0a480250022072c1bf414987de219c3a0804710722bca0a2c11f008e4f8c08f818b24160094008837f048e226209cd3cf03e60f6c5e0411f823e30fc1b38139028a320c0cf83db07ae2bdc3878cea828b0efc9058b7b187e086c392813919d605146c38af6828b0d9c0cf92790e1d04e666885012651046e0528f8882330744423818681a703bc069411198ce09445ac4043923e010c77a8f06821b359409840ff842202e45d0903881f70d942a640f985d20742014c0290c72341205cc0291a0a02e44d38144805300a41b983ef10c21ef49058b83017203ec1a980f9074903ee01483730bae343c07d8cfd09f60044a1f40fba4162e0c08b8c8b00520dcc8db82470172189c2d740298052100c05c402981f61b9408b85d70172269c91492b10b8a01fc38186c10e0a00a405d8e5722620d0a07dcbef022e322c9058b8301720f5462340b9860a03ec6828aff04a2045c64580ff01f63414086920b17062bfc12890e117de34342e08117191644fc3de87e30f76418c93585711c6216ac05c410d81f6341457f8373241638dc5c140fb81f62d545378aff0222482c0868b828223482c5c18117191614048708cfd02222fba08bc0c1060a0dcc07d8d0507de218408b8cfd272e48cc57f40fb86e6482c07d8b82822f0dcc08b8d0502322fbc1408305223623f208cc1171a0a0dcc07d881f1705045e1b983050b4e011c57f834f188e169c0238aff12ba4b2205cc9a100460f7c7188f9709b20ff407781cf060e02e2088c36502220e041c1913f048e049c7338d04822307ec3de87e31c61043608680c11915043607f824704a2507c68240ff9a1e0ccc63b8c4681f7269c1f788610f7a059407cc247240a311a079c1d11a7a2c6c355818681e31b1c1b1917281d32b1c9058c3f03fe38dc5a440e787c62d22000c0010219038600090b48173000405c40d780020e5a069c001229d02de0008728816300043b440ad800246e204ec0010e5d023e2e991d0811b1af421684e7000d01c6038884681172b749238b0681130944710913c810f2e4c5878e371a45016e89e8110809b00fc3e78e868087247c3a182df1f2900d636c894e804300840a68a8680430004010805b14ae2a54905805f115a0f1c5028043151e013401a404380b6295c01083cb0e4a10a435e8946806b482c02f805b14ae00841e38a05152a06641c38035058a1f043dd8367073646ac17187ff077900860dc920b00be0d9c02d8a570e4a010c1e49069010e049c54a8021151e091c4c540878372016c52b872500860f24905805f048e2a540108a8f070a1f043b290691ba5010e0108a8f152a091c905805f140a010c1c387c10eca081a021d20b004228145478a9500be22b40dc80010085013602180348043091c02680870f821eec1cd91ab03720084905805f06ce2a5402d8a57140a0b8c3ff930e810f091c905808700bd0136123920b00be3b7402d8a57009a0f2411782ce809b06e4502883f152a140454b92e10099021e902803480f715dc01a405b80b62a5c5408501023101d697b803480b72a54905805f00b601d4502819906661aac0dc407580b62a3c0758a9480b74e7c502868d152a2a048e48a750f561ebc3014053824e00fa026d10b06e5012e33992928043049c13a4001809600040108c41107e218c3ca86f51c7649c4008402180020084045808d0099012e000802101160234025804d87de21843e88d731299012e0008f1b00a6000401083f7009a0fbc43087d100950136000804d1032016c35486af0de221843e8942b0042023496c894080b7023c046864e809b023c04686508043000401086f10d9a0002010c04d004201d4430920b107a1f4402d8c41013901d6430807500f62544043827080f7482c43087d11b220004376827d0a0221843e88d911016074203ac7d100ea254428081870b0224ea03ad20b1b22022c8f788dc804301340108861000200243e8807512522504045808d078901d69cf8861107a023c046864d0002002443087bd0f260224046892d13aa233c905807d218e470c17340218002218441e80751882008471b822c8043013443087d100ea01ec430807520d6008441e8c410fa2027604e807c80430084043808b011e02247c988cd27ae09841238d8f0bb620642de80ad1ed606bc78640ad8dd24b4c21c803080f7175c0458089011a22cc6c888b11f2623349eb83591df606bc7b44075a416218403a807b00fa21843e8809d9b22) (q (ReplayFast.packedGroup 6 0x20c0248d230c723a3c024409da5620122041d0e1009303a404e8049008e14040414049810604dc04e811302160b0c07480491926482c7b08b8c8217020c49e81d91899027604e811b02164e7c626410b813a03a41f788610f7a020c085920b01d20fbc42f9063010601245af8501279e425c0db85ad27fd046e04e811301d20fbc430883d20d61b340c0409d9596012456e80e9279e0fbc4358785246e03bc460885f20c6425c0e780830d1a00e418381130cea0272089c125023603a4089822c824b020c4dc81d8823701249058c9707a231442bb807c821748144ef90fe8107020c9cf811b010603a41f78861107a41ac905807d021604945c6411b810603a41f78861107a41ac366811b1a5a0604691411b81d2020c1f788670e82046c0e68d2082370b0407440878fa21ef4029d20521fe091c0294083810e046c041813f161a03a41f7886120d62c2471d843f0b821ef442f91cb15961b349a8413f81d2012471b8c93246a3482041c259010e03a41f788610f7a046c9028c5123a603a41f788610f7a046c902837d010e2b2c19980828237021c074804924162d7c03e92351545042e16e8b8c810f021c9058b92810f03a41be808704b203a41f788610f7a481462940f187de21ac3c2885f20c621843e892571ec24f3c84b92370072075418680ef09b246f2041c04916be48146114049a41601240418b8d189a03c407483ef1eba4b244308127048e1f4401f40f18092020c58480492416020c5c68c4d06ce03a41e58d2107de218443387d10e824c3c41c83d322a6348a041c0e9001203c404187250b222cfc181408381d2011c0858b0707de219c3a0811b1e7a020c8678b0f000205442d8411b87de219c3a0920b13f2005c58788391619042e1a7810b12ba482c0a280e8821703a41f7886120d60f1c12392c91c1a3142078c0e924163824477893d008e4b2446282471c05016e1f788610fa23d741b69388809303c4074804907de21843de941f048e4b2402d893d04e2314a078c049241623bc0ec8b92809303a41f788670e82482ca0f824701e24b2402440f190723142022c6d907c604f402291ef0e2a220c1d040e9937e03c469880e903b23492074cc550216300408d8c9b01d22c441ea815881d303a462a411b98aa042c60083e306d603c469886550e4641cc69785c102362c449e487d32416464c5ca411b8e4619541e5870d015e36941aa91570c2611d41569342821703c4698865502160f2c391870d02362c44057835522ae30b208dc10b01e234c41e58d2f0e4619543868c5505863e8c5ca82351c55042e62a8c9b07b6042c58883d702b1042e0ac8c551936094497b8d2e81e3056c692845d02b634944df810b02b634942308d2f273e2c4432c868d137e17a42f282470236037c6278c5505860ab425b813f0796482c1678b9506ce074c41c8c01109a05bc12f87bd01e20dd4028413f98aa033406f8b110d1a326c51a836106660f6c7e5411b98aa04fc0ad8d25273e2c4469782c30cb217a498582470bca482c5ca81651d5a0f2c0cb811b0796056c692868d055a12dc167850e827f056c09f8d2482cb2e5464d833318ed056e0ad8c55162203a69058b9506ce03a20adc0eb1a5d05669058b94809b01341e140938a2210fc399402387be1eec3de90630fc6024c0114035828e00d20a2c3ef10c241ac16e411f85222fe2089cb0d1c6e3482074d25f1a5d03861488cf0814f160460140899a66011c58a406198e6198c638404b8cde4822000d20b01d2030400040458dae0f8c86240018096000463e806101d2011438e800101121ae436586e50a4e2f8409383df218e1eec3de90630fc61c5c049d35d07fd0226074905f008901860748001211e2dd2026c12700990116022804ba11e03a2022c00119aa00042c08ccc806b07cc0c74001806a0224025800101d2482c54f8b3521c2067c0ca84091dc500d6044803524162d2201ac29101d207fc3fc85bf07c61b540cf8669071a26ac150803510ee018413f94052832108c089804501c1022607487f90112024c1f183650daa17b40cf838d10ee21e483587bd0f3243fc1d08127014e03a44ab852d0c7210fc84281fe814f0e540748d65046203041f692af0b3640b2049c04b158e022408f819f0cd217b4000814501264e7c0ff409387a20d948299419048e10fc0538092828b0f4400080e90ba23f02044c089023e067a044c04b01d202245599411009602242868ac6811319a434685ed000202241e885d10e190226074871f0e124e7c0ff80eb18fe15dc61d404b828a02240cf804b01d2082ca12825106c60d9c0e38bb6828b482c044819f0cd2012c36a80e9166a2d2407390e516b5039e19990bc8113012c074920b21c22cd40448367176d022607490e124160b6414881ff08b22cd42df86d501120e02025c04b052207fc2df920b0daa03a408f819f0cd2492c4718b5b01ce2d246f78de513560dac01a823110ee094c12588590226145483580e12109047e3fc80e881131f043dd87350eca144442283388097482c14881ff0b7e022408e829103fe16fc044920b07be1b547cb8e6b164621dc16d87d126ea2d22000c65d028a07fc08f800124162d6c5a48a9f07b6012c0cf833307fa1f8c41e81ac828b1c2c07487031af2067c08f80010e0e482c5ad8b49153e01f4161833321b2) (ReplayFast.packedGroup 6 0xc627d84530a5a05b422991af0286219401880bf09fa166c09383e1005200fc0258f4e807f004401f404b804216040a9403f83163e9c0c586f508ae218442f87bd20c641ec8f4807c8063114c8d784fb10ca114c025803107de21843e887bd0066025c90581d1005a03e40c38127048e14ac943803f0d721b0c363903d015614a4146824505a6449406d8065077100c622991af2452114c432804b012e13ec01b80310c82166c67c9020806f482c01b859b19f23952018c4530a5a13ec914872710ca166c67c804b00a201d40558453012e04d40dd80311786171203ac04b245211dc94382eb284206ec4984051a74a012e91484fb009619648d2804b245200a4905865d09f61954381845310ca15042c08b1b03a227448d78251006e03cc1998ca480972194008901d0cba1c1c27d86550cb21c2c432862f00a201d404e8047014e35046a3804b1cdd029e02382eb07de217c8318011014e012c80f40a7822e022487c8d42813b0fbc42f90630106029c04e8116814f0fbc42f9063014e198473740a796062c642c5871281072c948df8b2a80eb014432a865d09f621943179229241619642298075010601f45928b1f21fa2b4a041c8650cb2197432a84fb07de217c83180830172027604490f9164d020e01991bf163101d61f7885f10c2011c4798075194e2d8c65485c7269e309a03ac04711e60fbc433874110be218403a808320ae350a041c5c7128a09f49a78c6480eb011c1f788670e8201ae82b8d4680a318bc27d865524522194028406580ca0f72005c2910015016e8b488268017002c03580750012000402d856b021a28ac0938e9e80b701d404e806b0106002486f886100b63984093802910be20346b287d10dda0f2c10d81bf032e47bc6228e630371016e0048abb0796086c607805b177d020e004808280d705a403a800907ee0f2c10990cf092e04ec03581bf1b4e00a47d3859b014e3d3c7c190f31cc20104083812f226a1e342c080b4814f0024053409d801248cc041c0750066300c1f78e9f10be049c8318d65030e3e9c09e40758012482c0008075174a020c061807c8107159424b81d080eb482c024c501006b0744019c5810053042c0248029006600d464c4033809200a4649803302263252019c04900660004014814f283249c4642404981820122019c0492452012403a8033009201d40608029179602f46498add270e3254905924b16bd01d60248901009220dc0418029190a32445e580751496241c61140758092190c1434029a41600a403a809c817b0fd4024409d85222e3203ad20b00e9024e0e083c105f101d6014804900ea423c5c74075805201d459c804921c22e4c771802907b62d32041d229009101d603a80350052482c5c98aa300fa2d3403dc36b03a501d601a802924162e4c075807c808b198c03e40358ff20122014c04900524fe40224029809200d401486d906ca011438e807b00ea024a03dc0490e36020c01a802907be0d940228e6d24d60e7c195824704a209ec58782b300f618b45854083809200a4022808327f21c7409d80931f764d82049d0cf0092423c1924083806a00a436c8365008a01d62df90cd012646ba014c04900ea43840248075245201240228075256200a400090cf1a36166c67b825d05ed00a60228075006a012495890cf235e0a1c2cd843f2452423c0009419009200a468b832505ed01d601a8045009201d43fc8bfe80eb012403a908f17f501d603a8bf700f6162c8678be880f749a41a44075809213943fc908f0b0a2ffc7b78bfa806b01148d7803508ba020a01ac045009200d438e81bc806b0f7c1b280450276433c03a8cf11f4e345405e803526c101d65aa804580f601d404e804503f6094491680e101ca314c02490e11775038603d817f013b01d4022809d06ca0f7c236866d01c10276073811e808b0114073811f008a01d4024836507be027438e80230b96431c070c1271aca038204ec2911a29011602280490e3a01ec128811b013a4384024860521c62fec35c85bf0a4e1494093843f249e0e1a04ec07b00921c7408d809d0d6203a208dc023227d03a603d8bff029a2fea022c07b04a2011468d85f106662fdc63b8182808b01ec03a825106fa01240c380f906ce1eec83187c7235643840228bf68107039c5fc407b8106003c03d40e586ca0f7c3df407b80f60fdc04183d123f60124076807b01d233bc04183d100ea0fdc5fb87df06ca38143e4879901ca1ef43f290c707fe049c0f9852d05961632074c07b07ee020c1e8807503f603a408d8be906ca0f7c23687bf024e091c05781dd0749046e0fd858b09f24d845dd40e980f60fdc04183d123f603b4024408b8ace0002041c07b07ee01244628b070116020c0a8936101da2ada041c07b07ee022c6b281271d662b2a03dc04900f603a4587808328522be2041c07b01062adc1ef836500921c742e5807481d301ec0418ab707be012477186b11615020e03d80e91616020c5878ee307b62b2a074c201009101ee04e80490e3a0fdc997828507da393203ac07b13f229f4074825100e903a61488a7880f70f4403d40e7809203a41d980e716120f442bb8c4c81d30124074829121c2348a074c10b01ce2c2468a8113001e347c8e08cf081cf03a408581131a3e1b5433480e71899044e84780488217278431c804881d3)))) (q (q (ReplayFast.packedGroup 6 0x7445c58f6102d5004e14883ef10c21f443de801924160024039801316c6014c570401380e6004c2c283ef10be418c84b40138522002401480130b0234d2009c291001200a402e801907de21843e8920b0026160401e93fd1a660d9c9c4857900f1004e009800f009e00a2009c0130051017600c829100120fbc435878510ce1d0443087d10f2600a4009800f00ce01dc035858127fa017464e89c11a6e2c4c33280c3049e4e2416182f1041a33d203bc0290026019c12390cf05220024018800b052a0064016845f07de21ac3c286290a0a021415a832b0b024ff491b8c9c8027004c148800900ed01ce148800927f901ae00c920b0079004e018800b00260a54000855f00720fbc42f806b0d8a14fc014406b85220024018800b052a00042af86d10a5e00e41f7885f101a00a47d385130a7a119430d401385220fbc42f906300320024009852f006200b4951800108d601ac000855f208101ae148852f00123e9a01cc03100161b2c37586e9002201ac01c8073052200c41f7885f20c60064004858521a2004c00583ef10be2034433876d000211ac6f6854304f6051c1d74039852200640048c890172341c337803880e701cc018800b0dd6004480d407380d600c400586eb0d6a1ae414889ad219a01fa035c50100d500e601c8c448027329c0098d3280d700c400586eb00221ba41488d70809f0a44004894a805b243c016803100520a44004801907de217c83188610fa201ac2c08179017a3272016d0f10a020a440188001001246bc098802d009e0a44004801915c2482c0398aa6809f46bc148803100020024098800b07de217c00c920b01062d8c0258c271c46049c2958029009e1ae436392b7194d020e1f7886b0f0a47ac1ed83ef10ce1d0491d82910012198c631407381062b3a016cb21052200b2035c29107de217c8318019241600245b18b811b662d42033c3ef10c21ef4905806680bb00641f788670e82002458f806b195100b600c920b001202cc6558f9118c9006600c80a7092e482c00480171e7a01ca00cc019014e02ac24b83ef10c220f405a8089052a000c01983ef10c21f443de83952416002407c80e3005a34dc5898d3501b20d9c0209389261e172402e4089801200cc69b8b131a6a4b8404440b587de219c3a0800918c620e463240a7892e0fbc43087bd2416507c1238067806603e200cc0ab07920d3c90583ef10c21f4400c844901ae091c033865d063a0c9c15e924d144a0f4c42380b50231019e00c844900ce00941a7920b00122e0405381d081af0064224806707de21843de8025069e482c00480f9016a48140538b80816b00640338025069e002462280a798560f4c4cb401980ce009490580090022029c123801912864b2447d4019804a482c7298018814f0f241a7920b0cce006438186b50d820bd42e2896880cf115413b865b04d6019c88a4073950601cc545408387de21843de885f20c61f4405f4069801232247c88c4480cf49348c3403f86ba000200ac3cf0d91002601f83ef10c21ef400a87d100a6002200ac03f07de219c3a08861001219741e880af002a4a1c034903d005610fc1a182471349005605783d120d619740938f3b048e0d0c017903d087e38ec00a40479b2e084c1e880af0386197403389712602200a00ac247074a0d4c00a8c6e807f0fbc430906b24160b74123883d00fa00242e081f91c7500f62c081b6801300f401f8009008e482c00b8f3d1401011e905826f001300f400483ef10c241ac7068247119a00fc00b8083008e3cf403989fa8107140401fc03f07de2184835885f0dda482c041827d0d9a029c2e08e3b087e4d3c56a40a7807e2cac041c03f05822b4c0a4803d00120fbc43087bd240a095401f90ff0fa241ac42f83950d9a029c06b80b50105035e1f78861107a198c94492a10ae600a205ac29500061b74634884700bb042406b403f87de21849cb803f00ba482c022405d87de21849cb8218807f0fbc43093970dda095c02e403da41600fc01e80b51c6e02cc19991d300f902f692b90970aea00a201fc03f07de218441e80b5007a482c05981ad168d00fe71b803d807a482c54e8ac507de21843de90ff024e02d442f8ae50052359401f80bd0b822b8a01ed20b016a0fbc42f9063007a2a6c05983db0d9a35fc03e40c3865e052a053c5c310424d4201ec0b507de217c83188670e8221843e887bd007a02fc0538ad4817f4f3c09c909703e61c2499140bd8da2294a01ec0b507de217c83180bd10ce1d0401e80a790722b4a01ec0b507de217c8318861017a1ef490586cd07b600f46bf81b7118e029c07c40bd963200f456a40b5816a140402340b58a02482c1f483ef10be418c05e8a9b016a2a7205ec5d7005216040c390fd011102d601e81a6815700c400540a7849a03c204ec3c70e021c0c1e580bb05522a6420d8413155226342708992812f469404b84971959025e04b83f718ce3a841b380a71a160e4c36b871710ee1f4404e92d8814f0fdc7508c6707ae3594093874705ad02763a38cad07b60f5c04bd20b174d01de2c08cfa80eb0e8c0004065983a0f8c63840059c762c8458e800515f9013e014804f00ed0146128829c809700fc64780290b021404643403f852232249058b5d007e2b6c1288c2106ce3894646403f852232240758c8c806300c487586b921b9) (q (ReplayFast.packedGroup 6 0x5ca1580050caa010c845862906b635ac005865f0cfe1a04019801d030e0f4c0504043815200cc02e401780a2010c00b805181660bac0618007006218dc1488483000a1914049904b01e6041ca0c809080873cf401040358722002a012c7730f85003e9058048800f003c00391c9006200d428c8025121e433c04b82ad0176016c37385010c89009686780350042010c012801700a2229c5c24051800e47249058035055a010c3148021002e00ec0028031004a229c1f68ebf00a610fc028808b1ffd014e49c8ff9021e3fea021d20b24e2001c8e48035048e359400285e110621e0409383870011001e9058035239200c40128519001e433c7fa805700a620b448780e9098a12ec165944100de3cb406f822900520b4c003840d0b02010c02e406f879600840e2881b1d09014e01290cf006a00c48e4800f0a323fd402b8005114e0fb47cd80d900a602d202bc0210d1a1954282808500ae3e6445383ed20063e6c75f86a30d2a01bc7f182b1200a18a418880c31f9e3704894881680af0d5c25786a300ae12e423a407d9c4a002a02bc0d9018a0f8c072405388f2002a028c1d100fa017201acd650a323fd431b8525004a1b8c86782ed21c600c48e480c1006a154440e881b019e036c06480dd001e25cc1b08085104a4ae402d828f0c5a0ad201ac63700a214647fa80250dc6433c17690e30062472427481a5006a18b437b8701001e25cc5d4805b051e486418d868680a3009437190cf05da00c438e90b709fe50ba01ac0cf0b4100968e4920b006a243c02880251c7e03049d58696804b00d401287010d2d00966b28035121e014428c802500ae04d406086eb00b648a422680f512ce0d34146815d02be20ec1f88319281501460738d9f26f63a3c24d8264806b359409386eb004a14640028135028202fc00585c100a600d4487922b087e113407a8967051a38ec4188781011a030c04d805102310236341832923ea3554271808c806b00146b281270016170401280bf219e008401a917100ba01649dd803880a7014c8b880988137002c008807500ee02ac08e809a817f00a46b2813501c2160405f40e18796243c915821b098a44140e04079805a0384905807907ae09f208dcea51e9a04347a54119a1fe00e208bd2ad0d4a143a08ac2111d7229ca04bd0ab00420b2c765901d0bfa05ec2da8f31204212ec0d49019005215f47b840098012025a000c4950001044e2338000822311a4000410f891a0002086c48f000101be03780008217124400041078916000207cc561000103ce235800081e31564000408d8d6a0232074c21b0245005e905801681cf37bc255404981ce012413e40e780164e7c0758004812f09f400580bd0d1e213441e8815244e001488580c2812702cc1758645208d01f60c9804480e7160402e40558cae0154034c06900d700cc0c34069815e003c1e885ff03a2020c1ed840709f24fdc19581f310ee1f440494055815200f6019807c801701540058073007a0f6c04b4055801601cc02a83db00790156034806b00aa002c3f3807280d300a42c0850100d1025e1eb822c800b001404b4037800a00da030c00500c10396002811081c700148fe4021800a0082070c00502e90366002810e81af00140b940d1800a0452062c0050809030e0028372817f001415b40bd800a4c0a05ac0051dcd02ce00294208157001476240a7800a468a04cc00512190256002897a812300146894089800a3122041c005171101fe0028c2e80fb00146524079800a32e203bc00516d501d60028b5880e7001465b406b800a3542034c0051a79019e0028bd680cb0014597405d800a2c6a02cc00515cd01560028b2c80a7001446b404f800a34fa022c005181500f60028c708073001456b402d800a31ca00fc005178900660028954802700145824011800a2ab2005c0050052002c91991b28017001400583d31abe0042005c0050016086c008400b800a0044002920b00fa2cb4005809704a231c490280550131002e0028c71241601f4009821b0016307403283cb057e21dc48890d68017001400985011aa2086c1e58c71241601f44f4801907a60afc43b8dd9001500666af8013800a00460198d3c8017227c1b94009808a09f2002c031000a003c1e8865d015e1044004845b05f60aa41558074801300141e880af007200b4226845f0062002c00c809512ce493498e83b0800b004c01c802d089a117c018800b009e259c111800505aa0c4416991250486036c06f842d077238f400f40058026140401e801305220fbc42f906310c21f443de8019241600240028011195602fc059400580a600f4016843f052200c400583ef10ce1db443087bd20d600049058009163e2a9c90290ff048e049c19b8d650009014e02787d88023013c01e829107de218441e8019241600240298b6319524b840088ca680a70fbc435878527dd013e01e8013005a117c148803107de21ac3c288610f7a00649058009004e025404880c501a2259447d88cb1602140402c8361010a43fc45289d902ee3a3201ec2910012250c1488009159e0a44004920b16a2318c0088c61231600a2008c031001600b422f844d12ce004c01c8019052a00a466780110a3238f4915889b0651004601c82910062002c1f7885f0032004429f8068802700cc018801905220024009920b193a) (ReplayFast.packedGroup 6 0x24941ef801a803b03c4079900e8037003c03c8fff1ef6084480085ad1a010066000803500f2482c03180410d7200645d58c1706ca149c01190e88033018c02086b9006a01ac9b280670002003c14880790a4a149c2dd84f1087e049c00c8c1101aa2fcc4da80f31582403c07c8a310ece131404082ad055e0bcc14481ec8033018c02086b90a4e049c035800100f2482c00c80f30baa2e1a00cc06300821ae4292803500d64d940078f7d201e00640b4817d05963b0a00cc06300821ae49058019219a017a00cc06300821ae429381270baa0006007803500f2482c0238045009a0064031806b00824d9402586b901e6403c07c804f0b7614942938767087e049c03690c7004a000200cc079006a011ca20803d000e00cc025892501e60b2200ac0390095003e00a800f00d201cc384806f003e006c8d7400f8032001c00a800f004200d4114801d010a005a00fc13b00dd007600780210312149c29686b900821c2400dc4c51f7d00660078021006a00cc00a80790c1a136c01490110ae6403200ac00f004201e4796806300821ae435a85250a4e130c4e4400f80f2019c007806f00623cb2007d2750085002e033807700fe00d407f943d0b02020a004c0fd0016001c08080c9001201dc75a4009801e002c066800701ee00bc01f807109020404064802b004e058425d8503000a0022005c00b003600bc013896700c20a3403883b08017140c0648101003e002c0038eb50056482c066802f001e120400a84bb0031005606480a5220a4df4265843f0192001c0b380cb00a6249401491050146007475c81150422017c00a804b238a27da00cc0c90196014c066802f001e120400c801d0051003e00380cd005e11fc007401d8b0201ea007c05d001e3fca00ac01d0029002600e8008810f007408b4085803a0892002c0ed0009020e00e81ea80ff3ce4002407d803a087a03dc01d111d01e63fc800480ef3a3c00240758b460012039d2b1000901c600e883a80df0074968406b9c7e0012034cd9f0009019e855800480cb1bfc00240638e3a0012030c6e500090176370800480b7007464f4059803a32ba025c01d0095015e00e83f080ab00741f64053803a0fca028c01d149d013e00e8a54809b00745b44049803a2942023c01d1961011600e8bd480871bf400240418df6001201ec01d194500ee2c48cfa8073007407881d1194632745e68c9f28361b6433483650b7e14c441a40379ede02e201ad08f000900ce0039364805b417c00240218c86001200fc6390009007606080048027163c009401980320074768810b20550076083810f1da500668148ecf021a409a00bcebf1ffe04340858ffb25463fe200ac27314562a3423c8a8a80271624535401183da041c96d400f8c5a0012005c63f000900260b88a1f025900161488009000a003a004c00b000a482c004400b80620014007920b0022005c0038077010601d40e880bd27ee162c078887710f21f443ce90a725b1001600b8013002a0df4002800b003201540758078803300140358029276e01ca009c01d0032005400383db003e004c36b800b0a020e2c032401f800a094401a401d803200e42808015000a00b403080c6803300c40088005000e197405782830822008400e808901f20064019401d802a00141b3804d048e01f200cce73053500560188011002e001c025807f003a006414180870042203c07c80148033007400b807f06ce001c02580310022001402c822304a200841c080f90f76203400ac96f005100460088015003219741be8069003b005c01e4019803200540088017000e00c404382830bfe1f24010809500964e6c0798067003a030a00cc01f0032001c04480c3006203ca00fc01700fe001c00a83d10022229c1f6801f006e04ec01d80e324d6091c023403b8506005201bc00701ae0612019c02d01d6002a00cc019002e01fc00a801106fa19740348283003b1f64374800700560ddc4c44015802211940028007003a00cc044803101e6030c00a86c3005200dc9cb8876802b00cc0088005003a09440038089006203cc061846506be005443c8029006f005c03f8007011209442c7882b24d6197c3ab801e802b001400e801104a20d7c43c80331fea00c40038089006e088c01085a701e6030c089801900c61af436286b70c7a00540058105087e177c8bd8369025602dc2c1882b0a02018201bc03300d500d697b800a80670074008800504a20d9c03e401d802e0044002800701a2016401c8013003a01741118021006200dc36b80630222044c01980350e2d00de2c980358b1e00a2019c87710fe1ef43e88785240a43fc42388bf25f20934020812906020724069401d80c613e420393f700e20a5c0fb80ef10ee1ef43e8920521fe22fc0208109006204bc088876f2871004600e920b0092004200ed20b05b20074004c5010011007603a801700ee0f6c0038083000a018c0e8858109f2101c903803101de07dc19688770222044c058883d013e12c401a4017892e01ac0038029014e005c00e8581008a04f443b87d1013a47bc9ba8197057a184422d840f265d007600b806b005200742c0804f008a017403d800a802f0074018921f002e0a543748007079600dc109813b02ae055488281be803b005c9058007015250ac018801d0dd218a455c82951bc200ec0478bb8803b))) (q (ReplayFast.packedGroup 4 0xd49b280010522482c0798669001e002c07e850f09c20054821400f80f2005c006c01100c6010436580030002003c01a800d21660162008c001001e3dbc006c5850025002e001804b0002003c14880351d6a3a14024805101e616fc334884f0d1d000e02a8007001a03f401a9365001e002c0f692db000201e400185850aaa00b435c85250a4e058c8da8537006d000e00680fd006a4d94007800b03da4b6c0088001052201e490580130a1e006400182a72565000e2709365000600a200cc53701e214cc07981d12886020c07d40038172000c2fb8e711c5a00ea00bd441024100360078079001a1d9c75a944100c6083a006c00b0002465c006401380c616ea006c00f25b600d49b281ed021a00441488e85001a14dc6d58ea2801b02e4a0c8a6c8017040c03c800d055e0a8c032806700ea1c1c86d8eaf09b6004c03c80670052510401a93650532059c005401385962f1a006c00f00f2003403394411d5e00a475a87551d0a004c810400d865601e41528019286e1334007807928823ad43aa8e85006a4d947538001002e046c001807d03ae003418780ad03fa068a00cc03526ca000400780630b7616143b381e51d0a005c08d800307323dbc516400180f20064a208087000200d400380330242006c60b8bf3003a302200dc0792882) (q (ReplayFast.packedGroup 1 0x1e490f8005288201840998009051a0ddc28783b101be015a000c007000600d403c804b001a5104492800100b603c4101400180f20034a2080030096) (ReplayFast.packedGroup 0 0xc4003800100e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38413 : (runProg 6 (evenMask 217) (s38413,get4 s38413 0) p38413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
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
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h78 h84 h92 h93 h102 h104 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s38413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3658,(R (R Z7738 u28 28) u92 92),(R u1 Z4 1)⟩,⟨(R Z780 u14 14),(R Z4780 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5486 u109 109),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2638 u52 52),Z6356,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u84 Z184 84),Z3895,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z938 u20 20),(R Z4881 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1814,Z5595,Z1814,Z1814⟩,⟨Z2858,Z6672,Z2858,Z2858⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4297 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u7 Z1132 7),(R Z5281 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5799,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u126 Z3195 126),Z6979,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4479,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5384,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6056,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3441,(R (R (R Z7449 u28 28) u92 92) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3754,(R (R (R Z7766 u28 28) u52 52) u92 92),(R u65 Z26 65)⟩,⟨Z809,Z4800,Z809,Z809⟩,⟨(R u1 Z1666 1),(R Z5512 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2695,(R Z6436 u108 108),Z2695,Z2695⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z4024,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u84 Z1000 84),Z5199,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1854,(R Z5634 u117 117),Z1854,Z1854⟩,⟨(R u104 Z2921 104),Z6745,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R u65 Z428 65),Z4342,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z5300,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2125 121),(R (R Z5824 u109 109) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3304 126),(R Z7020 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4601,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R Z1364 u28 28),Z5403,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6136,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3519,(R (R Z7568 u28 28) u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3806,(R Z7827 u108 108),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R Z4821 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1715,(R (R Z5551 u93 93) u109 109),Z1715,Z1715⟩,⟨(R u84 Z2711 84),Z6508,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4221 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1027,Z5219,Z1027,Z1027⟩,⟨(R u102 Z1957 102),Z5675,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2960 121),(R (R Z6840 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u106 (R u78 Z484 78) 106),(R Z4399 u93 93),(R u106 (R u78 Z484 78) 106),(R u106 (R u78 Z484 78) 106)⟩,⟨(R Z1207 u20 20),(R Z5323 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2213,(R Z5853 u117 117),Z2213,Z2213⟩,⟨Z3335,(R (R Z7217 u28 28) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4649,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5426 u93 93),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z6220 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,Z7617,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z4844,Z895,Z895⟩,⟨(R u102 Z1757 102),(R Z5572 u93 93),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2826,(R Z6588 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),Z4263,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1088,Z5241,Z1088,Z1088⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5695,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u121 Z3046 121),(R Z6867 u52 52),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z541,Z4446,Z541,Z541⟩,⟨Z1232,Z5345,Z1232,Z1232⟩,⟨Z2251,Z5984,Z2251,Z2251⟩,⟨Z3384,(R Z7276 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z739 71),Z4703,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1563 63),Z5449,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6288 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3614,Z7672,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3668,(R (R (R Z7744 u28 28) u92 92) u108 108),(R u1 Z10 1)⟩,⟨(R u78 Z787 78),(R Z4785 u93 93),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1640,Z5491,Z1640,Z1640⟩,⟨Z2655,Z6372,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3985,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,Z4889,Z943,Z943⟩,⟨Z1818,Z5619,Z1818,Z1818⟩,⟨(R Z2876 u127 127),Z6708,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4303,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1141 7),(R Z5286 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z2074 104),Z5804,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 Z3203 126),Z6985,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z583,Z4494,Z583,Z583⟩,⟨Z1331,Z5388,Z1331,Z1331⟩,⟨(R u63 Z2404 63),Z6076,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3447,(R Z7464 u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3775,(R Z7772 u108 108),(R u65 Z30 65)⟩,⟨(R u1 Z819 1),Z4806,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1678 1),(R Z5516 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u84 Z2699 84),Z6452,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u78 Z290 78),Z4038,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1008 84),(R Z5204 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1863 104),(R Z5639 u117 117),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z2939 57),Z6761,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z443,Z4347,Z443,Z443⟩,⟨Z1177,Z5305,Z1177,Z1177⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5829 u109 109),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3317,(R (R Z7072 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z679 78),Z4610,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1384,(R Z5408 u117 117),Z1384,Z1384⟩,⟨(R u46 Z2455 46),Z6168,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3527,(R (R Z7588 u28 28) u92 92),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R (R Z7849 u52 52) u108 108),(R u65 Z63 65)⟩,⟨Z869,Z4826,Z869,Z869⟩,⟨(R u106 Z1740 106),(R Z5557 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6528 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4228,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,(R Z5226 u93 93),Z1046,Z1046⟩,⟨(R u102 Z1969 102),(R Z5680 u109 109),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6845 u28 28) u92 92),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z503,(R Z4404 u93 93),Z503,Z503⟩,⟨(R u84 Z1213 84),(R Z5328 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2233,(R Z5858 u117 117),Z2233,Z2233⟩,⟨Z3351,(R (R Z7248 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z707 7),(R Z4658 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),Z5434,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2524 57),Z6236,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3574,(R (R Z7633 u28 28) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),(R Z4868 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1770,(R (R Z5577 u93 93) u117 117),Z1770,Z1770⟩,⟨(R u63 Z2830 63),Z6608,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4279,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5249,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z5702 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),Z6911,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z546,Z4451,Z546,Z546⟩,⟨(R u57 Z1244 57),Z5349,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2261,Z6004,Z2261,Z2261⟩,⟨Z3390,(R (R Z7333 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),(R Z4716 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1585,(R Z5473 u109 109),Z1585,Z1585⟩,⟨(R Z2611 u122 122),Z6304,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3619,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R (R Z7751 u28 28) u92 92),(R u1 Z17 1)⟩,⟨Z794,(R Z4791 u109 109),Z794,Z794⟩,⟨(R Z1653 u92 92),Z5496,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2660,Z6400,Z2660,Z2660⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3995 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),(R Z4894 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1833,(R Z5625 u109 109),Z1833,Z1833⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6720,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4314 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1148 7),(R Z5290 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨(R u63 Z3231 63),(R (R Z6998 u28 28) u92 92),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4504,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1339 u122 122),(R (R Z5393 u109 109) u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u63 Z2417 63),Z6100,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3472,(R (R Z7502 u28 28) u92 92),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3783,Z7784,(R u65 Z34 65)⟩,⟨(R u1 Z830 1),Z4810,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1695 65),(R Z5523 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2703,Z6468,Z2703,Z2703⟩⟩,⟨⟨(R u7 Z302 7),Z4191,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5209,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1893 u38 38),Z5644,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2947 57),Z6794,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4359,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨Z1196,(R Z5313 u93 93),Z1196,Z1196⟩,⟨Z2190,(R Z5835 u109 109),Z2190,Z2190⟩,⟨Z3321,(R (R (R Z7135 u28 28) u52 52) u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u78 Z684 78),(R Z4631 u109 109),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1389 u92 92),(R Z5413 u117 117),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6184,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3534,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z882,Z4833,Z882,Z882⟩,⟨(R u106 Z1746 106),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2745 u61 61),(R (R Z6548 u28 28) u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4240 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),(R Z5230 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),(R Z5685 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6849,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z518,(R Z4411 u93 93),Z518,Z518⟩,⟨(R u84 Z1220 84),(R Z5334 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2238 u108 108),(R Z5869 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,(R (R (R Z7255 u28 28) u52 52) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z716 7),Z4668,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5438,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2547 121),Z6252,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R (R Z7646 u28 28) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3875,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z906 84),(R Z4872 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,(R (R Z5582 u93 93) u117 117),Z1788,Z1788⟩,⟨Z2837,Z6632,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z361 71),Z4285,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1119,Z5253,Z1119,Z1119⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5790 u109 109),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6929,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z4456 u117 117),Z551,Z551⟩,⟨(R u121 Z1265 121),Z5356,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2296 46),(R Z6024 u52 52),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3417,(R (R (R Z7360 u28 28) u52 52) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z754,(R Z4770 u93 93),Z754,Z754⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5477 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2626,Z6320,Z2626,Z2626⟩,⟨Z3635,Z7705,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R (R (R Z7757 u28 28) u52 52) u92 92),(R u65 Z21 65)⟩,⟨(R u78 Z799 78),(R Z4795 u117 117),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1657 u92 92),Z5501,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2664,Z6416,Z2664,Z2664⟩⟩,⟨⟨Z247,Z4014,Z247,Z247⟩,⟨Z961,Z5193,Z961,Z961⟩,⟨(R u104 Z1845 104),(R Z5629 u109 109),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u104 Z2912 104),Z6733,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u65 Z421 65),Z4322,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5295,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5819 u109 109) u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7007 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z615,(R Z4592 u109 109),Z615,Z615⟩,⟨Z1358,Z5398,Z1358,Z1358⟩,⟨Z2434,Z6120,Z2434,Z2434⟩,⟨Z3501,(R Z7520 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3789,(R Z7796 u52 52),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z4817 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R Z5527 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2707 84),(R Z6488 u52 52),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u7 Z306 7),Z4205,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5215,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5650,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),Z6818,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4390 u93 93) u109 109),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1203 u20 20),(R Z5319 u109 109),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2204,Z5841,Z2204,Z2204⟩,⟨Z3326,Z7155,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4636 u109 109) u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1393,(R Z5422 u93 93),Z1393,Z1393⟩,⟨(R u104 Z2500 104),Z6200,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3550,(R Z7603 u52 52),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),Z4840,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1753 106),(R Z5567 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6568 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4253,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,Z5235,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5690,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6861 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z529,Z4435,Z529,Z529⟩,⟨(R u84 Z1225 84),(R Z5338 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2247,Z5968,Z2247,Z2247⟩,⟨Z3375,(R Z7263 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),Z4684,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1556,Z5445,Z1556,Z1556⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6268,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3596,Z7653,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3883,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z915,(R Z4877 u109 109),Z915,Z915⟩,⟨Z1799,Z5591,Z1799,Z1799⟩,⟨(R u63 Z2842 63),Z6652,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z365 71),Z4291,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1126,(R Z5277 u109 109),Z1126,Z1126⟩,⟨(R u104 Z2064 104),(R Z5794 u109 109),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z3119 u92 92) u122 122),(R (R Z6961 u28 28) u92 92),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨Z559,Z4463,Z559,Z559⟩,⟨(R u121 Z1277 121),Z5360,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2302 46),Z6040,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3427,(R (R Z7413 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z775,(R Z4776 u109 109),Z775,Z775⟩,⟨Z1614,(R Z5482 u109 109),Z1614,Z1614⟩,⟨Z2633,Z6340,Z2633,Z2633⟩,⟨Z3649,(R (R Z7733 u28 28) u92 92),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R (R (R Z7739 u28 28) u52 52) u92 92),(R u1 Z5 1)⟩,⟨(R Z781 u14 14),Z4781,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5488,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z6360,Z2645,Z2645⟩⟩,⟨⟨(R u84 Z187 84),Z3939,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z940 u20 20),Z4883,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1815,Z5596,Z1815,Z1815⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6692 u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4298 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u7 Z1135 7),Z5282,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5800,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u126 Z3197 126),(R Z6980 u52 52),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z573,Z4486,Z573,Z573⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5385,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),Z6060,(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,⟨Z3443,(R (R Z7450 u28 28) u92 92),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3756,(R (R Z7767 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z811,Z4801,Z811,Z811⟩,⟨(R u1 Z1668 1),(R (R Z5513 u93 93) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u84 Z2696 84),Z6440,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u78 Z287 78),Z4026,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1002 84),(R Z5200 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 Z1856 104),Z5635,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u104 Z2923 104),Z6749,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨(R u65 Z431 65),Z4343,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2171 106),(R Z5825 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u126 Z3305 126),Z7024,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z625,Z4602,Z625,Z625⟩,⟨(R Z1365 u28 28),(R Z5404 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2452 u127 127),Z6144,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3521,Z7571,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3809,(R Z7829 u108 108),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R (R Z4822 u93 93) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1728,(R Z5552 u93 93),Z1728,Z1728⟩,⟨(R u84 Z2712 84),Z6512,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4223 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1032,Z5220,Z1032,Z1032⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5676 u117 117),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u121 Z2961 121),(R (R Z6841 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4400 u93 93),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u84 Z1209 84),Z5324,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2214,Z5854,Z2214,Z2214⟩,⟨Z3337,Z7220,Z3337,Z3337⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4650,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5427 u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),Z6224,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3569,(R Z7627 u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,(R Z4845 u117 117),Z897,Z897⟩,⟨(R u106 Z1758 106),(R (R Z5573 u93 93) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2827 63),Z6592,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z334,Z4265,Z334,Z334⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5243 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2016 71),Z5696,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3047 121),(R Z6878 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z543,Z4447,Z543,Z543⟩,⟨Z1235,Z5346,Z1235,Z1235⟩,⟨Z2252,Z5988,Z2252,Z2252⟩,⟨Z3385,(R Z7287 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1566 63),(R Z5450 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2602,Z6292,Z2602,Z2602⟩,⟨Z3615,(R (R Z7688 u28 28) u92 92),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3670,(R (R (R Z7746 u28 28) u52 52) u92 92),(R u1 Z13 1)⟩,⟨(R u78 Z788 78),Z4786,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1641,Z5492,Z1641,Z1641⟩,⟨Z2657,Z6376,Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3987,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z944 84),(R Z4890 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1820,Z5620,Z1820,Z1820⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6712 u52 52),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z395 1),Z4307,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1143 7),(R Z5287 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2075 104),Z5805,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u126 Z3208 126),(R Z6990 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z593 u92 92),Z4495,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5390 u109 109),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u63 Z2407 63),Z6080,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3469,(R Z7483 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3776,(R Z7778 u108 108),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),Z4807,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R (R Z5517 u93 93) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2700,(R (R Z6456 u28 28) u92 92),Z2700,Z2700⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4039,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u84 Z1009 84),Z5205,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1871,Z5640,Z1871,Z1871⟩,⟨(R u57 Z2941 57),(R (R Z6769 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z454,Z4352,Z454,Z454⟩,⟨Z1182,(R Z5307 u117 117),Z1182,Z1182⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5830 u109 109),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3318,(R (R Z7097 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z680 78),Z4614,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1385,Z5409,Z1385,Z1385⟩,⟨(R u46 Z2458 46),Z6172,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3528,(R (R Z7589 u28 28) u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R (R Z7851 u52 52) u108 108),(R u65 Z64 65)⟩,⟨Z871,(R Z4830 u109 109),Z871,Z871⟩,⟨Z1741,(R (R Z5559 u93 93) u109 109),Z1741,Z1741⟩,⟨(R (R Z2741 u54 54) u61 61),Z6532,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4232,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1047,(R (R Z5227 u93 93) u109 109),Z1047,Z1047⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5681 u109 109),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3018,(R (R (R Z6846 u28 28) u52 52) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z514,(R (R Z4406 u93 93) u117 117),Z514,Z514⟩,⟨(R u84 Z1215 84),(R Z5331 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2234,(R Z5863 u117 117),Z2234,Z2234⟩,⟨Z3352,(R (R Z7250 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z710 7),Z4662,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5435 u109 109),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2535 121),Z6240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z7634,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z903 84),Z4869,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,(R Z5578 u93 93),Z1773,Z1773⟩,⟨(R u63 Z2833 63),(R Z6616 u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4282 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1103,(R Z5250 u109 109),Z1103,Z1103⟩,⟨(R u71 Z2022 71),(R Z5703 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),Z6920,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z547,(R Z4453 u117 117),Z547,Z547⟩,⟨(R u57 Z1248 57),Z5350,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2262,Z6008,Z2262,Z2262⟩,⟨Z3412,(R (R Z7356 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z748 71),Z4723,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1600 u93 93),Z5474,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2612 u122 122),Z6308,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3620,(R (R Z7694 u28 28) u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R (R (R Z7752 u28 28) u52 52) u92 92),(R u1 Z18 1)⟩,⟨(R u78 Z796 78),Z4792,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R Z1654 u92 92),Z5497,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2661,Z6404,Z2661,Z2661⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3999,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),Z4896,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5626 u109 109),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R Z6721 u28 28) u92 92),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4315 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1149 7),Z5292,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z5814,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z6999 u28 28) u52 52) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4506,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z5394 u109 109),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u63 Z2420 63),Z6104,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3489,(R Z7510 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R Z7785 u52 52),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),Z4811,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R (R Z5524 u93 93) u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2704,Z6472,Z2704,Z2704⟩⟩,⟨⟨(R u7 Z303 7),(R Z4199 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5210,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R Z1894 u38 38),Z5645,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6795,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4371 u93 93),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1197,Z5314,Z1197,Z1197⟩,⟨Z2194,Z5838,Z2194,Z2194⟩,⟨Z3322,Z7139,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z686 78),(R Z4632 u109 109),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1390 u92 92),Z5415,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u104 Z2488 104),Z6188,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3545,(R (R Z7594 u28 28) u92 92),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z883,(R Z4834 u117 117),Z883,Z883⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5563 u93 93) u109 109),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u126 Z2809 126),(R (R (R Z6556 u28 28) u92 92) u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4243,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5231 u93 93) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),Z5687,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R Z6852 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,(R Z4415 u93 93),Z519,Z519⟩,⟨(R u84 Z1221 84),(R Z5335 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2239 u108 108),Z5956,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3359,Z7258,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z719 7),Z4675,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,(R Z5439 u117 117),Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R (R Z6256 u28 28) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z163,Z3880,Z163,Z163⟩,⟨Z907,Z4873,Z907,Z907⟩,⟨Z1790,(R Z5584 u93 93),Z1790,Z1790⟩,⟨Z2838,(R Z6640 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z362 71),Z4286,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1123,(R Z5254 u117 117),Z1123,Z1123⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z5791 u109 109),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6931,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z553,Z4458,Z553,Z553⟩,⟨(R u121 Z1270 121),Z5357,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2297 46),Z6028,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3422,Z7364,Z3422,Z3422⟩⟩,⟨⟨Z758,Z4771,Z758,Z758⟩,⟨(R Z1604 u127 127),Z5478,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2629,Z6324,Z2629,Z2629⟩,⟨Z3642,(R Z7708 u108 108),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3739,(R (R (R Z7763 u28 28) u92 92) u108 108),(R u65 Z22 65)⟩,⟨(R u78 Z800 78),Z4796,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1658 u92 92),(R Z5503 u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2665,Z6420,Z2665,Z2665⟩⟩,⟨⟨(R Z268 u14 14),(R Z4018 u109 109),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z969,(R Z5194 u93 93),Z969,Z969⟩,⟨Z1847,(R Z5630 u109 109),Z1847,Z1847⟩,⟨(R u104 Z2914 104),(R (R Z6738 u28 28) u92 92),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z422 65),Z4334,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5296,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5820 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3301 126),(R Z7012 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z618,Z4594,Z618,Z618⟩,⟨Z1361,(R Z5399 u117 117),Z1361,Z1361⟩,⟨(R (R Z2448 u109 109) u127 127),Z6124,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3503,(R (R Z7522 u28 28) u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3801,(R Z7804 u108 108),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R (R Z4818 u93 93) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R (R Z5528 u93 93) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2708 84),Z6492,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u7 Z309 7),Z4206,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5216,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5672 u109 109),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2957 121),(R (R Z6819 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R (R Z4391 u93 93) u109 109),(R u106 (R u78 Z479 78) 106),(R u106 (R u78 Z479 78) 106)⟩,⟨(R Z1204 u20 20),Z5320,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2207,Z5845,Z2207,Z2207⟩,⟨Z3328,(R Z7156 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z695 78),(R Z4642 u109 109),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1461,(R (R Z5423 u93 93) u109 109),Z1461,Z1461⟩,⟨(R (R Z2503 u108 108) u110 110),Z6204,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3563,(R Z7608 u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3841,Z88,Z88⟩,⟨(R u84 Z891 84),(R Z4841 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,(R (R Z5568 u93 93) u117 117),Z1754,Z1754⟩,⟨(R u126 Z2816 126),Z6572,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4254,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,Z5238,Z1077,Z1077⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5691,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3032 57),Z6863,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,(R Z4439 u109 109),Z535,Z535⟩,⟨(R u84 Z1226 84),Z5340,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2248,Z5972,Z2248,Z2248⟩,⟨Z3376,Z7265,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z725 7),Z4687,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1557 63),(R Z5446 u109 109),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6272,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3610,Z7654,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3884,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z917,(R Z4878 u109 109),Z917,Z917⟩,⟨Z1805,Z5592,Z1805,Z1805⟩,⟨(R u63 Z2843 63),(R Z6660 u108 108),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u71 Z366 71),Z4292,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1127,Z5278,Z1127,Z1127⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5796,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R Z6972 u28 28) u92 92),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z561,Z4464,Z561,Z561⟩,⟨(R Z1282 u93 93),Z5361,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u46 Z2304 46),Z6044,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3428,(R (R Z7444 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z777,Z4777,Z777,Z777⟩,⟨(R (R Z1627 u28 28) u30 30),(R Z5483 u109 109),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R Z2634 u52 52),(R Z6344 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3651,(R (R Z7734 u28 28) u92 92),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R (R Z7740 u28 28) u92 92),(R u1 Z6 1)⟩,⟨Z783,Z4782,Z783,Z783⟩,⟨Z1634,Z5489,Z1634,Z1634⟩,⟨Z2646,(R (R Z6364 u28 28) u92 92),Z2646,Z2646⟩⟩,⟨⟨Z189,Z3983,Z189,Z189⟩,⟨(R Z941 u20 20),Z4886,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1816,(R Z5617 u109 109),Z1816,Z1816⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6700 u108 108),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z387,(R Z4299 u117 117),Z387,Z387⟩,⟨(R u7 Z1137 7),Z5283,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z5802,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u126 Z3199 126),Z6981,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z574,Z4488,Z574,Z574⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5386 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,(R (R Z6064 u28 28) u92 92),Z2401,Z2401⟩,⟨Z3445,(R (R (R Z7451 u28 28) u52 52) u92 92),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3762,(R (R (R Z7768 u28 28) u52 52) u92 92),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),Z4804,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z5514 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2697,(R Z6444 u52 52),Z2697,Z2697⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4028,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u84 Z1003 84),Z5201,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u104 Z1857 104),Z5636,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u104 Z2924 104),(R (R Z6754 u28 28) u92 92),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z436,Z4344,Z436,Z436⟩,⟨(R u71 Z1174 71),(R Z5303 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5826 u109 109),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3306 126),(R (R Z7043 u28 28) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4603,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1366 u28 28),Z5405,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6148,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3522,(R (R Z7578 u28 28) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,Z7831,(R u1 Z45 1)⟩,⟨Z859,(R Z4823 u93 93),Z859,Z859⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5553 u93 93),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2713,(R Z6520 u108 108),Z2713,Z2713⟩⟩,⟨⟨(R u71 Z318 71),(R Z4224 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1038,(R Z5222 u93 93),Z1038,Z1038⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5677,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z2962 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4402 u93 93),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1210,Z5325,Z1210,Z1210⟩,⟨Z2215,Z5855,Z2215,Z2215⟩,⟨Z3339,(R (R Z7238 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4654,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1473 u61 61),(R Z5429 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u57 Z2516 57),(R Z6228 u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3570,(R (R Z7628 u52 52) u108 108),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z899,Z4846,Z899,Z899⟩,⟨Z1765,(R Z5574 u93 93),Z1765,Z1765⟩,⟨Z2828,(R Z6596 u52 52),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z335 7),Z4266,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5244,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z5698 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R (R Z6879 u52 52) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z544,Z4448,Z544,Z544⟩,⟨(R u57 Z1239 57),Z5347,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,(R (R Z5992 u28 28) u92 92),Z2259,Z2259⟩,⟨Z3386,Z7313,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R Z4709 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1574,Z5451,Z1574,Z1574⟩,⟨(R Z2607 u122 122),Z6296,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3616,(R (R Z7690 u28 28) u92 92),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R (R Z7748 u28 28) u92 92),(R u1 Z15 1)⟩,⟨Z790,Z4787,Z790,Z790⟩,⟨Z1646,Z5494,Z1646,Z1646⟩,⟨Z2658,Z6380,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3988,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),Z4891,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1822,(R Z5621 u117 117),Z1822,Z1822⟩,⟨Z2878,Z6717,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z396 1),Z4308,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1145 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2076 104),(R Z5807 u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6995 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4498 u117 117),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1337 u92 92) u122 122),(R Z5391 u109 109),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u63 Z2411 63),Z6092,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3470,(R (R Z7491 u28 28) u92 92),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,Z7779,(R u65 Z32 65)⟩,⟨(R u1 Z825 1),Z4808,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R Z5518 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2701 84),Z6460,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u102 Z292 102),Z4041,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u84 Z1012 84),Z5206,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1885,Z5641,Z1885,Z1885⟩,⟨(R u57 Z2945 57),Z6772,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4355 u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1184,(R Z5308 u117 117),Z1184,Z1184⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R Z5832 u109 109) u117 117),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3319,(R (R Z7130 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z681 78),(R Z4624 u109 109),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1386,Z5410,Z1386,Z1386⟩,⟨Z2461,Z6176,Z2461,Z2461⟩,⟨Z3530,(R (R Z7590 u28 28) u92 92),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z873,Z4831,Z873,Z873⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5560 u93 93) u109 109),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6536 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4236,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1049,(R Z5228 u93 93),Z1049,Z1049⟩,⟨Z1977,(R Z5682 u109 109),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6847 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z515,(R (R Z4407 u93 93) u117 117),Z515,Z515⟩,⟨Z1217,(R (R Z5332 u93 93) u109 109),Z1217,Z1217⟩,⟨(R Z2236 u108 108),(R Z5864 u117 117),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3353,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z713 7),Z4666,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),Z5436,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2541 121),Z6244,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7641 u52 52),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨(R u84 Z904 84),Z4870,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1782,(R Z5579 u93 93),Z1782,Z1782⟩,⟨(R u63 Z2834 63),Z6620,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4283 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1105,Z5251,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z5705,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z6923,Z3071,Z3071⟩⟩,⟨⟨Z548,(R Z4454 u117 117),Z548,Z548⟩,⟨(R u57 Z1250 57),Z5354,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2264 u42 42),(R Z6016 u108 108),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3413,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z749 71),Z4768,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5475,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2613,(R (R Z6312 u28 28) u92 92),Z2613,Z2613⟩,⟨Z3632,(R (R (R Z7695 u28 28) u52 52) u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R (R Z7753 u28 28) u92 92),(R u65 Z19 65)⟩,⟨(R u78 Z797 78),Z4793,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1655 u92 92),(R Z5499 u117 117),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2662,Z6408,Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4002,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),(R Z4899 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z5627 u109 109),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R u104 Z2910 104),Z6724,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨(R u65 Z415 65),Z4318,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),Z5293,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),(R Z5817 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7002,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4508,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1341,(R Z5395 u109 109),Z1341,Z1341⟩,⟨Z2423,Z6112,Z2423,Z2423⟩,⟨Z3498,(R (R Z7512 u28 28) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3786,(R Z7791 u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z4813 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5525 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u84 Z2705 84),(R Z6480 u108 108),(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4200 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1019 84),Z5213,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1895 u38 38),(R Z5647 u117 117),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2954 121),(R (R Z6796 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4375 u93 93),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1198,Z5315,Z1198,Z1198⟩,⟨Z2196,(R Z5839 u117 117),Z2196,Z2196⟩,⟨Z3323,Z7145,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4633 u109 109) u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1391 u92 92),(R Z5418 u93 93),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u104 Z2489 104),Z6192,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3546,(R (R (R Z7595 u28 28) u52 52) u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z884,Z4835,Z884,Z884⟩,⟨(R u102 Z1750 102),(R (R Z5564 u93 93) u109 109),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z6560 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4247,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5232 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),Z5688,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6854 u52 52),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z522,(R Z4416 u93 93),Z522,Z522⟩,⟨Z1223,(R (R Z5336 u93 93) u117 117),Z1223,Z1223⟩,⟨(R Z2240 u108 108),Z5960,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3372,(R Z7261 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z720 7),(R Z4679 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1554,Z5440,Z1554,Z1554⟩,⟨(R Z2556 u117 117),Z6260,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3594,(R (R Z7649 u28 28) u92 92),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3881,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z909,Z4874,Z909,Z909⟩,⟨Z1791,Z5589,Z1791,Z1791⟩,⟨(R u63 Z2839 63),Z6644,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z363 71),Z4287,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1124,Z5255,Z1124,Z1124⟩,⟨(R u104 Z2061 104),(R (R Z5792 u109 109) u117 117),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6949 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z555,Z4459,Z555,Z555⟩,⟨(R u121 Z1271 121),Z5358,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2299 46),Z6032,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3424,(R Z7379 u108 108),Z3424,Z3424⟩⟩,⟨⟨Z764,Z4772,Z764,Z764⟩,⟨(R (R Z1605 u93 93) u127 127),Z5479,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2631,Z6328,Z2631,Z2631⟩,⟨Z3645,Z7712,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3742,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),(R u65 Z23 65)⟩,⟨Z803,Z4797,Z803,Z803⟩,⟨Z1659,(R Z5504 u117 117),Z1659,Z1659⟩,⟨Z2693,Z6424,Z2693,Z2693⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4020 u109 109),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z997 84),Z5195,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1850 104),Z5632,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u104 Z2916 104),Z6741,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4339 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5298,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5821 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3302 126),Z7016,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4596,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1362 u28 28),Z5400,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2449 u109 109),Z6128,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3505,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3803,(R Z7812 u108 108),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R Z4819 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R Z5529 u93 93),Z1706,Z1706⟩,⟨Z2709,(R (R Z6496 u28 28) u92 92),Z2709,Z2709⟩⟩,⟨⟨(R u7 Z314 7),Z4219,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,Z5217,Z1023,Z1023⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5673,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u121 Z2958 121),(R (R Z6829 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u106 Z481 106),(R (R Z4392 u93 93) u109 109),(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R Z1205 u20 20),Z5321,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2210,(R Z5848 u117 117),Z2210,Z2210⟩,⟨Z3331,(R Z7167 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4643 u109 109),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5424 u93 93),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2507,Z6208,Z2507,Z2507⟩,⟨Z3564,Z7612,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z892 84),Z4842,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5569 u93 93),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6576,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4255,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1079,(R Z5239 u109 109),Z1079,Z1079⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5693,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3033 57),(R Z6865 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z538,Z4442,Z538,Z538⟩,⟨(R u84 Z1227 84),Z5343,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2249,Z5976,Z2249,Z2249⟩,⟨Z3378,(R Z7268 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z733 71),(R Z4693 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1558,Z5447,Z1558,Z1558⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6280 u108 108),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3611,(R Z7663 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3885,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z928,(R (R Z4879 u109 109) u117 117),Z928,Z928⟩,⟨Z1808,Z5593,Z1808,Z1808⟩,⟨Z2848,Z6664,Z2848,Z2848⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4293,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1128,Z5279,Z1128,Z1128⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5797,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),Z6973,(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨Z564,Z4477,Z564,Z564⟩,⟨Z1288,(R Z5382 u109 109),Z1288,Z1288⟩,⟨Z2310,Z6048,Z2310,Z2310⟩,⟨Z3430,(R (R Z7446 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z778,Z4778,Z778,Z778⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5484 u109 109) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),Z6348,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3653,(R (R Z7735 u28 28) u92 92),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R (R Z7741 u28 28) u92 92),(R u1 Z7 1)⟩,⟨(R Z784 u14 14),Z4784,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1635,(R Z5490 u117 117),Z1635,Z1635⟩,⟨Z2652,Z6368,Z2652,Z2652⟩⟩,⟨⟨Z194,Z3984,Z194,Z194⟩,⟨(R Z942 u20 20),Z4887,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1817,Z5618,Z1817,Z1817⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6704 u52 52),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4300 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1139 7),(R Z5285 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2073 104),(R Z5803 u117 117),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u126 Z3201 126),(R (R Z6982 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z577,Z4490,Z577,Z577⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5387,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2402,Z6068,Z2402,Z2402⟩,⟨Z3446,Z7455,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,Z7769,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R Z4805 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1677 1),(R Z5515 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2698,Z6448,Z2698,Z2698⟩⟩,⟨⟨(R u102 Z289 102),Z4030,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1006 84),Z5202,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1860,Z5638,Z1860,Z1860⟩,⟨Z2926,Z6757,Z2926,Z2926⟩⟩,⟨⟨Z440,Z4345,Z440,Z440⟩,⟨(R u71 Z1175 71),Z5304,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z5828 u109 109) u117 117),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R Z3315 u127 127),Z7050,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4604,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1379,Z5406,Z1379,Z1379⟩,⟨Z2454,Z6160,Z2454,Z2454⟩,⟨Z3524,Z7581,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R Z7832 u52 52),(R u65 Z62 65)⟩,⟨Z864,(R Z4824 u93 93),Z864,Z864⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5554 u93 93),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2735,Z6524,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z319 71),Z4225,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,(R Z5223 u93 93),Z1044,Z1044⟩,⟨(R u104 (R u102 Z1966 102) 104),Z5678,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u121 Z2963 121),(R (R (R Z6844 u28 28) u92 92) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,(R Z4403 u93 93),Z493,Z493⟩,⟨Z1212,(R Z5327 u93 93),Z1212,Z1212⟩,⟨Z2228,(R Z5857 u117 117),Z2228,Z2228⟩,⟨Z3341,Z7241,Z3341,Z3341⟩⟩,⟨⟨Z705,Z4655,Z705,Z705⟩,⟨(R u126 Z1539 126),Z5431,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2518 57),Z6232,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3572,(R Z7629 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z901 84),Z4847,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1767,(R Z5575 u93 93),Z1767,Z1767⟩,⟨Z2829,Z6600,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z336 7),Z4277,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5245,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5699,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),Z6910,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z545,Z4450,Z545,Z545⟩,⟨(R u57 Z1242 57),(R Z5348 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2260,Z5996,Z2260,Z2260⟩,⟨Z3388,(R (R Z7322 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R Z4715 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1584,Z5452,Z1584,Z1584⟩,⟨(R Z2608 u122 122),Z6300,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3617,(R (R Z7691 u28 28) u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R (R (R Z7750 u28 28) u92 92) u108 108),(R u1 Z16 1)⟩,⟨Z791,Z4790,Z791,Z791⟩,⟨Z1652,(R Z5495 u117 117),Z1652,Z1652⟩,⟨Z2659,Z6392,Z2659,Z2659⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3990,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),Z4892,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1827,Z5622,Z1827,Z1827⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6719,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4313 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1146 7),(R Z5289 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2081 104),Z5808,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u63 Z3229 63),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4502,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5392 u109 109),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u63 Z2413 63),(R Z6096 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3471,Z7494,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R Z7780 u52 52),(R u65 Z33 65)⟩,⟨(R u1 Z827 1),(R Z4809 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5519 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2702 84),Z6464,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4042,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u84 Z1015 84),(R Z5208 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1888,(R Z5643 u117 117),Z1888,Z1888⟩,⟨(R u57 Z2946 57),(R (R Z6783 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4356 u117 117),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1191,Z5310,Z1191,Z1191⟩,⟨Z2189,(R (R Z5833 u109 109) u117 117),Z2189,Z2189⟩,⟨Z3320,(R (R (R Z7133 u28 28) u92 92) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z683 78),(R Z4630 u109 109),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1388 u92 92),(R Z5412 u117 117),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u46 Z2467 46),Z6180,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3531,(R (R Z7591 u28 28) u92 92),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3828,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z881,Z4832,Z881,Z881⟩,⟨(R u102 Z1744 102),(R (R Z5561 u93 93) u109 109),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6544 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4239 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1070 u93 93),(R Z5229 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),(R (R Z5683 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z6848,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z517,(R (R Z4408 u93 93) u117 117),Z517,Z517⟩,⟨(R u84 Z1219 84),(R Z5333 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2237 u108 108),Z5866,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3355,(R (R Z7254 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z714 7),Z4667,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5437,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R u121 Z2542 121),Z6248,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,(R (R Z7643 u28 28) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z159,Z3868,Z159,Z159⟩,⟨(R u84 Z905 84),Z4871,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1787,(R (R Z5581 u93 93) u117 117),Z1787,Z1787⟩,⟨(R u63 Z2836 63),Z6628,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4284 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1108,Z5252,Z1108,Z1108⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z5789 u109 109),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6926,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z550,(R Z4455 u117 117),Z550,Z550⟩,⟨(R u57 Z1254 57),(R Z5355 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2266 u42 42),Z6020,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3415,(R (R Z7359 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z751 71),Z4769,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5476,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2625,Z6316,Z2625,Z2625⟩,⟨Z3633,Z7699,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R (R (R Z7755 u28 28) u92 92) u108 108),(R u65 Z20 65)⟩,⟨(R u78 Z798 78),Z4794,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1656,Z5500,Z1656,Z1656⟩,⟨Z2663,(R (R Z6412 u28 28) u92 92),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4004,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z958,Z4901,Z958,Z958⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5628 u109 109) u117 117),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2911,Z6731,Z2911,Z2911⟩⟩,⟨⟨(R u65 Z418 65),Z4319,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R Z5294 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),(R Z5818 u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7003,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R Z4590 u109 109),Z599,Z599⟩,⟨Z1355,Z5397,Z1355,Z1355⟩,⟨Z2432,Z6116,Z2432,Z2432⟩,⟨Z3500,Z7515,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3787,(R (R Z7792 u52 52) u108 108),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z4814 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z5526 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2706,Z6484,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z305 7),Z4203,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5214 u109 109),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1897,(R Z5648 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4387 u93 93),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1202,Z5318,Z1202,Z1202⟩,⟨Z2198,Z5840,Z2198,Z2198⟩,⟨Z3325,(R Z7154 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4634 u109 109) u117 117),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1392 u92 92),(R Z5419 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2490,(R (R Z6196 u28 28) u92 92),Z2490,Z2490⟩,⟨Z3547,(R (R Z7596 u28 28) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z885 u20 20),Z4836,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u106 Z1752 106),(R Z5566 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2813 126),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4248,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5233 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R Z5689 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6856,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z525,Z4422,Z525,Z525⟩,⟨Z1224,(R Z5337 u93 93),Z1224,Z1224⟩,⟨Z2241,Z5964,Z2241,Z2241⟩,⟨Z3373,Z7262,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),Z4683,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1555,Z5441,Z1555,Z1555⟩,⟨Z2560,Z6264,Z2560,Z2560⟩,⟨Z3595,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3882,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z910,(R Z4876 u109 109),Z910,Z910⟩,⟨Z1794,(R Z5590 u109 109),Z1794,Z1794⟩,⟨(R u63 Z2840 63),(R Z6648 u52 52),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4288,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1125,Z5256,Z1125,Z1125⟩,⟨(R u104 Z2062 104),(R Z5793 u109 109),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6957 u52 52),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z557,Z4462,Z557,Z557⟩,⟨(R u121 Z1276 121),(R Z5359 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2300 46),Z6036,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3425,(R Z7392 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z768,Z4775,Z768,Z768⟩,⟨Z1606,(R Z5481 u109 109),Z1606,Z1606⟩,⟨Z2632,(R Z6336 u108 108),Z2632,Z2632⟩,⟨Z3647,(R Z7716 u52 52),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R (R (R Z7765 u28 28) u92 92) u108 108),(R u65 Z25 65)⟩,⟨Z804,(R Z4799 u93 93),Z804,Z804⟩,⟨(R u1 Z1663 1),(R Z5509 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,Z6428,Z2694,Z2694⟩⟩,⟨⟨(R Z270 u38 38),Z4022,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z999 84),Z5196,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1851 104),Z5633,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u104 Z2920 104),(R Z6744 u108 108),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4340 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R Z5299 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2123 121),(R Z5823 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),(R Z7018 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4599,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1363 u28 28),Z5401,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2450 u109 109) u127 127),(R (R Z6132 u28 28) u92 92),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3517,(R (R (R Z7529 u28 28) u52 52) u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3805,(R Z7821 u52 52),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z4820 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R Z5530 u93 93),Z1712,Z1712⟩,⟨(R u84 Z2710 84),Z6500,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u7 Z315 7),Z4220,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1025,(R Z5218 u117 117),Z1025,Z1025⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5674,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2959 121),(R (R Z6839 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4396 u93 93),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1206,Z5322,Z1206,Z1206⟩,⟨Z2212,Z5850,Z2212,Z2212⟩,⟨Z3333,(R (R Z7192 u28 28) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4644 u109 109),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5425 u93 93),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z6212,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z7616 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z894 84),Z4843,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5570 u93 93),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2825,Z6580,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4259 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1082,Z5240,Z1082,Z1082⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5694 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3034 57),Z6866,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z540,Z4443,Z540,Z540⟩,⟨Z1228,(R Z5344 u109 109),Z1228,Z1228⟩,⟨Z2250,Z5980,Z2250,Z2250⟩,⟨Z3382,(R Z7274 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z736 71),(R Z4695 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1560 63),Z5448,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6284,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3613,(R Z7671 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3886,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z932,(R Z4880 u109 109),Z932,Z932⟩,⟨Z1813,(R Z5594 u117 117),Z1813,Z1813⟩,⟨Z2857,(R Z6668 u52 52),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z368 71),Z4295,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,Z5280,Z1129,Z1129⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z5798 u117 117),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),Z6976,(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R Z569 u28 28),Z4478,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1296,Z5383,Z1296,Z1296⟩,⟨(R Z2321 u61 61),Z6052,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3437,(R (R Z7447 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z779 u14 14),Z4779,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5485 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6352,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3656,(R (R (R Z7737 u28 28) u92 92) u108 108),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38413 ok38413)
