import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s26935 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125353386082376) (lf 57349) (lf 57349)) (node (lf 10846928735012479320070) (lf 8043645206227906461748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912724033677) (lf 136347495743572) (lf 114912724033677) (lf 114912724033677)) (node (lf 3440925) (lf 7305604288900155785236) (lf 3440925) (lf 3440925))) (node (node (lf 221195) (lf 136348770959462) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 7896071254737473241142) (lf 4228259887) (lf 4228259887)) (node (lf 16644833494) (lf 1103490771363348516) (lf 16644833494) (lf 16644833494)) (node (lf 3178833) (lf 8560289131788860375062) (lf 3178833) (lf 3178833))) (node (node (lf 14161207443) (lf 1116978477548503068) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 123151745450042) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047258149) (lf 828747002958528520) (lf 7047258149) (lf 7047258149)) (node (lf 810733704162213916) (lf 7453367404769078444074) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 8117414155484147122316) (lf 8043645201829859950636) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 1008918473160097864) (lf 14161633475) (lf 14161633475)) (node (lf 8121147447) (lf 7305577262904345001996) (lf 8121147447) (lf 8121147447)) (lf 98964502642699))) (node (node (node (lf 1335429) (lf 1117004865827602443) (lf 1335429) (lf 1335429)) (node (lf 15637733513) (lf 7896125296833490157620) (lf 15637733513) (lf 15637733513)) (node (lf 12396576851988690042896) (lf 9150612001129799385178) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260715) (lf 936849887495585812) (lf 3260715) (lf 3260715))) (node (node (lf 95118293049477) (lf 774704906270769180) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460881) (lf 918834385179476022) (lf 12953460881) (lf 12953460881)) (node (lf 999920078253867162) (lf 134704134553680) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3440987) (lf 7674755346455666966554) (lf 3440987) (lf 3440987))) (node (node (lf 810733704834072708) (lf 9150548916650155622428) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629418) (lf 136347495743546) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208400238713586335782) (lf 7453232278088559411208) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 1026906483658555403) (lf 909831590682116158) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 12819095703) (lf 918828888829296684) (lf 12819095703) (lf 12819095703)) (node (lf 125358017388676) (lf 117656200593480) (lf 125358017388676) (lf 125358017388676)) (node (lf 16712130745) (lf 7453178237092054122508) (lf 16712130745) (lf 16712130745)) (lf 100064014286859))) (node (node (node (lf 1409392645) (lf 981902375571374166) (lf 1409392645) (lf 1409392645)) (node (lf 1044936280432214152) (lf 8412679166894570913844) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 46734814781461) (lf 1103464381204840456) (lf 46734814781461) (lf 46734814781461)) (node (lf 3424567) (lf 7453178242589612261398) (lf 3424567) (lf 3424567))) (node (node (lf 1302667) (lf 7527091322972686172188) (lf 1302667) (lf 1302667)) (node (lf 169328347856932) (lf 1008906380545622070) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364451415) (lf 6493884492663606050824) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457383) (lf 7231979450987862016036) (lf 3457383) (lf 3457383))) (node (node (lf 188425) (lf 7084360466799689891884) (lf 188425) (lf 188425)) (node (lf 69823216705583) (lf 8412634137495366893632) (lf 69823216705583) (lf 69823216705583)) (node (lf 827437) (lf 936849886690279432) (lf 827437) (lf 827437)) (node (lf 94567328809004) (lf 7674728344649111994430) (lf 94567328809004) (lf 94567328809004))) (node (node (lf 2886000675) (lf 1026915279886385196) (lf 2886000675) (lf 2886000675)) (node (lf 40136939708425) (lf 1008918473160163404) (lf 40136939708425) (lf 40136939708425)) (node (lf 3514795) (lf 7010555458514021908492) (lf 3514795) (lf 3514795)) (lf 136348770959418))) (node (node (node (lf 1105927) (lf 1117012563684425818) (lf 1105927) (lf 1105927)) (node (lf 3288703013) (lf 98964503052340) (lf 3288703013) (lf 3288703013)) (node (lf 14967038163) (lf 1103472078591655956) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 1044936278686892054) (lf 3547567) (lf 3547567))) (node (node (lf 14026940557) (lf 7527136358968959959068) (lf 14026940557) (lf 14026940557)) (node (lf 11437260579116744491030) (lf 112155286896698) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 193520556818512) (lf 8191020976244990836744) (lf 193520556818512) (lf 193520556818512)) (node (lf 3539321) (lf 7231979452087373643814) (lf 3539321) (lf 3539321))) (node (node (lf 981871590588432522) (lf 8412535047308448284716) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 869299194305118384) (lf 8265123235300205346880) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 2007251) (lf 8191246156226359771144) (lf 2007251) (lf 2007251)) (node (lf 98960878764043) (lf 8191291228506517274698) (lf 98960878764043) (lf 98960878764043))) (node (node (lf 55528894275589) (lf 9150404814656219037748) (lf 55528894275589) (lf 55528894275589)) (node (lf 13758980291) (lf 1026932873683042380) (lf 13758980291) (lf 13758980291)) (node (lf 3244303) (lf 6124994653782087483412) (lf 3244303) (lf 3244303)) (lf 105559961894923)))) (node (node (node (node (lf 548869) (lf 6845693963) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 9150449850652492824628) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 990906280989769868) (lf 981902374967394390) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 3326241) (lf 828753600833699860) (lf 3326241) (lf 3326241))) (node (node (lf 1269899) (lf 136348771008632) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 864791190858891318) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 1103492970520854566) (lf 1794139) (lf 1794139)) (node (lf 3342673) (lf 7453232287984164061210) (lf 3342673) (lf 3342673))) (node (node (lf 1220629) (lf 9150503880653881835548) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 117654589980730) (lf 136901614297269) (lf 136901614297269)) (node (lf 125909316706469) (lf 7674539163777948139528) (lf 125909316706469) (lf 125909316706469)) (node (lf 864776894657298443) (lf 8560199070791429079082) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 253975) (lf 918828887084433452) (lf 253975) (lf 253975)) (node (lf 55530505183301) (lf 112158642372680) (lf 55530505183301) (lf 55530505183301)) (node (lf 7986798679) (lf 8559955859918876213260) (lf 7986798679) (lf 7986798679)) (lf 864791188308672523))) (node (node (node (lf 1597575) (lf 119855827861588) (lf 1597575) (lf 1597575)) (node (lf 12416491657) (lf 918833286875807796) (lf 12416491657) (lf 12416491657)) (node (lf 14027432081) (lf 1117012562812010586) (lf 14027432081) (lf 14027432081)) (node (lf 3211569) (lf 8560145015501272629268) (lf 3211569) (lf 3211569))) (node (node (lf 7526974222789667537028) (lf 810733699665920028) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 981884780365381686) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 1103490773510832196) (lf 15101305051) (lf 15101305051)) (node (lf 3277151) (lf 7453232293481722200100) (lf 3277151) (lf 3277151))) (node (node (lf 3691241495) (lf 981870489130188828) (lf 3691241495) (lf 3691241495)) (node (lf 12953559221) (lf 105558754000960) (lf 12953559221) (lf 12953559221)) (node (lf 66527500755017) (lf 7010528434717234380808) (lf 66527500755017) (lf 66527500755017)) (node (lf 1116978477548142603) (lf 909834889216999492) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 253981) (lf 1008900880974118956) (lf 253981) (lf 253981)) (node (lf 56630687899719) (lf 1117012562409111624) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007229) (lf 8560027917512914272268) (lf 2007229) (lf 2007229)) (lf 112155286781963))) (node (node (node (lf 4630683653) (lf 117656804704342) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702001000833034) (lf 8412697181293080428596) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1531270608053633044) (lf 1103478674856214536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3440955) (lf 7453232285785140805654) (lf 3440955) (lf 3440955))) (node (node (lf 1140957193) (lf 8412535038512355262492) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740181) (lf 100064014680118) (lf 101716973740181) (lf 101716973740181)) (node (lf 105785658228184424395685918) (lf 5534689829625983565832) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359091) (lf 828755801064947750) (lf 3359091) (lf 3359091))) (node (node (lf 50031738740763) (lf 8043591158634331406380) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372703) (lf 981890277923520576) (lf 106115691372703) (lf 106115691372703)) (node (lf 1712305) (lf 7305766411889671651336) (lf 1712305) (lf 1712305)) (node (lf 1008900883591462956) (lf 7674755366246876266558) (lf 1008900883591462956) (lf 1008900883591462956))) (node (node (lf 11476967587) (lf 94566456541228) (lf 11476967587) (lf 11476967587)) (node (lf 57729796874309) (lf 112158642438220) (lf 57729796874309) (lf 57729796874309)) (node (lf 3211529) (lf 891813890684928012) (lf 3211529) (lf 3211529)) (lf 105557948629003))) (node (node (node (lf 581639) (lf 123152148201483) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 918834384642457654) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577716439) (lf 1103489670777962516) (lf 16577716439) (lf 16577716439)) (node (lf 3211591) (lf 7305793441184017317910) (lf 3211591) (lf 3211591))) (node (node (lf 936845489248239752) (lf 8265006121918684200988) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437512784544503480342) (lf 123151745351738) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305041) (lf 6124994647185017716744) (lf 15101305041) (lf 15101305041)) (node (lf 3359103) (lf 7453376409769309945894) (lf 3359103) (lf 3359103))) (node (node (lf 1946329101) (lf 864785690750566444) (lf 1946329101) (lf 1946329101)) (node (lf 106115490054320) (lf 8412724209487914467392) (lf 106115490054320) (lf 106115490054320)) (node (lf 2023603) (lf 8191291192222633558024) (lf 2023603) (lf 2023603)) (lf 98965375320116)) (node (node (lf 12148056227) (lf 918833285130829876) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921925) (lf 117656200593492) (lf 44535388921925) (lf 44535388921925)) (node (lf 3211543) (lf 7231799298206673846292) (lf 3211543) (lf 3211543)) (lf 1116998270033264704)))) (node (node (node (node (lf 548875) (lf 112155823800331) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 963869282075738164) (lf 12416508069) (lf 12416508069)) (node (lf 5436465223) (lf 9150611998930776129622) (lf 5436465223) (lf 5436465223)) (node (lf 3211559) (lf 7453250299084138692628) (lf 3211559) (lf 3211559))) (node (node (lf 42334217805837) (lf 7084324429206577840156) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215908654132681342992) (lf 100061195862070) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224275530) (lf 1103486374122078256) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490133) (lf 8191120065332397817882) (lf 3490133) (lf 3490133))) (node (node (lf 5704687637) (lf 1008892084881096732) (lf 5704687637) (lf 5704687637)) (node (lf 12953526453) (lf 1026940568519524410) (lf 12953526453) (lf 12953526453)) (node (lf 1099004218327990436) (lf 828752500516749320) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 85770967351324) (lf 936849889374634032) (lf 85770967351324) (lf 85770967351324))) (node (node (lf 4228112411) (lf 94564845682732) (lf 4228112411) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 125351037141064) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712130743) (lf 7453160222693544607756) (lf 16712130743) (lf 16712130743)) (lf 100061195714571))) (node (node (node (lf 1335443) (lf 125351037141003) (lf 1335443) (lf 1335443)) (node (lf 15637881009) (lf 981883680853753908) (lf 15637881009) (lf 15637881009)) (node (lf 5839167571) (lf 1117015860944093280) (lf 5839167571) (lf 5839167571)) (node (lf 3375413) (lf 7674737328758622568468) (lf 3375413) (lf 3375413))) (node (node (lf 139275) (lf 8264952078723155656732) (lf 139275) (lf 139275)) (node (lf 3691405347) (lf 100064014532662) (lf 3691405347) (lf 3691405347)) (node (lf 15101304989) (lf 1103496271203270726) (lf 15101304989) (lf 15101304989)) (node (lf 3408225) (lf 8560054952304818077732) (lf 3408225) (lf 3408225))) (node (node (lf 118209782210711) (lf 1008892086894460956) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 1026926274868215872) (lf 12685058205) (lf 12685058205)) (node (lf 1908965) (lf 8560054936911655288840) (lf 1908965) (lf 1908965)) (node (lf 819749699509993516) (lf 909835988728627270) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 4362313745) (lf 8043744281021662281772) (lf 4362313745) (lf 4362313745)) (node (lf 98531217821732469624815622) (lf 1117015860944044104) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 210015244697662) (lf 7453232280287582666764) (lf 210015244697662) (lf 210015244697662)) (lf 119855827861562))) (node (node (node (lf 11074084997) (lf 117656804900950) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 8412724202890844700724) (lf 1417261) (lf 1417261)) (node (lf 52232641470487) (lf 1103490769484300296) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244351) (lf 7453277321781414592534) (lf 3244351) (lf 3244351))) (node (node (lf 139273) (lf 918820090991296540) (lf 139273) (lf 139273)) (node (lf 103915996881045) (lf 105558753935418) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610245099679) (lf 6272559592575707807752) (lf 122610245099679) (lf 122610245099679)) (node (lf 3539315) (lf 7453277330577507614758) (lf 3539315) (lf 3539315))) (node (node (lf 85232590957989897410068490) (lf 810742499382820908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935550622) (lf 1116998268757901376) (lf 105565935550622) (lf 105565935550622)) (node (lf 974931) (lf 8560145008904202862600) (lf 974931) (lf 974931)) (node (lf 1116987273641295883) (lf 8191246189211708604484) (lf 1116987273641295883) (lf 1116987273641295883))) (node (node (lf 12013854883) (lf 819754093060210740) (lf 12013854883) (lf 12013854883)) (node (lf 12101424440460528091144) (lf 9150566957436944203852) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 3178765) (lf 7231979437793722482700) (lf 3178765) (lf 3178765)) (lf 105558753935367))) (node (node (node (lf 1630343) (lf 125351171489803) (lf 1630343) (lf 1630343)) (node (lf 103915460010125) (lf 1008906378532044854) (lf 103915460010125) (lf 103915460010125)) (node (lf 16577650839) (lf 1103472078725873686) (lf 16577650839) (lf 16577650839)) (node (lf 3408201) (lf 7453376400973216923670) (lf 3408201) (lf 3408201))) (node (node (lf 3422740499) (lf 864776898818342940) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 8456306746) (lf 101717107859607) (lf 101717107859607)) (node (lf 1876195) (lf 7231799291609604079624) (lf 1876195) (lf 1876195)) (node (lf 3506559) (lf 7453277332776530870314) (lf 3506559) (lf 3506559))) (node (node (lf 103914386186381) (lf 981879282807029804) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 9150611986836148224064) (lf 5033746499) (lf 5033746499)) (node (lf 1108019663920054450) (lf 5682263784414951669772) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1026919677798285323)) (node (node (lf 15369347237) (lf 1026919677798334516) (lf 15369347237) (lf 15369347237)) (node (lf 44535388872717) (lf 119855223881812) (lf 44535388872717) (lf 44535388872717)) (node (lf 3326231) (lf 8191029990041315360788) (lf 3326231) (lf 3326231)) (lf 9060384840)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008918476045942860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 98962892193844) (lf 11879637129) (lf 11879637129)) (node (lf 6375989319) (lf 1117010363788755030) (lf 6375989319) (lf 6375989319)) (node (lf 3326247) (lf 855785094202769428) (lf 3326247) (lf 3326247))) (node (node (lf 81000834017453136398098442) (lf 8264916049926136627228) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1450157) (lf 1026920777310076982) (lf 1450157) (lf 1450157)) (node (lf 122610379350219) (lf 134702926594110) (lf 122610379350219) (lf 122610379350219)) (node (lf 3424599) (lf 936849887898239002) (lf 3424599) (lf 3424599))) (node (node (lf 810733704834072708) (lf 85770363371548) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1116998273120780468) (lf 1117015860944044090) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 57731273252903) (lf 828753600028393480) (lf 57731273252903) (lf 57731273252903)) (node (lf 963856091493089308) (lf 7453376415266868084784) (lf 963856091493089308) (lf 963856091493089308))) (node (node (lf 6375858207) (lf 7896125292435443646508) (lf 6375858207) (lf 6375858207)) (node (lf 112163408068740) (lf 981902372551442504) (lf 112163408068740) (lf 112163408068740)) (node (lf 206716307161192) (lf 828747003226963980) (lf 206716307161192) (lf 206716307161192)) (lf 100064887095350))) (node (node (node (lf 1089541) (lf 136347495596043) (lf 1089541) (lf 1089541)) (node (lf 1044936280432230564) (lf 1116991671688134708) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14430134467) (lf 1117018060370149476) (lf 14430134467) (lf 14430134467)) (node (lf 3506485) (lf 8560199058696801173524) (lf 3506485) (lf 3506485))) (node (node (lf 81605370723245044590002182) (lf 810733703289798684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 8412697182392592056374) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 5534653800828964536328) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375461) (lf 8560081973902582349860) (lf 3375461) (lf 3375461))) (node (node (lf 963870386419851398) (lf 1116978477548748828) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356244535) (lf 918839882737614912) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859755) (lf 855785093397463048) (lf 1859755) (lf 1859755)) (node (lf 94567328710700) (lf 936859785516154954) (lf 94567328710700) (lf 94567328710700))) (node (node (lf 10625756967207314882576) (lf 9150566939844758159404) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 13356253318) (lf 125352782102600) (lf 13356253318) (lf 13356253318)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075)) (lf 6845579275))) (node (node (node (lf 13221601413) (lf 1008926172627337306) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1026919677932896308) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426780905495) (lf 1103463281961631756) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375425) (lf 891813891356016662) (lf 3375425) (lf 3375425))) (node (node (lf 663569) (lf 1026906483658801180) (lf 663569) (lf 663569)) (node (lf 9002857885867424645268) (lf 1026926274868150330) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123160269340830) (lf 7231790284410349322248) (lf 123160269340830) (lf 123160269340830)) (node (lf 3424633) (lf 909828290939273254) (lf 3424633) (lf 3424633))) (node (node (lf 711654513434574986) (lf 7527091331768779194412) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028272) (lf 8412679173491640680512) (lf 175926223028272) (lf 175926223028272)) (node (lf 679987) (lf 8191237149027105013768) (lf 679987) (lf 679987)) (node (lf 98965375107124) (lf 8560289157077627813956) (lf 98965375107124) (lf 98965375107124))) (node (node (lf 8338730055520019054755) (lf 8043600170231632674868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3293453) (lf 7453376395475658784780) (lf 3293453) (lf 3293453)) (lf 981890277923356683))) (node (node (node (lf 9731907717) (lf 125352782102539) (lf 9731907717) (lf 9731907717)) (node (lf 846771849111306380) (lf 100064014319670) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9076798001593970114710) (lf 1103490770423824406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162443) (lf 7674755344256643710998) (lf 3162443) (lf 3162443))) (node (node (lf 12013707411) (lf 981870486714122268) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1117004865827602490) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1859747) (lf 8191029983444245594120) (lf 1859747) (lf 1859747)) (node (lf 774704900767711243) (lf 936849888971980842) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 846763051944411276) (lf 864785691287486508) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 1116998269160849472) (lf 15235326147) (lf 15235326147)) (node (lf 2023543) (lf 6493920523659648335884) (lf 2023543) (lf 2023543)) (lf 98965375467572)) (node (node (lf 125906229502117) (lf 864790089333997620) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 123153758814292) (lf 114912724082829) (lf 114912724082829)) (node (lf 3277083) (lf 6272586620770541846548) (lf 3277083) (lf 3277083)) (lf 117657073008712))))) (node (node (node (node (node (lf 90117) (lf 125351037042699) (lf 90117) (lf 90117)) (node (lf 10847144907794593103878) (lf 8265006135112823734324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121510062301325) (lf 8456552532) (lf 121510062301325) (lf 121510062301325)) (node (lf 3490077) (lf 7453178241490100633620) (lf 3490077) (lf 3490077))) (node (node (lf 352267) (lf 8456552459) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 8043645207327418089526) (lf 3154468903) (lf 3154468903)) (node (lf 2031830) (lf 1103496268921569316) (lf 2031830) (lf 2031830)) (node (lf 3211601) (lf 7453223280784909303834) (lf 3211601) (lf 3211601))) (node (node (lf 12013756563) (lf 85770363273244) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 125351037141050) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 57731139018789) (lf 7010456377123196321800) (lf 57731139018789) (lf 57731139018789)) (node (lf 819740897712504843) (lf 7453376411968333201450) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 990895282651824268) (lf 8265006130714777223212) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235375299) (lf 1026932871938015304) (lf 15235375299) (lf 15235375299)) (node (lf 8523800679) (lf 7453151215494289850380) (lf 8523800679) (lf 8523800679)) (lf 98965375664180))) (node (node (node (lf 1597573) (lf 1117004867103031372) (lf 1597573) (lf 1597573)) (node (lf 12416589989) (lf 8043699249423435006004) (lf 12416589989) (lf 12416589989)) (node (lf 12396644407632502292496) (lf 1026940570264436826) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3309867) (lf 1044936278552674324) (lf 3309867) (lf 3309867))) (node (node (lf 112711552835717) (lf 6715425576528734748700) (lf 112711552835717) (lf 112711552835717)) (node (lf 1581233) (lf 8265060179407863906358) (lf 1581233) (lf 1581233)) (node (lf 999920078253801626) (lf 134705745166440) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3490139) (lf 8191264180520473935898) (lf 3490139) (lf 3490139))) (node (node (lf 98966516703364) (lf 8265123215508996046876) (lf 98966516703364) (lf 98966516703364)) (node (lf 1414164371814629402) (lf 8456552506) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1908841) (lf 7674593206973476683784) (lf 1908841) (lf 1908841)) (node (lf 1026906486276390940) (lf 936853188446388286) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 14966579351) (lf 9150503889449974857772) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 1008926169741606984) (lf 1630279) (lf 1630279)) (node (lf 16712016057) (lf 828752500785184780) (lf 16712016057) (lf 16712016057)) (lf 105557411708939))) (node (node (node (lf 2483134469) (lf 981902375839809622) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 963869283149594676) (lf 1400875) (lf 1400875)) (node (lf 186922681647172) (lf 1103472077786349576) (lf 186922681647172) (lf 186922681647172)) (node (lf 3522871) (lf 828753600967917590) (lf 3522871) (lf 3522871))) (node (node (lf 1302663) (lf 819740899725983772) (lf 1302663) (lf 1302663)) (node (lf 169328347856916) (lf 1026920777444524086) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364418639) (lf 7010393326728413020168) (lf 69825364418639) (lf 69825364418639)) (node (lf 3342697) (lf 7305766427282834440228) (lf 3342697) (lf 3342697))) (node (node (lf 172041) (lf 810742495758942252) (lf 172041) (lf 172041)) (node (lf 96111964126363120197550110) (lf 9150503900445091135552) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 630829) (lf 999900281473581064) (lf 630829) (lf 630829)) (node (lf 963864887317676076) (lf 8560172060188781084734) (lf 963864887317676076) (lf 963864887317676076))) (node (node (lf 3422871587) (lf 9150611975841031946284) (lf 3422871587) (lf 3422871587)) (node (lf 57729796874311) (lf 1026932871938080844) (lf 57729796874311) (lf 57729796874311)) (node (lf 3547567) (lf 7453277316283856453644) (lf 3547567) (lf 3547567)) (lf 8456192011))) (node (node (node (lf 73735) (lf 119855828156506) (lf 73735) (lf 73735)) (node (lf 11068262641749675245580) (lf 1116991672091082804) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14430134471) (lf 1103473178103300116) (lf 14430134471) (lf 14430134471)) (node (lf 3178821) (lf 7305766419586253045782) (lf 3178821) (lf 3178821))) (node (node (lf 11879456905) (lf 864776895999770652) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 5637734458) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101321437) (lf 8559955857719852957704) (lf 15101321437) (lf 15101321437)) (node (lf 3187075) (lf 7305766428382346068006) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 819749697026965548) (lf 1286173) (lf 1286173)) (node (lf 106115624304824) (lf 8412697187890150195264) (lf 106115624304824) (lf 106115624304824)) (node (lf 2007219) (lf 8560181037701221892104) (lf 2007219) (lf 2007219)) (lf 918833285130780683)) (node (node (lf 10773132750418740527108) (lf 819754096684089396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698520779) (lf 1117004865827815500) (lf 14698520779) (lf 14698520779)) (node (lf 3260687) (lf 6272568606372032331796) (lf 3260687) (lf 3260687)) (lf 105562445234240)))) (node (node (node (node (lf 548871) (lf 136348502523976) (lf 548871) (lf 548871)) (node (lf 12282290339) (lf 864790092957876276) (lf 12282290339) (lf 12282290339)) (node (lf 990904631520952460) (lf 1008923971121053782) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3195173) (lf 7453232284685629177876) (lf 3195173) (lf 3195173))) (node (node (lf 1400971) (lf 6641602571436743295004) (lf 1400971) (lf 1400971)) (node (lf 35737416622125) (lf 9150449851752004452406) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909905947) (lf 1103509463195516966) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375445) (lf 828755800259641370) (lf 3375445) (lf 3375445))) (node (node (lf 29139004465171) (lf 918820094346887196) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526455) (lf 1117010363385823290) (lf 12953526455) (lf 12953526455)) (node (lf 128108474179749) (lf 8559982879317617229832) (lf 128108474179749) (lf 128108474179749)) (node (lf 85770967253020) (lf 855785096081817648) (lf 85770967253020) (lf 85770967253020))) (node (node (lf 516127) (lf 94563637723180) (lf 516127) (lf 516127)) (node (lf 55531042054213) (lf 117653516222536) (lf 55531042054213) (lf 55531042054213)) (node (lf 7986798647) (lf 5682272791614206427148) (lf 7986798647) (lf 7986798647)) (lf 100064618414134))) (node (node (node (lf 1204363) (lf 119852807913483) (lf 1204363) (lf 1204363)) (node (lf 15637880997) (lf 9150503893848021368884) (lf 15637880997) (lf 15637880997)) (node (lf 15101206673) (lf 1026943867188707424) (lf 15101206673) (lf 15101206673)) (node (lf 3244337) (lf 7305793440084505690132) (lf 3244337) (lf 3244337))) (node (node (lf 7527046280383705464964) (lf 7527082315773431414812) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 1008906378532257846) (lf 3959857203) (lf 3959857203)) (node (lf 14832853197) (lf 1103496271069052996) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 828755800930730020) (lf 3318163) (lf 3318163))) (node (node (lf 5838921751) (lf 8412724189696705167388) (lf 5838921751) (lf 5838921751)) (node (lf 12953559213) (lf 963875879145504832) (lf 12953559213) (lf 12953559213)) (node (lf 66527500738633) (lf 7305676339897124077576) (lf 66527500738633) (lf 66527500738633)) (node (lf 1116978478823964700) (lf 936856486981271620) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 237585) (lf 1026915279752036396) (lf 237585) (lf 237585)) (node (lf 56630687883331) (lf 119855223881800) (lf 56630687883331) (lf 56630687883331)) (node (lf 1810621) (lf 6272640659568023879692) (lf 1810621) (lf 1810621)) (lf 5637619723))) (node (node (node (lf 4630814725) (lf 117654589980683) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 981883681659109428) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 186922681532436) (lf 134702523547656) (lf 186922681532436) (lf 186922681532436)) (node (lf 3506491) (lf 7305676347593705472022) (lf 3506491) (lf 3506491))) (node (node (lf 139277) (lf 819740902544556060) (lf 139277) (lf 139277)) (node (lf 99517816152213) (lf 1116992771602710582) (lf 99517816152213) (lf 99517816152213)) (node (lf 123710025195735) (lf 5682263782215928414216) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391859) (lf 7010528451209908797478) (lf 3391859) (lf 3391859))) (node (node (lf 85231410240267290920763402) (lf 8264952087519248678956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105565935550622) (lf 1008911876090396736) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638077617) (lf 7453340364479616499720) (lf 15638077617) (lf 15638077617)) (node (lf 1026915282100977708) (lf 8191264200311683235902) (lf 1026915282100977708) (lf 1026915282100977708))) (node (node (lf 12013838499) (lf 1116987274044571692) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 963882477289128012) (lf 44535120437257) (lf 44535120437257)) (node (lf 3227913) (lf 909828289194442764) (lf 3227913) (lf 3227913)) (lf 105562444988480))) (node (node (node (lf 1122439) (lf 1117015860944044043) (lf 1122439) (lf 1122439)) (node (lf 103915460059277) (lf 100061195747382) (lf 103915460059277) (lf 103915460059277)) (node (lf 14967038103) (lf 1103490770289606676) (lf 14967038103) (lf 14967038103)) (node (lf 3227975) (lf 7674728322658879438870) (lf 3227975) (lf 3227975))) (node (node (lf 1204243) (lf 8412580074508629049372) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 125351037042746) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709958095056) (lf 6272568599774962565128) (lf 123709958095056) (lf 123709958095056)) (node (lf 3383707) (lf 8191264187117543702566) (lf 3383707) (lf 3383707))) (node (node (lf 1279038238836817932) (lf 94562832302124) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (node (lf 1859795) (lf 8560226073697495678984) (lf 1859795) (lf 1859795)) (lf 963869282075574283)) (node (node (lf 15369281699) (lf 963869282075623476) (lf 15369281699) (lf 15369281699)) (node (lf 44535388921869) (lf 1008926169741606996) (lf 44535388921869) (lf 44535388921869)) (node (lf 3227927) (lf 7305586274501646270484) (lf 3227927) (lf 3227927)) (lf 105561572507659)))) (node (node (node (node (lf 286739) (lf 963882479503720524) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 981883680853655604) (lf 11208532105) (lf 11208532105)) (node (lf 6376005711) (lf 1026938371241181270) (lf 6376005711) (lf 6376005711)) (node (lf 3227943) (lf 828759098391920660) (lf 3227943) (lf 3227943))) (node (node (lf 80999653353768227677749252) (lf 7527046286976412385308) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1369129474381430800) (lf 963870381587365942) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1558297154224275482) (lf 1103490772168654896) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3539285) (lf 7453277323980437848090) (lf 3539285) (lf 3539285))) (node (node (lf 46732801187861) (lf 1026906483659014172) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 1117012562409111610) (lf 136902151184565) (lf 136902151184565)) (node (lf 1099005867796758692) (lf 7453223270889304653832) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 85767544340491) (lf 1044936280431722544) (lf 85767544340491) (lf 85767544340491))) (node (node (lf 6375596059) (lf 1116987273641525292) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 6845792328) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577650871) (lf 6051225687487578062860) (lf 16577650871) (lf 16577650871)) (lf 1026920777309929483))) (node (node (node (lf 1597587) (lf 125353654517844) (lf 1597587) (lf 1597587)) (node (lf 15637815433) (lf 1008905279020630068) (lf 15637815433) (lf 15637815433)) (node (lf 6107603027) (lf 123153758863456) (lf 6107603027) (lf 6107603027)) (node (lf 3391797) (lf 8560181044298291658772) (lf 3391797) (lf 3391797))) (node (node (lf 385035) (lf 8412526031313100505116) (lf 385035) (lf 385035)) (node (lf 12282405043) (lf 963870382661222454) (lf 12282405043) (lf 12282405043)) (node (lf 14832738461) (lf 1103509465343000646) (lf 14832738461) (lf 14832738461)) (node (lf 3440993) (lf 828759099465662500) (lf 3440993) (lf 3440993))) (node (node (lf 819742003734659206) (lf 1026906483793362972) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 105559961960512) (lf 12684992669) (lf 12684992669)) (node (lf 16712016101) (lf 7231916385199915925512) (lf 16712016101) (lf 16712016101)) (node (lf 94561892663307) (lf 936857586492899398) (lf 94561892663307) (lf 94561892663307))) (node (node (lf 6510092317) (lf 963864885103083564) (lf 6510092317) (lf 6510092317)) (node (lf 98531217821735768226848774) (lf 123153758814280) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1720444884563509310) (lf 828755799320117260) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 119852807700491))) (node (node (node (lf 13221568645) (lf 117656200593419) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131685) (lf 1008905279423381556) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834326425623) (lf 1103492968507588616) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277119) (lf 8560081966206000955414) (lf 3277119) (lf 3277119))) (node (node (lf 3288473609) (lf 85767544586268) (lf 3288473609) (lf 3288473609)) (node (lf 9002857885867424759972) (lf 963875879145439290) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123160269373654) (lf 6493920521460625080328) (lf 123160269373654) (lf 123160269373654)) (node (lf 3252619) (lf 855785095410728998) (lf 3252619) (lf 3252619))) (node (node (lf 120407194837147) (lf 819749694074175532) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819284126) (lf 105561572671552) (lf 12819284126) (lf 12819284126)) (node (lf 974899) (lf 7305793433487435923464) (lf 974899) (lf 974899)) (node (lf 1116987274916986924) (lf 8560181070686570725444) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 15235080355) (lf 7527091336166825705524) (lf 15235080355) (lf 15235080355)) (node (lf 12101532530700077023240) (lf 981896877409255500) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 3195149) (lf 7453340366678639755276) (lf 3195149) (lf 3195149)) (lf 105562176651328))) (node (node (node (lf 1122313) (lf 1117018060974129252) (lf 1122313) (lf 1122313)) (node (lf 846773498580123812) (lf 1026920777309962294) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 122609976533143) (lf 1103478675795738646) (lf 122609976533143) (lf 122609976533143)) (node (lf 3424585) (lf 7674737329858134196246) (lf 3424585) (lf 3424585))) (node (node (lf 5570224147) (lf 918820090991411228) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669463) (lf 112155823800378) (lf 135802102669463) (lf 135802102669463)) (node (lf 15369789635) (lf 7305586267904576503816) (lf 15369789635) (lf 15369789635)) (node (lf 3539327) (lf 8560081977201117233194) (lf 3539327) (lf 3539327))) (node (node (lf 121506572230797) (lf 1008900880973905964) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 1026926276613275712) (lf 13356277955) (lf 13356277955)) (node (lf 2040053) (lf 6051198665889813790732) (lf 2040053) (lf 2040053)) (lf 1026919680415924276)) (node (node (lf 12148056197) (lf 98962892079156) (lf 12148056197) (lf 12148056197)) (node (lf 5436448781) (lf 1026943867054456916) (lf 5436448781) (lf 5436448781)) (node (lf 3162395) (lf 8559964871516177481748) (lf 3162395) (lf 3162395)) (lf 9328820296)))) (node (node (node (node (lf 1106053) (lf 1026932874287022156) (lf 1106053) (lf 1106053)) (node (lf 15637815463) (lf 1116991671688036404) (lf 15637815463) (lf 15637815463)) (node (lf 1712209) (lf 8412724223781565628506) (lf 1712209) (lf 1712209)) (node (lf 3162411) (lf 882806691967041556) (lf 3162411) (lf 3162411))) (node (node (lf 95118293082253) (lf 8412490002516081475612) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 100062403821622) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 134703329247300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3490135) (lf 7453340374375221149722) (lf 3490135) (lf 3490135))) (node (node (lf 85771907383428) (lf 8043744272225569259548) (lf 85771907383428) (lf 85771907383428)) (node (lf 34638576115739) (lf 123153758814266) (lf 34638576115739) (lf 34638576115739)) (node (lf 56631493189671) (lf 7010510420318724866056) (lf 56631493189671) (lf 56631493189671)) (node (lf 981870486713761803) (lf 8191264192615101841456) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 10671579287) (lf 8043699245025388494892) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878448541828) (lf 1026938369496236104) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 25233924214) (lf 7010456379322219577356) (lf 25233924214) (lf 25233924214)) (lf 1116992772206690358))) (node (node (node (lf 872488965) (lf 136348770959444) (lf 872488965) (lf 872488965)) (node (lf 1044931881714614408) (lf 98964502904884) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430134419) (lf 136347898544230) (lf 14430134419) (lf 14430134419)) (node (lf 3522869) (lf 8560226080294565445652) (lf 3522869) (lf 3522869))) (node (node (lf 1187979) (lf 819740897981153308) (lf 1187979) (lf 1187979)) (node (lf 12282388627) (lf 9150566945342316298294) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 5682227753418909384712) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391845) (lf 909828290805055524) (lf 3391845) (lf 3391845))) (node (node (lf 7896026205551422750854) (lf 1116978477951549468) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956091) (lf 7896125303430559924288) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663147) (lf 882806691161735176) (lf 1663147) (lf 1663147)) (node (lf 918828891312324652) (lf 999910180299456586) (lf 918828891312324652) (lf 918828891312324652))) (node (node (lf 1335331) (lf 981879285223211052) (lf 1335331) (lf 1335331)) (node (lf 14362927238) (lf 136347495743560) (lf 14362927238) (lf 14362927238)) (node (lf 3195139) (lf 8191120057635816423436) (lf 3195139) (lf 3195139)) (lf 9328967738))) (node (node (node (lf 11074183301) (lf 1026940568519524363) (lf 11074183301) (lf 11074183301)) (node (lf 3020251173) (lf 9150611980239078457396) (lf 3020251173) (lf 3020251173)) (node (lf 12618104422856248672326) (lf 1103490769752735756) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3408193) (lf 909828289865531414) (lf 3408193) (lf 3408193))) (node (node (lf 5436219409) (lf 1116978477548388380) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 105559961894970) (lf 1499191) (lf 1499191)) (node (lf 122610177982622) (lf 7305577260705321746440) (lf 122610177982622) (lf 122610177982622)) (node (lf 3449251) (lf 936849888703545382) (lf 3449251) (lf 3449251))) (node (node (lf 8043492070650799079562) (lf 7896026213243641315372) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691421881) (lf 963875880219361344) (lf 106115691421881) (lf 106115691421881)) (node (lf 1666396739890462770) (lf 8560172030501967134728) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 864790088797028363) (lf 7674755370644922777670) (lf 864790088797028363) (lf 864790088797028363))) (node (node (lf 1351717) (lf 8264961099116549947444) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 1008918475173527628) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 3326221) (lf 8191264172823892541452) (lf 3326221) (lf 3326221)) (lf 1008911876090232843))) (node (node (node (lf 79174032212100) (lf 125353654730852) (lf 79174032212100) (lf 79174032212100)) (node (lf 846773498580074636) (lf 864791188845625398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16711950551) (lf 1103496267982045206) (lf 16711950551) (lf 16711950551)) (node (lf 3195211) (lf 8191264178321450680342) (lf 3195211) (lf 3195211))) (node (node (lf 14161191059) (lf 1008892084880998428) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 112158642372666) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 8559964864919107715080) (lf 1876069) (lf 1876069)) (node (lf 774704907143184412) (lf 1044936280029069354) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 990878240020267148) (lf 7527136367765052981292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624729795) (lf 112155823800392) (lf 13624729795) (lf 13624729795)) (node (lf 8523817079) (lf 828743704692031500) (lf 8523817079) (lf 8523817079)) (lf 1116991672695062580)) (node (node (lf 8412526040113556504708) (lf 7527136372163099492404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793849541) (lf 125351171489876) (lf 121509793849541) (lf 121509793849541)) (node (lf 3293467) (lf 6493947549655459119124) (lf 3293467) (lf 3293467)) (lf 119855827861576))))) (node (node (node (node (node (lf 155653) (lf 125353654517832) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 8412580087702768582708) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121509793800333) (lf 136347898544212) (lf 121509793800333) (lf 121509793800333)) (node (lf 3522845) (lf 828752501322055700) (lf 3522845) (lf 3522845))) (node (node (lf 614411) (lf 9329164390) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 8265006136212335362102) (lf 4228243499) (lf 4228243499)) (node (lf 16644833494) (lf 1103509463061299236) (lf 16644833494) (lf 16644833494)) (node (lf 3244369) (lf 828753601236353050) (lf 3244369) (lf 3244369))) (node (node (lf 14161240211) (lf 918820091528314908) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719541) (lf 136347495596090) (lf 106115288719541) (lf 106115288719541)) (node (lf 6778560549) (lf 7305604282303086018568) (lf 6778560549) (lf 6778560549)) (node (lf 85765799510027) (lf 7674755355251759988778) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 1302559) (lf 9150449846254446313516) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 112157031759944) (lf 1613893) (lf 1613893)) (node (lf 8523800663) (lf 7674512144379207122956) (lf 8523800663) (lf 8523800663)) (lf 100059450884107))) (node (node (node (lf 1204359) (lf 117653516222475) (lf 1204359) (lf 1204359)) (node (lf 11879620745) (lf 8265060178308352278580) (lf 11879620745) (lf 11879620745)) (node (lf 12396644407632502259728) (lf 1117012562409209946) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3457325) (lf 7305766418486741418004) (lf 3457325) (lf 3457325))) (node (node (lf 112711552966797) (lf 810733698726395932) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450129) (lf 8412634131997808754742) (lf 1450129) (lf 1450129)) (node (lf 990912328639266970) (lf 1103490773108179006) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3539291) (lf 828753601907441700) (lf 3539291) (lf 3539291))) (node (node (lf 1237015) (lf 8412697168098940895260) (lf 1237015) (lf 1237015)) (node (lf 1414164371814563866) (lf 136347898544186) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 66527500755045) (lf 8560036922513145774088) (lf 66527500755045) (lf 66527500755045)) (node (lf 85770967498780) (lf 1044939579503476798) (lf 85770967498780) (lf 85770967498780))) (node (node (lf 14966841503) (lf 918828890439909420) (lf 14966841503) (lf 14966841503)) (node (lf 56629748359235) (lf 1026940568519524424) (lf 56629748359235) (lf 56629748359235)) (node (lf 1121531563521933496) (lf 7010501415318493364236) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 105562444922938))) (node (node (node (lf 4630618117) (lf 1008923973604081750) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 963869284760207412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 186922681647124) (lf 1103473177297993736) (lf 186922681647124) (lf 186922681647124)) (node (lf 3359035) (lf 7010510428015306260502) (lf 3359035) (lf 3359035))) (node (node (lf 86871083401350) (lf 8043600157037493141532) (lf 86871083401350) (lf 86871083401350)) (node (lf 1387137825643986964) (lf 1026920779055136822) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825364418591) (lf 7305541231908302716936) (lf 69825364418591) (lf 69825364418591)) (node (lf 3285391) (lf 7453340379872779288612) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 7527082324569524437036) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 918839885556187200) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1908945) (lf 1044936277747367944) (lf 1908945) (lf 1908945)) (node (lf 963864887586111532) (lf 7453376422963449479230) (lf 963864887586111532) (lf 963864887586111532))) (node (node (lf 6644097059) (lf 1026915281496997932) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453641) (lf 112157031825484) (lf 44535120453641) (lf 44535120453641)) (node (lf 3383707) (lf 8560081960708442816524) (lf 3383707) (lf 3383707)) (lf 9329164346))) (node (node (node (lf 188423) (lf 119856096591962) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 864791188308705334) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134423) (lf 1103478675661520916) (lf 14430134423) (lf 14430134423)) (node (lf 3195205) (lf 7453340372176197894166) (lf 3195205) (lf 3195205))) (node (node (lf 14026940553) (lf 7896071240443822080028) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 117653516124218) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025212113) (lf 5682272789415183171592) (lf 123710025212113) (lf 123710025212113)) (node (lf 3219847) (lf 7453340380972290916390) (lf 3219847) (lf 3219847))) (node (node (lf 1946378261) (lf 9150404810258172526636) (lf 1946378261) (lf 1946378261)) (node (lf 106115624304816) (lf 9150566950839874437184) (lf 106115624304816) (lf 106115624304816)) (node (lf 2023651) (lf 7674755336560062316552) (lf 2023651) (lf 2023651)) (lf 98965106884660)) (node (node (lf 10773348923200854310916) (lf 864790088797077556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 981896882577490058) (lf 1117004866230616140) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3293455) (lf 828744804740546580) (lf 3293455) (lf 3293455)) (lf 1116998268757737479)))) (node (node (node (node (lf 155659) (lf 136348770959432) (lf 155659) (lf 155659)) (node (lf 100066766635142) (lf 918833285130944564) (lf 100066766635142) (lf 100066766635142)) (node (lf 990906280989720716) (lf 9150593984532266614870) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 3227941) (lf 7674593213570546450452) (lf 3227941) (lf 3227941))) (node (node (lf 1663115) (lf 6715389547731715719196) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 864791192469504054) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909840411) (lf 1103492970789290026) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391829) (lf 7453250302382673575962) (lf 3391829) (lf 3391829))) (node (node (lf 3557007381) (lf 963856087936303132) (lf 3557007381) (lf 3557007381)) (node (lf 136902151184567) (lf 117656200593466) (lf 136902151184567) (lf 136902151184567)) (node (lf 1099005867797004484) (lf 6272631650169745866760) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 85771235688476) (lf 891813893100847152) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 778271) (lf 963864884029227052) (lf 778271) (lf 778271)) (node (lf 55531042086981) (lf 119852807913544) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986667575) (lf 6272568601973985820684) (lf 7986667575) (lf 7986667575)) (lf 918834384642424843))) (node (node (node (lf 1335435) (lf 123154362794068) (lf 1335435) (lf 1335435)) (node (lf 15637717129) (lf 918833288486420532) (lf 15637717129) (lf 15637717129)) (node (lf 123159329734800) (lf 9150612004428334268512) (lf 123159329734800) (lf 123159329734800)) (node (lf 3260721) (lf 8560172037099036901396) (lf 3260721) (lf 3260721))) (node (node (lf 7527046286980976582794) (lf 810733700471226396) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3557187603) (lf 1026920777310175286) (lf 3557187603) (lf 3557187603)) (node (lf 14832853149) (lf 1103509465208782916) (lf 14832853149) (lf 14832853149)) (node (lf 3342687) (lf 7010528450110397169700) (lf 3342687) (lf 3342687))) (node (node (lf 84023517546408279781031942) (lf 1008892085283848220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953559197) (lf 981890277923422272) (lf 12953559197) (lf 12953559197)) (node (lf 1621361843598295112) (lf 7453250292487068925960) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 85770362912779) (lf 999906881764573252) (lf 85770362912779) (lf 85770362912779))) (node (node (lf 532509) (lf 1116987273641623596) (lf 532509) (lf 532509)) (node (lf 98530627489893313900199942) (lf 1026943867054456904) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16376365244) (lf 828753600296828940) (lf 16376365244) (lf 16376365244)) (lf 9328820282))) (node (node (node (lf 9463472261) (lf 1117010364392734806) (lf 9463472261) (lf 9463472261)) (node (lf 11611234467) (lf 9150566944242804670516) (lf 11611234467) (lf 11611234467)) (node (lf 1761367) (lf 1103486371437723656) (lf 1761367) (lf 1761367)) (node (lf 3522875) (lf 7453250300183650320406) (lf 3522875) (lf 3522875))) (node (node (lf 3288473613) (lf 864776894657544220) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 105557948629050) (lf 103916265447573) (lf 103916265447573)) (node (lf 123710025195679) (lf 6051198663690790535176) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424627) (lf 7453250308979743342630) (lf 3424627) (lf 3424627))) (node (node (lf 85232590831888008332066826) (lf 8412526040109193527340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12886466742) (lf 1026926274868314176) (lf 12886466742) (lf 12886466742)) (node (lf 15570960560) (lf 7674701293364533772296) (lf 15570960560) (lf 15570960560)) (node (lf 1026915282369413164) (lf 8560289153779092930622) (lf 1026915282369413164) (lf 1026915282369413164))) (node (node (lf 15235063971) (lf 819754092120686644) (lf 15235063971) (lf 15235063971)) (node (lf 57729259970569) (lf 9150548943038434689100) (lf 57729259970569) (lf 57729259970569)) (node (lf 3293449) (lf 936849886958714892) (lf 3293449) (lf 3293449)) (lf 918839882200645643))) (node (node (node (lf 1237127) (lf 123154363039840) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 963870381587251254) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577650887) (lf 1103492969312894996) (lf 16577650887) (lf 16577650887)) (node (lf 3293511) (lf 8191237156723686408214) (lf 3293511) (lf 3293511))) (node (node (lf 1812111379) (lf 864776897207730204) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 6845694010) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 6493929528659879837704) (lf 1859683) (lf 1859683)) (node (lf 3408255) (lf 828759099868315690) (lf 3408255) (lf 3408255))) (node (node (lf 103914386186389) (lf 918828887084318764) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 1008911878103760960) (lf 4765294659) (lf 4765294659)) (node (lf 1859763) (lf 8560289124092278980616) (lf 1859763) (lf 1859763)) (lf 981883683873701940)) (node (node (lf 12148121765) (lf 981883680853540916) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 1026940568519524436) (lf 42336231399437) (lf 42336231399437)) (node (lf 3277079) (lf 7453160227091591118868) (lf 3277079) (lf 3277079)) (lf 112159246352456)))) (node (node (node (node (lf 548883) (lf 963882479772155980) (lf 548883) (lf 548883)) (node (lf 15637733541) (lf 1008905279020531764) (lf 15637733541) (lf 15637733541)) (node (lf 5302214727) (lf 1117010363385954390) (lf 5302214727) (lf 5302214727)) (node (lf 3260711) (lf 7453277320681902964756) (lf 3260711) (lf 3260711))) (node (node (lf 81000833945388945089052676) (lf 774704903452196892) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460909) (lf 981884780365283382) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224209946) (lf 1103496269726875696) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3359063) (lf 891813891624452122) (lf 3359063) (lf 3359063))) (node (node (lf 99516339626131) (lf 85768752758812) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 1026943867054456890) (lf 16711622837) (lf 16711622837)) (node (lf 57731273482311) (lf 8560027915313891016712) (lf 57731273482311) (lf 57731273482311)) (node (lf 85771235786780) (lf 7453340386469849055280) (lf 85771235786780) (lf 85771235786780))) (node (node (lf 4228112407) (lf 94566456295468) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 136347495596104) (lf 125907840311429) (lf 125907840311429)) (node (lf 2039929) (lf 6125012663782550487052) (lf 2039929) (lf 2039929)) (lf 1026920779927552054))) (node (node (node (lf 1597603) (lf 6845792267) (lf 1597603) (lf 1597603)) (node (lf 15637880969) (lf 1026919677798547508) (lf 15637880969) (lf 15637880969)) (node (lf 6107619411) (lf 1117018059967348836) (lf 6107619411) (lf 6107619411)) (node (lf 3424565) (lf 7674755343157132083220) (lf 3424565) (lf 3424565))) (node (node (lf 647199) (lf 810733701679185948) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 963870384271835190) (lf 12148170915) (lf 12148170915)) (node (lf 1826911) (lf 1103509466014089296) (lf 1826911) (lf 1826911)) (node (lf 3490145) (lf 7010555471708161441828) (lf 3490145) (lf 3490145))) (node (node (lf 963857191810515078) (lf 9150611967044938924060) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 864795044384964764) (lf 1116998268757803072) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2040041) (lf 7453277314084833198088) (lf 2040041) (lf 2040041)) (node (lf 94567328596012) (lf 999907981276201030) (lf 94567328596012) (lf 94567328596012))) (node (node (lf 794689) (lf 9150548925446248644652) (lf 794689) (lf 794689)) (node (lf 98531217821735768159698950) (lf 125351171489864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 210015244501054) (lf 7010528436916257636364) (lf 210015244501054) (lf 210015244501054)) (lf 125351036928011))) (node (node (node (lf 10000375941) (lf 117657073336406) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131661) (lf 9150593965840568942644) (lf 26941055131661) (lf 26941055131661)) (node (lf 65427317907527) (lf 1103496267042521096) (lf 65427317907527) (lf 65427317907527)) (node (lf 3309887) (lf 855785094336987158) (lf 3309887) (lf 3309887))) (node (node (lf 5435957257) (lf 981870486714007580) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759956) (lf 981890277923356730) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008928926708973726) (lf 828743704423596040) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375481) (lf 882806693175001126) (lf 3375481) (lf 3375481))) (node (node (lf 120407060603027) (lf 7084369473998944649260) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 8043744292016778559552) (lf 1581121) (lf 1581121)) (node (lf 811091) (lf 7453367386077380771848) (lf 811091) (lf 811091)) (node (lf 819754091852234763) (lf 8560199085085080240196) (lf 819754091852234763) (lf 819754091852234763))) (node (node (lf 12013887651) (lf 819754093865517108) (lf 12013887651) (lf 12013887651)) (node (lf 12101532530700077006856) (lf 8412724216084984234060) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 3244301) (lf 8191210129628363997196) (lf 3244301) (lf 3244301)) (lf 105558753935371))) (node (node (node (lf 4899020805) (lf 1117018059967332363) (lf 4899020805) (lf 4899020805)) (node (lf 792728653582860428) (lf 100062403706934) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804653068439) (lf 134702523662358) (lf 135804653068439) (lf 135804653068439)) (node (lf 3457353) (lf 8191246163922941165590) (lf 3457353) (lf 3457353))) (node (node (lf 10134659219) (lf 85767544700956) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 981896874993221690) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789603) (lf 7453160220494521352200) (lf 15369789603) (lf 15369789603)) (node (lf 9060286475) (lf 891813892698193962) (lf 9060286475) (lf 9060286475))) (node (node (lf 103914386137229) (lf 1116987273641410604) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713411) (lf 1116998268758048832) (lf 13624713411) (lf 13624713411)) (node (lf 2007269) (lf 6124985642184786214924) (lf 2007269) (lf 2007269)) (lf 98965107032116)) (node (node (lf 15369412773) (lf 1116991671687921716) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082885) (lf 123152148201556) (lf 114912724082885) (lf 114912724082885)) (node (lf 3195163) (lf 6051225691885624573972) (lf 3195163) (lf 3195163)) (lf 117653516124167)))) (node (node (node (node (lf 1138821) (lf 1026932874555457612) (lf 1138821) (lf 1138821)) (node (lf 12416508041) (lf 98964502806580) (lf 12416508041) (lf 12416508041)) (node (lf 53331750395977) (lf 1008926171754922074) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195179) (lf 891813891221798932) (lf 3195179) (lf 3195179))) (node (node (lf 112710479126669) (lf 774704904660156444) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460909) (lf 1116992771199664182) (lf 12953460909) (lf 12953460909)) (node (lf 120410684874907) (lf 134703463465030) (lf 120410684874907) (lf 120410684874907)) (node (lf 3359067) (lf 8560172040397571784730) (lf 3359067) (lf 3359067))) (node (node (lf 98966516703378) (lf 8265105201110486532124) (lf 98966516703378) (lf 98966516703378)) (node (lf 34638576050203) (lf 1117018059967332410) (lf 34638576050203) (lf 34638576050203)) (node (lf 65427854647335) (lf 7231871349203642138632) (lf 65427854647335) (lf 65427854647335)) (node (lf 1008892087498440732) (lf 882809992917844030) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 12819095707) (lf 8265060173910305767468) (lf 12819095707) (lf 12819095707)) (node (lf 125357547602052) (lf 117654589980744) (lf 125357547602052) (lf 125357547602052)) (node (lf 25233924200) (lf 7231817308207136849932) (lf 25233924200) (lf 25233924200)) (lf 1116992771199516683))) (node (node (node (lf 2483101701) (lf 9060728916) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279761125512) (lf 8043744285419708792884) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14698569923) (lf 1103458883646619656) (lf 14698569923) (lf 14698569923)) (node (lf 3359031) (lf 8560289130689348747284) (lf 3359031) (lf 3359031))) (node (node (lf 1187975) (lf 7084369465202851627036) (lf 1187975) (lf 1187975)) (node (lf 819754100241744018) (lf 981884782781349942) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825498701903) (lf 6051162634893771505672) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359079) (lf 936849888569327652) (lf 3359079) (lf 3359079))) (node (node (lf 188437) (lf 6715425585324827770924) (lf 188437) (lf 188437)) (node (lf 69823350956087) (lf 8043699256020504772672) (lf 69823350956087) (lf 69823350956087)) (node (lf 15168258218) (lf 891813890416492552) (lf 15168258218) (lf 15168258218)) (node (lf 94567060373548) (lf 1044949475108126800) (lf 94567060373548) (lf 94567060373548))) (node (node (lf 2617548835) (lf 9150593961442522431532) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453701) (lf 8456552520) (lf 44535120453701) (lf 44535120453701)) (node (lf 3318163) (lf 8560054939110678544396) (lf 3318163) (lf 3318163)) (lf 136348502523962))) (node (node (node (lf 13221666949) (lf 119853613269003) (lf 13221666949) (lf 13221666949)) (node (lf 3020251149) (lf 1026919679543509044) (lf 3020251149) (lf 3020251149)) (node (lf 12618104422856248672278) (lf 1103492968776024076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3440961) (lf 936849887629803542) (lf 3440961) (lf 3440961))) (node (node (lf 9731940489) (lf 85770363158556) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 1116998268757737530) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 7453151213295266594824) (lf 1843297) (lf 1843297)) (node (lf 3473785) (lf 999900283486847014) (lf 3473785) (lf 3473785))) (node (node (lf 981871590655615114) (lf 8043600165833586163756) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691389105) (lf 9150548936441364922432) (lf 106115691389105) (lf 106115691389105)) (node (lf 2023669) (lf 7453376393276635529224) (lf 2023669) (lf 2023669)) (node (lf 864790093830291508) (lf 8191264204709729747014) (lf 864790093830291508) (lf 864790093830291508))) (node (node (lf 55528894275619) (lf 8412535051706494795828) (lf 55528894275619) (lf 55528894275619)) (node (lf 12175256455500754599946) (lf 1026932872072429644) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3162383) (lf 8560199054298754662412) (lf 3162383) (lf 3162383)) (lf 1026926274868150283))) (node (node (node (lf 1138699) (lf 136348502524006) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 7527136373262611120182) (lf 3288719403) (lf 3288719403)) (node (lf 16644833494) (lf 1103509462121775126) (lf 16644833494) (lf 16644833494)) (node (lf 3260747) (lf 8560199059796312801302) (lf 3260747) (lf 3260747))) (node (node (lf 10403111059) (lf 1026906483658915868) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 117653516222522) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778806341) (lf 6125012661583527231496) (lf 6778806341) (lf 6778806341)) (node (lf 810733703893778460) (lf 7453340383171314171946) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 990895282651873428) (lf 864785692092792876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 14161600707) (lf 963882476215304264) (lf 14161600707) (lf 14161600707)) (node (lf 8121147495) (lf 7010429357724455305228) (lf 8121147495) (lf 8121147495)) (lf 1116991671687872523)) (node (node (lf 1368103) (lf 864790090139303988) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 1117018059967332436) (lf 112713566560397) (lf 112713566560397)) (node (lf 3375389) (lf 7010456383720266088468) (lf 3375389) (lf 3375389)) (lf 123154362794056))))) (node (node (node (node (node (lf 286725) (lf 9060532296) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 864790091347263540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 990906280989769924) (lf 8412697199984778100822) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 3277089) (lf 7674584206371291693076) (lf 3277089) (lf 3277089))) (node (node (lf 1155211) (lf 136348502573176) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 8412580088802280210486) (lf 4228243495) (lf 4228243495)) (node (lf 2031840) (lf 134702523793446) (lf 2031840) (lf 2031840)) (node (lf 3260753) (lf 7010510430214329516058) (lf 3260753) (lf 3260753))) (node (node (lf 7748434236364146507923) (lf 8412634117704157593628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 8456405050) (lf 12416639157) (lf 12416639157)) (node (lf 13134550210374361710628) (lf 7453178234893030866952) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 85771235573788) (lf 8191264189316566958122) (lf 85771235573788) (lf 85771235573788))) (node (node (lf 253979) (lf 864785694911365164) (lf 253979) (lf 253979)) (node (lf 46734412161093) (lf 1117004865827602504) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523800631) (lf 8191020978444014092300) (lf 8523800631) (lf 8523800631)) (lf 100064886734902))) (node (node (node (lf 1335431) (lf 117657073008724) (lf 1335431) (lf 1335431)) (node (lf 15637815461) (lf 8412634130898297126964) (lf 15637815461) (lf 15637815461)) (node (lf 15101206733) (lf 119855223980122) (lf 15101206733) (lf 15101206733)) (node (lf 3178801) (lf 7453340371076686266388) (lf 3178801) (lf 3178801))) (node (node (lf 6346382602072256233604) (lf 7084360458003596869660) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 918834387998048310) (lf 12953460881) (lf 12953460881)) (node (lf 999919527894007962) (lf 1103496270666399806) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162463) (lf 7010510435711887654948) (lf 3162463) (lf 3162463))) (node (node (lf 3691175955) (lf 9150566931048665137180) (lf 3691175955) (lf 3691175955)) (node (lf 1414162721943142426) (lf 918839882200711232) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731273498697) (lf 6494019600652427411464) (lf 57731273498697) (lf 57731273498697)) (node (lf 85768752300043) (lf 891820490707484740) (lf 85768752300043) (lf 85768752300043))) (node (node (lf 999903581552459926) (lf 981879282807242796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630151028807) (lf 119853613269064) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007261) (lf 7453223273088327909388) (lf 2007261) (lf 2007261)) (lf 9060286522))) (node (node (node (lf 2483200005) (lf 1026938371845161046) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 8265123228703135580212) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1531270608053633044) (lf 1103475376321282056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3391803) (lf 7305658333195195957270) (lf 3391803) (lf 3391803))) (node (node (lf 1187857) (lf 8264961085922410414108) (lf 1187857) (lf 1187857)) (node (lf 169328347742228) (lf 1116992771199909942) (lf 169328347742228) (lf 169328347742228)) (node (lf 105784551419033653416149022) (lf 7453115184498247565320) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3482023) (lf 8560145024297365651492) (lf 3482023) (lf 3482023))) (node (node (lf 50031738724379) (lf 810742496564248620) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251522628260181950494) (lf 963875879145603136) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1908913) (lf 7231979435594699227144) (lf 1908913) (lf 1908913)) (node (lf 981879286095626284) (lf 7674737351848366751806) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 11208532131) (lf 1116987273641771052) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 1117004865827668044) (lf 57729259986953) (lf 57729259986953)) (node (lf 3178761) (lf 882806691430170636) (lf 3178761) (lf 3178761)) (lf 105562176553024))) (node (node (node (lf 319495) (lf 123154362843232) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 100060390441014) (lf 103915460059301) (lf 103915460059301)) (node (lf 14967038151) (lf 134702523645972) (lf 14967038151) (lf 14967038151)) (node (lf 3162439) (lf 8560145016600784257046) (lf 3162439) (lf 3162439))) (node (node (lf 14027202705) (lf 8043645193033766928412) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 119852807815226) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321425) (lf 6051207670890045292552) (lf 15101321425) (lf 15101321425)) (node (lf 3416479) (lf 8191237165519779430438) (lf 3416479) (lf 3416479))) (node (node (lf 1946378253) (lf 819749698637578284) (lf 1946378253) (lf 1946378253)) (node (lf 106115624272048) (lf 981890280339488832) (lf 106115624272048) (lf 106115624272048)) (node (lf 2023635) (lf 8191264170624869285896) (lf 2023635) (lf 2023635)) (lf 98961684070411)) (node (node (lf 11611185315) (lf 98960878813236) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 117654589980756) (lf 1679437) (lf 1679437)) (node (lf 3326223) (lf 7010438369321756573716) (lf 3326223) (lf 3326223)) (lf 1116998268757737483)))) (node (node (node (node (lf 286731) (lf 9060728904) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 98961684234292) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 1026938369630568534) (lf 5436465227) (lf 5436465227)) (node (lf 3162407) (lf 828755799856988180) (lf 3162407) (lf 3162407))) (node (node (lf 1155085) (lf 774704901707366428) (lf 1155085) (lf 1155085)) (node (lf 1369121227842879504) (lf 918834384642572342) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 50033349713947) (lf 134702523875376) (lf 50033349713947) (lf 50033349713947)) (node (lf 3424597) (lf 7674611231267590848538) (lf 3424597) (lf 3424597))) (node (node (lf 5704491029) (lf 981870486714220572) (lf 5704491029) (lf 5704491029)) (node (lf 16711622839) (lf 1008926169741606970) (lf 16711622839) (lf 16711622839)) (node (lf 1099005867797004452) (lf 6493992579054663139336) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 918820090991050763) (lf 909828291610361904) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 2080595991) (lf 1026915279751938092) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 123151745450056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712130775) (lf 7305586270103599759372) (lf 16712130775) (lf 16712130775)) (lf 100064618512438))) (node (node (node (lf 1597579) (lf 123154631229524) (lf 1597579) (lf 1597579)) (node (lf 12416589961) (lf 963869282075836468) (lf 12416589961) (lf 12416589961)) (node (lf 1728595) (lf 1026943868799320160) (lf 1728595) (lf 1728595)) (node (lf 3309873) (lf 7453376399873705295892) (lf 3309873) (lf 3309873))) (node (node (lf 7527046286980775231620) (lf 8043591149838238384156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 100062403919926) (lf 3959873587) (lf 3959873587)) (node (lf 15101305037) (lf 1103492972668338246) (lf 15101305037) (lf 15101305037)) (node (lf 3375457) (lf 7453250307880231714852) (lf 3375457) (lf 3375457))) (node (node (lf 118209782145171) (lf 9150593952646429409308) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 1008911876090298432) (lf 12685058221) (lf 12685058221)) (node (lf 16712016101) (lf 7674611221371986198536) (lf 16712016101) (lf 16712016101)) (node (lf 810742500255236140) (lf 1044942878038360132) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 794653) (lf 94566456393772) (lf 794653) (lf 794653)) (node (lf 98531217785703672605851654) (lf 123152148201544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 210015244697694) (lf 7010510422517748121612) (lf 210015244697694) (lf 210015244697694)) (lf 117653516009483))) (node (node (node (lf 10000343173) (lf 1117010364661170262) (lf 10000343173) (lf 10000343173)) (node (lf 94569476931722) (lf 981883683269722164) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232641470535) (lf 1103489669972656136) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211583) (lf 7305703369191469744150) (lf 3211583) (lf 3211583))) (node (node (lf 5435957261) (lf 85766739279900) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 918839882200645690) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025162911) (lf 6124985639985762959368) (lf 123710025162911) (lf 123710025162911)) (node (lf 3506547) (lf 828759099599880230) (lf 3506547) (lf 3506547))) (node (node (lf 85232590957989897477251082) (lf 9150395803058917769260) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12886466718) (lf 105559962058816) (lf 12886466718) (lf 12886466718)) (node (lf 974947) (lf 8191210127429340741640) (lf 974947) (lf 974947)) (node (lf 94564845453323) (lf 7674737355146901635140) (lf 94564845453323) (lf 94564845453323))) (node (node (lf 11476983971) (lf 7084369478396991160372) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874249) (lf 8412697194487219961932) (lf 57729796874249) (lf 57729796874249)) (node (lf 3326217) (lf 1044936278015803404) (lf 3326217) (lf 3326217)) (lf 918839886428602432))) (node (node (node (lf 1368199) (lf 123153758814219) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 981884780365168694) (lf 103915728511117) (lf 103915728511117)) (node (lf 14430036119) (lf 1103509461987557396) (lf 14430036119) (lf 14430036119)) (node (lf 3342663) (lf 8560172038198548529174) (lf 3342663) (lf 3342663))) (node (node (lf 1812127763) (lf 9150449837458353291292) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 136347495497786) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913040483) (lf 828744803935240200) (lf 6913040483) (lf 6913040483)) (node (lf 3441023) (lf 7010555475006696325162) (lf 3441023) (lf 3441023))) (node (node (lf 121506572230805) (lf 94563637608492) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033730115) (lf 1026926275002662976) (lf 5033730115) (lf 5033730115)) (node (lf 1728691) (lf 5534689831825006821388) (lf 1728691) (lf 1728691)) (lf 981883680853491723)) (node (node (lf 11611185285) (lf 1008905279020417076) (lf 11611185285) (lf 11611185285)) (node (lf 5167996941) (lf 1117012562409111636) (lf 5167996941) (lf 5167996941)) (node (lf 3293463) (lf 7674521155976508391444) (lf 3293463) (lf 3293463)) (lf 112159514787912)))) (node (node (node (node (lf 548899) (lf 981896874993221643) (lf 548899) (lf 548899)) (node (lf 12416589991) (lf 1026919677798449204) (lf 12416589991) (lf 12416589991)) (node (lf 6375989323) (lf 117656200724566) (lf 6375989323) (lf 6375989323)) (node (lf 3309863) (lf 7674638249566820237332) (lf 3309863) (lf 3309863))) (node (node (lf 81000834017446539126980612) (lf 8043555121041219354652) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879686289) (lf 1008906378532159542) (lf 11879686289) (lf 11879686289)) (node (lf 1558295504352788506) (lf 1103509463866605616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3408215) (lf 909828290133966874) (lf 3408215) (lf 3408215))) (node (node (lf 99516339626117) (lf 1116978477548601372) (lf 99516339626117) (lf 99516339626117)) (node (lf 16711688377) (lf 123152148201530) (lf 16711688377) (lf 16711688377)) (node (lf 65427989127239) (lf 6272640657369000624136) (lf 65427989127239) (lf 65427989127239)) (node (lf 963856087935844363) (lf 8560145030894435418160) (lf 963856087935844363) (lf 963856087935844363))) (node (node (lf 6375596055) (lf 918828887621337132) (lf 6375596055) (lf 6375596055)) (node (lf 125358017388738) (lf 8456405064) (lf 125358017388738) (lf 125358017388738)) (node (lf 206716307161192) (lf 6272586616372495335436) (lf 206716307161192) (lf 206716307161192)) (lf 100064618659894))) (node (node (node (lf 7158066364012550996100) (lf 136348502523988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 828759099600830600) (lf 98962892292148) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14698602707) (lf 125352782119012) (lf 14698602707) (lf 14698602707)) (node (lf 3473717) (lf 8191264177221939052564) (lf 3473717) (lf 3473717))) (node (node (lf 647215) (lf 9150395794262824747036) (lf 647215) (lf 647215)) (node (lf 12148170899) (lf 8265123229802647207990) (lf 12148170899) (lf 12148170899)) (node (lf 53332690034775) (lf 5460866824533992112136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3514795) (lf 7453277329477995986980) (lf 3514795) (lf 3514795))) (node (node (lf 963870385950048390) (lf 1026906485403975708) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 105561572573248) (lf 1564735) (lf 1564735)) (node (lf 1859787) (lf 8560081958509419560968) (lf 1859787) (lf 1859787)) (node (lf 94567060275244) (lf 1044943977549987910) (lf 94567060275244) (lf 94567060275244))) (node (node (lf 6510092305) (lf 8412697176895033917484) (lf 6510092305) (lf 6510092305)) (node (lf 117661100425350) (lf 1117018059967332424) (lf 117661100425350) (lf 117661100425350)) (node (lf 1720444884563509310) (lf 7305676342096147333132) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 125353654517818))) (node (node (node (lf 11074117765) (lf 1008926169741606923) (lf 11074117765) (lf 11074117765)) (node (lf 3288703019) (lf 1008905281033994292) (lf 3288703019) (lf 3288703019)) (node (lf 52232641372183) (lf 1103509461182251016) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 882806692101259286) (lf 3350935) (lf 3350935))) (node (node (lf 401425) (lf 1008892084880883740) (lf 401425) (lf 401425)) (node (lf 9002839869819446395028) (lf 1008911876090232890) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123160269373598) (lf 7010429355525432049672) (lf 123160269373598) (lf 123160269373598)) (node (lf 3408249) (lf 891813892429758502) (lf 3408249) (lf 3408249))) (node (node (lf 120407194820755) (lf 819749695013699628) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592305) (lf 8265105220901695832128) (lf 4362592305) (lf 4362592305)) (node (lf 811059) (lf 7674728314962298044424) (lf 811059) (lf 811059)) (node (lf 98959939239947) (lf 8560226106682844512324) (lf 98959939239947) (lf 98959939239947))) (node (node (lf 15235113123) (lf 7896026217641687826484) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1008918473562914892) (lf 1663051) (lf 1663051)) (node (lf 3260685) (lf 7674728317161321299980) (lf 3260685) (lf 3260685)) (lf 963875879145439243))) (node (node (node (lf 9740205138888510980100) (lf 1117018061242564708) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123788) (lf 1116992771199549494) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 135804116066455) (lf 1103489670912180246) (lf 135804116066455) (lf 135804116066455)) (node (lf 3490121) (lf 8560181045397803286550) (lf 3490121) (lf 3490121))) (node (node (lf 10403094675) (lf 963856087936204828) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322647) (lf 1008918473160097850) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859779) (lf 7674521149379438624776) (lf 1859779) (lf 1859779)) (node (lf 117656804573195) (lf 909828291207708714) (lf 117656804573195) (lf 117656804573195))) (node (node (lf 121506572181645) (lf 94566456180780) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161584323) (lf 105561572819008) (lf 14161584323) (lf 14161584323)) (node (lf 2007221) (lf 6272559594774731063308) (lf 2007221) (lf 2007221)) (lf 98962892029963)) (node (node (lf 15369281669) (lf 98964502691892) (lf 15369281669) (lf 15369281669)) (node (lf 121510062301387) (lf 1117015860944044116) (lf 121510062301387) (lf 121510062301387)) (node (lf 3244315) (lf 6125012668180596998164) (lf 3244315) (lf 3244315)) (lf 117656804573256)))) (node (node (node (node (lf 1204357) (lf 112157031759883) (lf 1204357) (lf 1204357)) (node (lf 15637880999) (lf 918833285667848244) (lf 15637880999) (lf 15637880999)) (node (lf 101553310987325458780586000) (lf 1026940568653824090) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244331) (lf 909828289731313684) (lf 3244331) (lf 3244331))) (node (node (lf 112711552868493) (lf 9150359765465805717532) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879686289) (lf 100064014434358) (lf 11879686289) (lf 11879686289)) (node (lf 999920078253867210) (lf 134703731900490) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3391835) (lf 7453376403172240179226) (lf 3391835) (lf 3391835))) (node (node (lf 98966046916740) (lf 963856089010061340) (lf 98966046916740) (lf 98966046916740)) (node (lf 32439015923739) (lf 125352782102586) (lf 32439015923739) (lf 32439015923739)) (node (lf 13208400238713586335814) (lf 7305658325498614562824) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 1008892084880637963) (lf 891817192172601406) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 14966579355) (lf 8412634126500250615852) (lf 14966579355) (lf 14966579355)) (node (lf 1026932878448541828) (lf 1117010363385823304) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16712130793) (lf 7305604284502109274124) (lf 16712130793) (lf 16712130793)) (lf 1116992772475125814))) (node (node (node (lf 4630585349) (lf 8456405003) (lf 4630585349) (lf 4630585349)) (node (lf 1044936280432230536) (lf 8265105214304626065460) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14698569875) (lf 1103463281693196296) (lf 14698569875) (lf 14698569875)) (node (lf 3408183) (lf 6125012669280108625942) (lf 3408183) (lf 3408183))) (node (node (lf 1302673) (lf 819740898920677404) (lf 1302673) (lf 1302673)) (node (lf 1482805) (lf 8412724203990356328502) (lf 1482805) (lf 1482805)) (node (lf 52232909938767) (lf 6272523563778688778248) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424615) (lf 1044936279626416164) (lf 3424615) (lf 3424615))) (node (node (lf 1543675913) (lf 810742494819418156) (lf 1543675913) (lf 1543675913)) (node (lf 69823216705591) (lf 8265060184905422045248) (lf 69823216705591) (lf 69823216705591)) (node (lf 827469) (lf 909828288926007304) (lf 827469) (lf 827469)) (node (lf 94563637493771) (lf 7305793463174249873470) (lf 94563637493771) (lf 94563637493771))) (node (node (lf 2885984291) (lf 1008900882987483180) (lf 2885984291) (lf 2885984291)) (node (lf 57729259987013) (lf 136347898544200) (lf 57729259987013) (lf 57729259987013)) (node (lf 3449251) (lf 828759097855049740) (lf 3449251) (lf 3449251)) (lf 136347495383051))) (node (node (node (lf 13221798021) (lf 1117012562409111563) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 1116991671688282164) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104419007622332438) (lf 1103464382010146836) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522881) (lf 999900282413105174) (lf 3522881) (lf 3522881))) (node (node (lf 11879456909) (lf 864776895194464284) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161687) (lf 105561572507706) (lf 65425170161687) (lf 65425170161687)) (node (lf 6510338129) (lf 7674512142180183867400) (lf 6510338129) (lf 6510338129)) (node (lf 3506553) (lf 1044936279760633894) (lf 3506553) (lf 3506553))) (node (node (lf 981870491076804746) (lf 8264961094718503436332) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115557171377) (lf 963875881829974080) (lf 106115557171377) (lf 106115557171377)) (node (lf 2007267) (lf 7674737322161552801800) (lf 2007267) (lf 2007267)) (node (lf 98965106786356) (lf 8560226107782356140102) (lf 98965106786356) (lf 98965106786356))) (node (node (lf 55528894341157) (lf 819754095073476660) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 9150611993433217990732) (lf 120410282221763) (lf 120410282221763)) (node (lf 3211535) (lf 5682272796012252938260) (lf 3211535) (lf 3211535)) (lf 105562176798784))) (node (node (node (lf 106507) (lf 136347495743499) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 864791189650931766) (lf 3288719399) (lf 3288719399)) (node (lf 1835222) (lf 134702523777060) (lf 1835222) (lf 1835222)) (node (lf 3342667) (lf 8560226081394077073430) (lf 3342667) (lf 3342667))) (node (node (lf 12013723795) (lf 85768752660508) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 119852807913530) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 55531981545509) (lf 6272586614173472079880) (lf 55531981545509) (lf 55531981545509)) (node (lf 810733698323546123) (lf 8560145027595900534826) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 990895282651873420) (lf 7896071249239915102252) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 15235342531) (lf 981896874993221704) (lf 15235342531) (lf 15235342531)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479)) (lf 1116991672963498036)) (node (node (lf 56628540137507) (lf 7896071253637961613364) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301381) (lf 125352782102612) (lf 121510062301381) (lf 121510062301381)) (node (lf 3391773) (lf 7231817312605183361044) (lf 3391773) (lf 3391773)) (lf 123154631229512))))))
set_option maxRecDepth 524288 in
private def p26935 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb740e0808300ce0a0418e8612a1730a047668e891c9236c40418191063a03bc12a82490c461aac2fd8167029542de026807aa16b013406e8f8a85230d5c1484ff79fee352c859c1411cc942ae0198120a14f1a0421150678102429a7fbcff7215540be0418087049609240df8251205e3aa225fc4c1097e419c1a34ff7850e3fdc16e8e411ca233d4726808101a60c740e0824b0c3a1b9431490869fef3fdc68381411c8142c62b2853ca15f0c74069803b04aa092431186ab0bb2059c04950ad85020a42855cd21215305047244ff7850e019c04090a9063a0704309c24b0c3e1b4c3098ff6a15339340a08d2ca14f05442fcc5f90495429626b84d920db10dc25245f9a0da17e232ac6ab0ca9194614380670322422c7fb86130da6194233fc6570cfd17ce37185f28c2f09fc0668ff704aa185a822d04504953df60298f7c8407019c10145e38bc602e2851c1630295428607380c4a04f409c04b48bb91760cf4466509980e2426284fc6670b8d3f6605c8fd90bb9403e80780b8a13b0a0c7fb509b8cd219ee372867aa13311bc09a466b81be031214fc29f0189178605c85dd0bc21b8c36985c70cd642641d65093832202048495099801201da84bc35711bd425622685eaa12703bc16e85eaa123038413d45e78bce02e2847c0b90bba1b8c2e380769f07137c7c1508d8bba02e22dcc0b906ae16e2841c3c508493fe67fc8202a0cf420c05c46cb8dce1b2c2ad46178126419c30b4f9180b63e42845c31d06854226069908786ae0a4a842c4df0849403e8078206a107178c329c6c50ca5400e00c80b9200616ea840c6ab0c4541fe07a907d80da068c2358134a0f306440409078a0f703d4823466f8cae19ba83cc3430296195435585faa04f409c05c50778bbe02e2802c31d017240140a54f83817210947c185dc848b0c741225075886a12dc249507381060912838c33b06b141be37686478dce191a836c6c50c4141ae34486570bb541a631190678d561762136c08701be09b4817506588663faa2e0c5c10d21418e2bd85988d3f1b9c34f46d98db61b622f2c5e50171418634d86b70de11a36373868ca0bf04f41614f9585560b0a30dc61b1f2a0a32816d02d1fed3f1e1ac86459f8e191282ecfdb0581416e2c284bb0b65416615582c0a0af06741a9505585460d92829c63b0cc241463708f68a09f0a8c1b0504d8c761984370859aa0970abc19f8322a0930aac19186450dd61b542cc500d81ba40327f9c0bf01823fca823c06d03420bbc099503f855640fa822c0b920061872821c6e30c35410636986128b971b4c2e545eb80ca02e42f5812c8b7317742dc8627052540fe1608fb9064540f63758644a0770c2c1a950398582404e7ed85988ba7404c2e95037848e40d630e9013a0260a3a819c2ab1fbb3f742cc50318dca174a817c057014d40b6123861120571b9430e500fa01e184a80ec067203940a60c3816701720254813c5dd0dc61742812c0cd04be0a3a806c087009a029a307c89d116a077c49945bd8c1e185c2dc85bd0b8e19b480650238bc202e2806d00d00ed4086369866aa03f18bc147501d8382080a80dc37108ae0ed280cc0b90bba16e4313828ea02f024c14690158ba6404e3728628a023023406245eb8bd6403e36985e08c5f16f4317500d80120eba805c6c50bf13ffe7ff860ea0131b8c30750078dca17d2333c6e30ccd40162fa90038dca177a33ec5f90d8a19f20aec08902b9400607a81328bdb17b436286149fff1b8c2e34ffd85460da27fdc5bd0c2d3fe630b80b90b7a17920b0c08902c13fde0e0820082c303f40b04ff5851a02e431386e30bb93fce02a80a69fe302fc1a94fef9ede165a7b9c08902c1190e2bd8f728b87170c3214fed85863ee67dc864483a307440e985709fd711147f4c6910b3617062e086de9fcf17147e046e98af63f7c2e2c5c50dd13f96151854c9fc70c8c2ac84929fc31a4415585c10c720b0a7efc57b0b653eb67d686449fbb0b0c7edc6d70c671b9c3194fd38aee3f4a2dfc6d90b7e19741ac45c58b8a1b542cd4fd98b721a042104fd7886211127eac3310b59116e2c483a908b53f4e15982d49fa306941a74fcf8ae614d42d24fcd8ab20b0a7e5c57b0b353f260e580369f8f171432c4fc58d1e11127e1c43309253f062c385b28c7b1bac31e4fbf89c21a3437386b09f7b10d42494fbb8dd23ee637586309f6f0aa41614fb5895616b27d9c12b05c91b36366855a9f631804347c6db0d1d3ebe345869d8dd61a727d6c6eb0da93eae2df864105c93ea634586958dd61a527d3c6010c6b1b6c31a42a7854e03127d2c58d1f4704ac22e4fa1865a16b27cfc4ab07c6101a7cec4e10db21b6c359450d8aea14327cdc4310885099e0e48267049d0b2e16580f902313e661bd83e49f2f0a3c3078f958dc6189a0e6c32b0b59072e0e581cd0ae10ede03883b69f27163c2694f91859e04627c7c4af08113e3620784229f1701ac03d46a78dc61a9a7c4c0f502353e1e257840c9f0b199c7c1c6e30d010f9604683e489cb13942d64f8180e20dcc1dc4f7f80d60ee27bec06b01ca01ea7bdc4b31ef30ccc2d64f77896616b20e7c1cf049d1aee37386ba9eeb12bc2d64f738b323dc62d88f6f8daa3db637586e89ed715fc2cd4f698b02166a7b3c2af06720c827b2c1cf04193d8e25b84350921) (q (ReplayFast.packedGroup 6 0x19c16d85b90c2218547fd902b0c0e194c1258247063a09441298d071d06034c0a183570282062c70183451c82179407a82cb02c606e425e907d1d450b2e07a80571fe60b2c08c8135059e164c17d45f981da17e236dcf151d263bc4369c285063a0704180c24b05f3187c820820084930be42b4830083773a247728ecd1da20c7414281bb1b6209540669035049106ee7448ee503223b34142831d1da201ec16d8087216a34840a08e4900da0d5c1a181430c9e382c815805501ea092c0dd8013037e00dc83c8ea902c61b441678ed88da3008c85546cf80fe405a30bc07f0c2d1b3603f90268d93019c7fc46c780ce403a362c58120911b0e06590288d83013c7c545bd80d216f22fcc2850bf1091604182448d7f104c84246bd850e424a35bc417203501de0318076829702040a5420180ce080204bc07f012d091e0418246829b02040a64151810205421d8c06907610ebe03483ae812701fc04943db810a0f6a1d6c06907590ed603483b4876701a41d9414f8102053a102c067040908260338208840f019c103412d80ca04b21ecc08507b1025603f8094813301fc04c424b8106092a1eec08507b9092604182488d6b1b6c36646ad8db61afa34cc6db0d3119ce36d86728c831b6c32045ff8dce17fa306c6d30c1919e6371908c8cc31b8c33c465f8cc2197a326c6610c9918ee330863a8c0b198430246ab8d6e1ad2351c6b70d451a6e35b869a8d231adc34846778d6e19da301c6b70c051aa636386c08ceb1b1c33a45bb8dd616ea344c6eb0d79195e32b86c28ccb195c35646238cae1a2230ec6c50d51181e362860680331b9400c46138dca1992305c6e50c15156e368855a8bbf1b3c2ad45bb8d92156a00cc5bb0031177618e8191050a0d0a2dcc06721390b2e02d82ca84cf022c13340af810e02ba055c0870155143e2ba850e85af15dc16b420d80de0832127c08b049d073e04581ce877301c41dc413380da04ca09cc06d027104ee036813a8153021c05440a7810e029a056c087015904de0368136826b01b409a45138aea144a288c5750a210b562bb82d485b315dc16c42d38aee0b4a2d2c5730b49056e044815a82b302240ac415f8112057a1ddc07107750a3e1bd83b6817301bc7b2407b8c2601ec7728f151d36061c77e8081206e352c0a18e2701ea035c0368133026e068c7a580b904a63b146ed8f208173070413f8067048e187437285df017210642378f4480f7184c03d85b9051e3a4c69a8ed11de2370c0408191050e0c740e080c90496188c35585fb1e1e059c2ee90b91c2a09646ed8eb6851f0a041478e891b423a3403f8255038242ea147c28101023c041478d2d1b72034c01d835702ce050c80b8e1104be3abc77b8ddb859e016c07a811e851f019c0c88081050201b418e81c12186092c09981370c3a068c37285df0c523c6406980b901a6376c12a828e9bb7376c20c846f1bb13c6614090c5198d3c0604082811d9a34848578db09d3f01b480045b980f6184c2dc8e931a6a3b44778808103220c7403182870382092c30e86230dca1aac2ef85fb01a202e42ee8e1501ea01b4099813703463c6c20c846f1e31177604080ed02ca052a2dcc07b0c2616e47468ecd1a5a02040c8806702861774708462589ee00da2eec0f500aa0d5c140806d026604dc05f8ef70bba00f4757861b859e047a2eec0d3010e11bc2358f031e0e106405c8ff50bba094437180ab0b8e01dc1e283c11e0a100478045f58c6e1b1c31245b980f6184c03685f500ce186c68381431c0603d4099813703463a8c0c580d301060a042dc841908de3a7a30dc1c100ce020c140806d063a092c30e86e50bbe18a4817861b01ea04cc09b908901a6428e1ab8281052542260d181910502359c06b80b9083211bc6ae502f8502070407681650bf1186e140808303820c74125861d0dca18a48448cdc8beb020c140806d1a423a240698191063a050c70580f5026604dc05f81a31dd6186c37285f50c3a092c81780132145186e03185df017210642378ee882f70cac139407b8c2601ec7498ed11de20a1c0e090b71b86032c0b390b904b23adc1148f0e80f7184c140861b217a3a3404080d706ae42dc6dc8167219201ec77b417982f616ac0bc50c980720144757825f202d01ee03690c901ea04cc05f807aa19336e470880411d1a059c06b8081202e097c863c2291d5d42f61408083038242dc85e8da104aa42ee85d8246a17b070414090bd1b964316066825502ce42e2861c0eb01ea17e4860c16702ca360a85ec1c1217a095412990bf8452369a85ec28101060c7412590bb8c3a1b943148290a173020c18e824b0c461aac2ec85f9000a024a148c28101ae0a4285bc04d01ba01b403d4ff784aa094c6d345f98106064418e85f90295186e7668e8906ae035c18e82811db2020c1148ea9037e094c30d824a8c273fdc3098ee5206f3c5477e8f211d36020485b80d7206d42de12982291d8940de0e0827f206d422e03590b68c27184c7498ed11de23944816c08103220c74077828703820b74125861d0c461b94355864f0bf6422c0d6814a8c270a0485a90b90c2639346dc82dd205a3abc1148ef6a05b033403381bd04be3e5c10046138502020c0e086131c82364418e824b0c3a1b943148255019a0a3a309c2dd0382020c03382810c26368412a902c8c27) (ReplayFast.packedGroup 6 0x4940d38185034206940a08e791cb60be473d86790d0208c473e83cf0d7d069e09284d50506019c04181a7091603d483d81351e763ce40c6841308de19e47988681078a1afa245c1870282396c17c848a834f135483f81a70249122e1ae8ef0834f050472d835d069d049626a82830382019c04181870bba069c09280f50346194c7a48f4b0826137c2f285e31ff6420430e824b063e16e480e82db0b160b9409b863f089a11bc2638f450916146c36546538382019c82286d305b604dc2378653082610647ad46539ec210447ae41a789aa17740c381c100ce42cc0d39045028239e42088e710c43119c1dd45dd830e0a0c03380830bba03d4099813505b641f43698f491e96104c26f867908de1a048418f448bbb061c0e08067216641142ee814105f117760e0828321660c7412586212016061c03390450bba05040d68e79029e10442448e7108ce136a2eec2830382019c18e90450496188480586530bba0b7473c84111ce2119c26d848902a2053c075816302ce046c02a8d9089ab37b46b3866b1e0237b414181c100ce13540d181430382019c6f68d211a2711bc1dd44d58286061c6aa831d1bda1354690846f1b711356273907d08d61354075848920cd19ae03381c10506359c6f68f011bda061c6aa90450cd6068c0a18d128cd7050c6f6806d1a2641f4015866b2185359e0a18e1e9a27344c71a4d558286389a690ce271c6e38bc0c884192089344e2098e3685f339e42098e7a83770bcc0e0803905f2341c2fc81bb1a0d322613785ac8377152469f8d651912352c14181bb01be3d920ddc2830376061c7b28c53050607040338083010e3fdc83b902b048e0944053817782ee42120ddc05500b6331c0dd8d129913061c0e08067208a104c2088d671aba40b467a80f5034611cc09a45f999ba3adc09e8f910bf10be601c82f301c61b0417c41bb82ce06ea17ccec5044a038c141822f211643046e581bb1d750bce01c8c891d123554690806301a2050c0a08ed91c16392407a907b20fa3b9477582f908323ba4175c46f026e0edc17582f306fb0dfc1be857085f3061c8228013037e4014754816304da0be284ec66f0759401604182852009424e08d908d86620b4a822c083050a0c748225089895e101a842c1750b5941e60658dcaa093036479c5037809e031c7c545f99a9617e466e503588de04da817c5650b4940a615982d2a04f08bc77b501f882619e26d3c35f0b590be686082f902ce364217cc1631b4e0be40b38dca9b4f059c6d34f9199ea3c0469f4f65998e059c0dd82231a253c3e278850c9e0306841ae82ef06953bc614181c10106019c81190411f213b466838ec5845e3a5a75bc16519b93a4e18e8191029535566aa8ed89d0706940624e158236048c07c82d29bbb0db41d64d55845e00e601c8d551e1d370e0d0806d018936e609a8033076d355601c8e831ded34d61bb839c8dcb080c00b83ae85970bdc17a857080f713c429e403980f6385401c8ef11a6a370c76882831d26059c06581bb04523ada0ddc2590dc900e670a807b059600e406b8e8d038209fc6d08255037500e601c8f65203d0b3e15583208073035c01c8db91a5a059c11482cf00863aba371d0591f720c821a2c3f101290b3e13f82291d5e097c1a240398dc600e47628ddc80731b8c01c81c101ae09fc09e8ec5198e337412a81670dca01141238d131aaa420416785d9023e026401983e7073137766638cf5008241ec66e4dd99bb214646ee4ec58382035c1148f008dc7070406b827f0dc6331c76290be8dc7035c0b382550dc50b2e1658ecc9c2b01ec85a90271a6b385469a4e51858218cc32d83589c2b050c0a08e1520f63942813d0b500f63a0c696901f8286384483d81411c99406e13885aca02f03840bb840301513a0e16582571d0537b60a181411bd9403e7cb8202a00304540f480369d07035c7414ff981ae39927fbc4130822359c6ae81a51feb01c40624ff38a7a13c427c81fa9f23080416d834a9ecb034c12b8e829e43172c03b4f1b8a1608fa78cc5770ae60c6278ac5bb0c613c1633c90a69e033fdc7324ec5838209f412981ba9d070704732c27d0375376e285839c8d371a6c2ef42cb80f60b2c6908ed90286382c83d90a88dd7038420080aa8dcf0dcc1ce45cda03e1732372c043037e1b8e0499069048d0b2e06b8ed904fa08a41658ea8852309f4148437786f20ddc2b846db832619e2367c2e30c3718f4318430184fa0b2e1298291837e06ee81a824680f701ec0dd82911d263bc478a81c1050a0c7416d830085230a440dd82cb1dfa186c77b461f8d56138230dcdb906ae3a340b386151d5e186c6968141028639346ed8e108c3736e41ab8e8d02ce431c30ac27f0ba70334021825f0d9d12f601d80cd068b174c04942f981ea3e42165c1bb038209fc148807b05b60b2c6d08255048e187c82085b88597070413f82f90496091c18e82551ba50a460dd807b05b61b6c85a81bb00f60b2c7468efd1a5a02040c881431c220b6c0a08e4d01ea015477e80d304fe019c77b907d1e0e0a4410081bd0c363aba148c3570c2a3fec80486070ca61794313834508260a4425e8f0504a206e40708163014d0b2e0dd827f216a01ec16d81c10596352c0a081430b72399471386112056091c1298ec500aa3c8430dc0f50c350b2e0e0808304fe))) (q (q (ReplayFast.packedGroup 6 0x3eac1888dfa9fcf059c6b94dfb8056007408c8df71e1203040438dfb063a0d4c0eb4dfb8056007408c8df7010e02246fd8169027a362a6fdc087011235c412a82591bf6088c6fa4fb3867e190a3cac795067e21ea6cac087011236547ae4dc184b2094c6e04eb58dae18cc82c4da59b4a095475a4fb1811a021c21384089bef3ec40b38fb1010e022c0b28d769bbf12c40bf481d811a022c2a0881c8ed310cc22247018e02043c08687688e031c040888714909f16347d944a78f821e7c6ef90670e56051c430883b1fce0abc046808902260b0c31886391eda1a447eb884f086e2224253833f1bed3ea62c6812b021e11747d48444a0cf0c4480250498866044481bc445204f0b0c80bc63b0d254016043802b003a02247fb4ddf810e00ac00e80891bbe1cac1888ff7823e05e27e2c087011609da6efcddf1f8a058c043802b003a022c044831102321dfc0868d711bea09646fc4fc582c6021c015801d01160224111831102321dfc0868d711bf609546fc4ddf8ea6021c0458fc50ea60cac043808b044609da6cacd9505ba377c0b48d8a9fcf0c443bf4fc5852a09d27b0c32f1ec137de25a8fc09b2b021c0448df702d236527b2c32b1ec93ec6043808b0112365c0b48df89f5701ec2a087229ecb021c0458f649f233cec398481d80f620727b2c29504ed3d860f682789ebb021c0448d9b83ae366a7adcfab0ddd3d2e17285c30dc13ade2bb8eb69e77023404585411e753d2625c84929e8b0234044906c9e7701ec3ca4f09805603040994f078d6a1bba3f0c32b0fc13c0e2d583689b3737f40b48d9a83af05940b38d7c83ab07540eb85709e03387c19980a89dfb12ac3a74ef7810a105c33c4199850e06648114ef18b0616c2775c2651d1b072412743ab81de063c0329077204617ac00c904107560822028c0511f1537c661a8541138d206e6f887ed0716206a6f8c38d070e2002174c3eb07d235fa170c2e10aa60ba26dcc48d07b1317612a8c5c9a5b016c08f4c5d812641a48394883a016175c04a487f811603122e4c0190b91091e13e81bf04a6091a438cdf108ce37aa434c2b306620b5242ec6350cb9212e19f8fe6906b12cc0528182903f0fa427048098862416c222868f0ddd1f8614a83688f7307b416947778af641923a7c4370941048e07b8158823b048c00f811c8e4f20d43a7872718ba21fc040807f0eee21a423d884b021e10c40b58fb108891dde6dc874f8e9e217440f8869106a220c25c80850102125435086990d1e317443f87b90fc210cc73884431d1a212c2c7880902220e2c3bb8871062634b2746c8830b0a04f422e481f98ba21fc3a7885d0f721f8419688830102021423d884b106a161426086551ce21a8c08886f10eee16cc189833706c51ee662e887f1106020404281b510d211ec42588350b0a130432a86a30de216cc19d87b88e9f3a34199874f18ba21fc2a0854310e2207c1f18d5504cf099c03d4e8d895a317443f8e798ae616b21bdc37b07713926052827a874307c46aa4397872e008c1d04e1f81c202aa6b3c375073135562978cc6991b0f8c0dd4c5d91063174636c6d71f95317634f8e1f10e2220c04080850a7e207c62e8d67095639e44344c5d8c8e387c43885410e9e323429f881f0d3e3924042807f1aaa217474688350b5a15dc6368c5d0eee029408987269c830cec1924e1f906a387c720881f070e2022720ce1f070a021472086d70d3e020441a865510ba13c47cf85450a19387e72086d7010220d434686470106387c2214ee98b2611e2768c59305f93b3615183669d8b12d42d74ebb85520cf41724eb7865216b2757c2b305ad3aa632486351f293a8e25a84a09d1b14fc7464ea18d1e1922746c3e3103d39260848e4910693a2625583e3093d39f635884e09cf713d401b4e7990ba125625c84949ce3020404286551cb710cc726cfc50d41392604080831c821b5c323868d088a387e2ac8e1e9c833f2c4414e378d621acc34686d9088a15442cd44f389ea13cc01b4e2f888a04240c14e278aea16b2646c08101060cbc6464e1f864e1ee2708c42709d5382e36c8f689bdb044c0b54d55810202146aa4d67810202142548d669b7306bc3934d6790ba355632a88349a5b14bc2d24d21a07a17f2663c4f10a1d32363dc877719130aac19346d3852a0d82336c6490cd71b642cd46558866125a329c0670cda40847fd9023001e080a312c5ab080d17e625584a48bbb0dcc1db4347863a0d1a26ad0310cd113261d7848ba13e01da1a1c28106ae179432a834285f312c40c142f3833603f40ac4103820605620ddc4370952132c24f4125819e01141f88096807300e40928ecd204e34b40a181411dee384472680f520fa3c1c83d8efd050e034474681870102019c64682eb1e06106433c85c7037601dc01e82f283770f1c0dd42f384463aba0ddc2311e11049609280d100723b4409282f3007206ec17c848b1a7e40dc092448b818e08bc0658cc700aa405c1178c53210a322405342f9838217e411780c71f16013483c41bb824a00e4824822f01b23592092c2f3007206ec09282f90a923a8217cce970286380c0a08e4120f63a6c0c580f520fa3a8c14181c100ce020c20984df0bca178c7fd90810c3a092c2dc82db067e04dc22684c8824b00e417981bb0a9204920d3c4f90c49049614180670106) (ReplayFast.packedGroup 6 0x1b0e04086c29c8f05047234d8f80e201b403081411b1e393c30b8e4aa1a701c40368e728c3f187c2d750d18c660b1a867c06d1bd705046f54e078456381a866c2311c2d432e0a08e569f3b3e742ce50c987823caa6edc0290036376a863c175014d048e0618122a18b3bd412a8f0c9b3f05a40b28d9ea18716742e08f9aa18304a42424e69828239a285fc57b0b5d42f6052840ca17706f442250b986763f7a85bc129090d42ce1b883d8a163030c0128f72a15f05c40ac435b81860d6c1a850ab859a0cb418c50a98c660b023d6c7ad0b393c867908cb702ce332a790c16902ca32ea2f6ce811a7904a629a81290bda3d74012801b1e423cd409e908b023e0c54038806b1a7a0f0c6a2508b80e201ac67183c319b5421618790808993005c00384c89e6b01c4036806b19f60f0c6794f2180e201b41e783c51cef050473b4e2b89563ada3efc0710fbe0f141e58e2a8fbf01c40358cdb077a33623e9c06d00d61f4a094c5350fbd049e094812720053a061e283cb1e4d397e2e3866707591f7e3ef830d8b220c342d247df9cbe0c5c2f6806b0b4a1f7c79a83c5078635b272fc78b1d0201b439a83170fbe397a740c12b0fee163c39a4e518222112a438c2a91ca11f7e061858f09b117b6036806b1d0242142f687250fa7194466a806d00d61dd609e8cee8e4b009400d811b0662047a328c141028637922f6c0c31d02136484285a3017a422c790842d0bda0c5c03688711eb917b6845807100de01ac2f68ce3199e336c28c87df00da01ac664806f199e030c012802706aa0cac196835b049e056466b8cd119960b7432845ed8bda0ca419686fc8bdb15cc392412d841217b4096472580e201bc036806b0fa604f4088810f19d233cc67d85190eea375c3924f218b4601b403583171e42429e67b813d19bd422e012801b059a047a842c0c309ae15cc84585a3210a0c5c7da802900360e64790807100d635ac6af8d57077e3d72842c0bd2109422e2b980bd18ba42167da842c9d0311fc2c78fcf00d615cc05e80250036168c7408d69211642142164e81862e0504038806d1d0239d41e38f5ca11701b40358cf9027a3382842c11b1bae047a79ac0711e69420e2d9861f8c3e1bc2840c5910b4941fe19e8fc120f30d6432f86f2906b0ccc41a5067855204447a250378c660b0a6f0c07100de01b40a081431bc23ec66f585191be521c60a081431be60f1c4384f918282050c6f74f45858618d435947df90ce06d43ef4f219e8a3c847aec7fd036a1f1a7a2c06d1cff050473f4f2180e201b41e38e73828239ca6ebc3311eed20b625685ac8fa720b40da87d29ba301c4036806b1cb2050469e4d9580de01b415982fe98bb01b403588599cba05046a0485582223f5a422c27f0d9116f62de82029087066c84c45fb883e3c8434245d787fa09161ba83e482970c7412a8245029600140098842848b17ec80590810bae0914003809282a312340a8484384fa3172417c18f01de04b2413c43907070e0c2b8481d85060822091c16d02451d960a283228e231c44086811112251c46459810f14691bf63b286fd02221c423b2c10f021a1d9240cc57d0b2d20562c985708fff15442a990368ff312c427547b7886e127c1bd84788e6b0c5c2d2472387c6102a38cc50f0a1a017c6b3471589721242386c333014a09da37dcd191daa0f0476b44ed894e021c045829503da09d2253c4a70f6e1cd2253cf910df613b42538ddf1e121fe423d8719011a00bc00e808b00f61c8c38a870d073a04ac1c58e568ff3419c6ef88148f2b023404590b08e8b043c7eb44ed8df6377c7c884ed0ea61cac7d5808d0116208c048807b10ee208c0608087005e007441d839f06a622241c6833f1ba11bee27686fb0e831d4c046808b00f61cee2a088768e73097c6d946fb894e02ec043802f003a1fe437d87450b1e3d142d28f5d085a0e6439c882f0ffe216440c8433070e110c6e3868b0d3a12441f58f2a8e73129c3a286fb005e00742c785a51eba0e6405d842d065a15cc3a087391f62207439d47398f2a1ce23a0c7950e811d1683c86fb065a15cc3a287959eee1d1a37dc8270f2a1bea413d0671f22205678480c10056007408d83531b291fe683c80bb011a021c017801d011212d44218f45094641fc3a288450e32209c2558399085a20543fc8091070e10746eb4843894e41e47e7858f1086211425c8854a0ff023404484ad094541e6226847e9ebb12cc7ae5067805a08327aec08d010e00bc00e852f1eb93d1625380c11e8a16ac1a983629f6310741c38f2a9f5712bc7d845df8bbe1a442214f3b896610223cac08d01163eaa3a3c543103913b627687311e7616042cd86d51eda150443d87950b611cc6046808b00f513b63988741055e1604046808b0b361b5c3a6873b0e8e1b2c276853c8e8f0234044842f086617e43a347ad8dae18cc7ca472f8e9a1cea253c317094e1eb48338f650e5e1cc2839c1111bed1cbe188900506221cbc15790530df53d761ce840a8e9b0234045874c9bef4134161474d8a7e01ec3a64d959bee3d7418e8d94a0d30cac7e250678f5a3d9439a4dfb8552043416147ad862e129c6fd87ad0f0d377e19680870112377a3dbc08d0116150403d87b68f5b0c443d65053821a414c16147ad8eb20aa47b486d70c660b0c08887ac9bf70c44802808d0116)) (q (ReplayFast.packedGroup 6 0xef46a0451b80ea14741d585a30386121a1d5c07100d60eac6a98d5f0792358a1d5c5e51ab60ef46b541c38a3a01d4038806b038634f469d8453077a15146a041c38a3a01d4038806b0756146c0e186b919b5070e03a851d0386146e012801b09d212c408d851a8c2f01b40358cf1077a33da2f2c3c321b1070e03a851d075600542f281c30b59146e03587df19bd0eae0358025003615dc08f8c3e838701b40358061004e0eac0e18cf1199233ec1668dd10b4608ac6ac816302ea42ac6738231049e32e416d804b19da185c67543ab80d60efc39e41c380d6070c115851a8387115c25a85ab09d6106405e801b0d9a0eac1188f0107f21d0c0e182cd02ea37420e1c18d00d601840e18cd319ba035c04290188e8701ac013825119c23334669824f04a63342366c06b0a371c9467143ab875608c4035802719a634cc6878cc11ab21b34127851a875701ac06b827f0e920eac39ec72519b10eae061806b00c200941b686cd06660cbc6e88159199a32dc66581bd009601fc09383aa8d9b1d0c3b685110e7a0e2c3a545e58a3a01d4038806f00d6347c6678d1d077a348c274872500d601bc62285ac8a3b01c4037806d0a3a391c2f2803f079a1474038806d0d9a35a46b68d8e9ba3009400d81189b1f050472c4d6d80e201b473b84e900e201b46f585a3004a006c013884d0b5a0b346ac811919c208c40b190ab049e0b6c6c74d698bca0f3428e8dd100e201b46778e768d9b17941e5851d21a5025e12f80968bcb01c403a851d00da39a228ec5e50d9a109c28e46cd878e0f0403a806d0d9a05047378cef8b46121a366c06d219514761e080750a3a01b4353c1411bd114761e283c100ea01b428e8e4a8bcb0f141e0807500da392a28ec84d017a10b427486b880eb00a400d80750731048e0a08df280eb435403a40f18d1a111a03ac51d00d603c400a806d00ea115c6648def078e15146f940758a3a00540788419024601bc03686a7078e33bc2a28def1c1a065c3668d8507fa38d41b882311c2e021413f80d300c2408c03a90210bca0ed400981ff0bd51b362a283e7219a032401d806f1c1a01843668e0699df1a9c1f384191c760fd471c837119de37841da4cef8cd21ade33d83da8d4f01ac1f3841900de01b40308cdf1992333c1fa8cdd06e2151467185190d6e19a433d83d9091212348588cca8a3b03c41e28123078601ac00a806d1992115c1f384190a3a01ac67181c300da33240cb806101b2108c34086a71dee19e42638cdd00fe12242eb8cb68a3b137c00a40f18a3a03c262ec5c10b391db6038806d0ad6159423c412388b20e1400a80710052006c6b48c5d07320e741fa8cef1c3a048c03580711e6212d40378e95094612344148531047a076c0fa844b0eda3446349863b058d33be62e8d6900d600546b68cd500d600a400d839907ea34fc1f3845919de35146ed854b21ae3442677c37100d601b4677806f1a32106403085190d6e19a433d83d9091a3404091c1230b5935b6014801b073243541e38c5d0052006c1cc840107ce0054037806d00c237947048d7b1c46065c01d80c91bb63814366854b1c25317662e8dd100d60f146b64d6980e2375c6b4851d1c39375e0358d6d8a3a33526b4c02900360e6425590b107f612cc1ff85ab002a12d4038806d004a0f141e38e211cba3ce474c8f3d0242115c2468ddb05a621046b0c56f0ad211e26acc02500360cbc19981189a4f07043644d0d85064072314c4af0731182e30586288d9b09fc0de825f0d99338605e801b218d1b363668097074e17548208202997b0d2c6a4487380861b323a4c06b004e09441278749197a094c65f48678b02404c7db474984aa097c686451b84b2349a22cc029003615d41ce4015a16e0054038806b0052006c22c874909ce35842a28d6d077e146a3a4c459002a01ac014801b0e92219c6b483bd0a37146c6ac4867802a42dc27186b9109b009400d8577023d1ec67ca87b08e9311640358071216e3584271801518a21ae222cd0b700e201b422c83cb078239cc038806d09ce050473a4459802a116485b46f7a09a3e5235cc7250b591476014801b0a3743541cc44598052009400d8459073a0e6408f811b0aea375a22cc07100da11641e28e6888b3392c27381411cd9114e6a283bf1a750d6e199874881e71b5c3198fb6802b0054078c06b00e2433c66d4015a1ba00541e283c701e238ec71e84e71bc2219a078c0150a8a0f1403681411bdd005600a80f108f604a2078c01500d63384226806b00de333c0368cc9187e335424384cb09c6139c66f818901b2422c20881c3216216b4665808101de1af42f58cd705b60d6a00ac06b19c24304035806f199e01b46648cd50312139c66f87df211610441e183bd01b2168c00a83a908a6116407881c301e601fc0428081196e3374665849b0bad070e035806f199e09fc1188cd281e301ac66a85a300de333c0de81c501e2333435c86d50a16141c2cb887281e7062436440f1838a070c2dd401580d601bc667806d1992018437b884d21be0a1c16e90230bd6408400a80f101e60ed428e851b0b2e16ec36a50df8c86214286ec4dd216d436e012801b0b5a3adc1968118a1b30efc6ab50d783b601bc0358236a1ab009400d811f0236393e2bb8dd68cef19dc36f45e584fe01842f28ffb024e0802725c1411cd5) (ReplayFast.packedGroup 6 0x166c36e86a90a3d4336154858b0b75432e152854ca18f296c2938a5e9cf7144c28783951cf543065a6854112f942f6298854c9c0b10c47028fb6a177077c800d0011ed142de8138854a1630a9406250af8b2214d418785a480af015c05750ab83be428e15482c087070e041c1508b8732144282ec28904e520662928818a09b044c70bc7ff1c2d02a613982770a9a07bc07080a8a08f044c3ff8de0a08b14c4286501d82263f367e68448a0070a642a647fd802a1ff2800c2a920b93fbe3828ded0f5534866f68d210e853fae0898e709fb73e5416182a914e537866f0859a9f733f6c2ce466b8af619aa7d7c32b1cf13ea600a880a9f4f00543e34f89828e322279cc19d069d39f634f8e7c9e6b05146444f318066008c08f4f15814a0ccc717859c9e1b20645304f018af63a5608890649ceb0a6413d4e6f8b0e0cf42d84e6d821239ae0a281809c5f12cc36b868d1c5d39a60898e469cb73ee41674e4b8676418c7d682ce9c8f3e547ed90629c770aa478a8fb69c733eec2d84e35833603f40ad4e178b36384e36b8e0d8c66381e3468ce49c0b405c2224def8dae1672683c5331a0d37ae72d8dda9bd327e419e89d09bc3434436b4ddb88661c526ebc43b0ae137062198dc10ca9374621987151b833ebc2214da5821e419268ec4311a3935b614d827a9ad332247dc90589ab30cec58e4d3387163e6a68ec57f1fd503ce0798f688cdb15ec3364d11867640fa687c0150ebd341e0f8851299f307c42874cf5867e40fa678c0150e1533be688844a99db00543f84ceb8a62143a14bc29704f533a683785b099cf14c42894ce59f9a1112670c57b0b02278a2fdc0d50bf5052e140814a9097161c4254ccf83e64002664c191208933066e08da48333019c0cc4347850a0d1a391c0e50d811476043851c812f010c04b45e5878e17920a8c19302a10d162558722819f033c1a24cbf88623ea235fc0d90d7d32e606b90a2880b103c202435b833e0d6a28dc0410a35310625990bc908703f44214c3f867a3f02422c0e11e011d362a1874c903b015c0fd48098f6a1d0e040808319111cf623385dc8b833e9c16145bd8b823daa264c4c90b791c760d284d68cfb070440e46298b1215fc2c28c3a8c2f2e4408988fc8bab044c404455b98020e345f1451d80d60374062449d837a0a1c1004459809e3e2222ac57b1fde16ba227c5dd1e1910161b783e907b10e3e082849d1ee5012e02583c90a060e3a1adc49b09ad0ac607e9046838f12c47bc41c5838e08320e1c059014d01860298f8a802b00540a180610c52070c05e802900360714216839919bd071600a862900da01ac1588cb902d201040e28061038604241f3851b0ba219841ad874319ee10141ff83f719e233d41b6841507b51016035806d188216b21adc4b303050ac6035862900da31040e2806103860ac466f84050b590ac6035806d188202f421684030b59071631481c300da01ac0e2838507820efc30b854519f50716030806d00d618a40e18015017a050c67881c519ee10b466083e707ea32e467a8041082a0dc428d85d10cc20f6a0e2c06b0c5201b40378ce91992070c00a84111e6a147406c822b19ce011c0de823119da09fc0e28cb90e7a333c672833302ca1c720e2c51d002a05a412f835b0e85018600a814308b2139c036806b0c52070c00a8c4119f2063435c81c5197e018465c41c5883201b403580bd00363304780873d19e20f9c1fc8ce506da33d40768165091a0f6433e814c80c301b4035862908b2070c66484e719f2063420c84dd002a010406581690baa33ec035862900da01bc67481c30a3210640308ce721761524676406180d618a4036806f19d2070c28c8419199201841118ced0d9a09fc4228455089e178c36382b1038a156c30385c303720d5c17245d580d601b40378ce900c208c4676827f20ee40c461f822b19cd116631481c319be116422980150b5a1754199832f0df917563148ce10386337c22c845300da01ac67b8cc91e6a00541188ced00de33a41158ce7037a16b402380db04fe1044014801b199e32e412f839907ce0e7404b84fb0baa18340f24ccf999e02f4036806b00c2006c39e80ab19ca0ff40768cf506e2061c8014ccf80da01ac013808300fe33ac6678cb899c3070c036801502120f147c84cdf80da185c1e083c51cd533762b9848699a715842ae847899a310cc22145c58b8a16ba667c26b049d333630882008edb08c43b64ccb8936056a65fc08100fe020c061806b004a009c6658cbb197e093c19981589997020404280bd00d6006c39e8f0107f2341a660c4591981332600a81090fa5330605e801b080210b478084530b591016014801b080a0e6261fc25f01251f7e3ef83cb079a3d7a3efcf4f079e3d4a3b6c2230a1d1d2e1e68ca8838700540a181c28a3b137428e4749895610223a1c51d0e391cf60618025215d1ae627485ac8c5304f400a451d89be42da28dc16901960252229c029003618a20e1c06b00e200540368075827a33ca00ac0bd00e201ac00a80750a3a070c28d842d08a61ae486a8cda8d7301bc036806b083233bc35c8d1d19e2356c0cb84570d9a152469946cd8a3209fc06b8653076a004400b88448d7333bc05e842d00d60efc86a8ce288a7146c28e807500e201ac69e854508a5146e28e807500e201ac28d8d3d1a76)))) (q (q (ReplayFast.packedGroup 6 0x1cc05c823e88a3160c27791d90652235c45882ab067e41643188f6d0c7a16ec2db845105c9476e82c88b0a3ab0cac14a91d51256476449788191259476618b8368a3a70c5c8e951d5852a0cac0f8827323aa24bc83191d78a46331a8eac3170a66474e18680b904713f4e1828fd2a11f0c14814505586560a741b24f5d80be465a7adc5871eb63f02443c063211d21f6072806b1d05214620a83710759210607284e70859009e037806b0036009c1518237047e14c40fd483d81a601da3cdc3390f791d9615787648903120400a8f5c8dfb164c42844818dfa1e6c2ca8480906f044c7db4829855246fa3dec2ab06451ec60a2904a896f1ff425b84bb097221023cdc6fd0ffa00547d481290ef71fdc25d880e8dfb164c2c786fd0ef621f23c7c11308951dee3bd883702221e6c44387bd1f2a0cfc3188f6d1de11bf668785930dfa43543c746fd8af21ff42cd86d70c661bf419691d30f621b5c346882921ea20f2414c4b920a91ec62bc859b0dae18cc41481110f61474e196855d10591bf637e8fb6a3a30aac2dd45c98b9201da8e7c2af06720b8a8e6c56d0605472e0d28352868f06441a35135865244d228ec1a50a39025e06680969df712a477d4155895a0552093c065024d0d0e0c58342a04f21541559026a39305041ea51c78666455a3dcc32f0f7147160898f94a3870cbc2d6439980ba0e628e0c2ab237f04346fb51b989723f026b6c09b1ad946d619980a503e239d28bdd1b50a62121c21391b90a9a0a248bd8fa71f52005440787a70af60cec83c517b8a6246d42438483084e15341528fab096645ec06251bd810e02342054dd7a2f2375a8ddc39521e146e625991b78aea3e828dac531235a46ce0f88cc6a36303740554ffd865a3ff20a5c0cd02950bf62b6856505f946be10581d8a35b14c475551ab803600a41cc4eab89e21c6475550ff8c6643fa8d4c18302fe03dc69651a780ba047a8c6d18d16f102f605e842ca287467c26b44398b2610e2314c6292285422e5198cd1148d38e619d8e3920b13bee265874e9d7f3afc6e782591df51dd6328877519a93bbe66889809ddb094c1ac4ead84a60b3a755d18921151ce677687391d5533066608eef1b6a097c7565197811a465a8d2c33d0676254a8d1c33b0645451e19c89e282ab05548a351a1a14a128a8cfc0bf0859467619b8642a337066c09a40cf808a033a8ccc19b01fa04ca7b9c19d1ee5465e1ba8036a11713c48bf8021006a422a1c0c38107c945962d98fc122c9465605f84daa3270cdc768519182620bfa8c7c5871d75463659283391595462e7dd9058a31313c429e81c922fd2056159881482a7054c250515f885a15327a5c57b1e963f2a436d15f10d9461e19d8a66a30b2d4419d8b04a30704042b8518188c211a40e54dd78b26375a8bfc24f0a79045608a8036a2fb0ad415b8036a2f30ae48bc46eb80b21baa8a9c43722a545ee26784eaa2f30aec01b4f718af63dc22e2c57b0b8921b656e833f1515218e19d85b320de0c9225bc86d10c612dc42851778b2610ec15d8570a2eb10d4260845aa2df16c48b785aea2e712c42d65171896a11528b7ce6f067629c425c8a6ea2db2c1c82c8a3aa2d7029479d51698ade0bea8b3c33b19d20c92536c33b067a29b28b2c583158d458e19d8320a2c32b4419f8a7ea2bf0cf419d8a76a2bb2ac45838f6716a5456e0988ee8a2b32d9425c8b6aa2af12c473c40fb81f203ec2b8515585760bea8a9c4ad093d454682c833b1cb5452e278914b19f1453e75a9062a29b3eec2d7514b866607c42a38272999307046645149813605fa8a3c43f09414516267813108f1450e2be8c16a283273c19f89e4a27f12c40e6513d965604ac53d513b938e077c52f4f05881e3c122fdc3e90bf544e611f805104713e8e2608fa2a26f43b42cb513586223ff2899c4b50ff144c689082d2a25f0cf41ac512d886610c45aa4fa3886a3e8a895c38d225541862c290610b5d44ae1c58b8696ff0e341c58b7ea253141466851278a7e266a511c53f1445449629f89a4a2470a9c1b45061a0c2117282ac6d51eda3f7c19b90548cd7416c33586eea24307a40f98036a23f0aa42c386b4a23b19842e8511ba02e112230dc61b05852e061c6838b170118762f1861d098d446615481110585445e0a2817ca22b3eec85149d78b0a161c4eb50eb897243aa885c38b19a1439e0108031023d3f0e8858fc2a0eb10d425b90e720e9409e0889026a2270aa482450e58222434a7b8cf710b353d8e8728f629cfb39f42484439887215c2888c3150b49443e2d2910d8b1e11fa7dfcfbf19a1442e35091098d1e33427d2c435096e3e92883c4b508f144162568e78a207160c5ce51018a661cd285bc111216d43fe08882c6a1fb12cc73c50fb870e3e6a87cc6dd0d52148287bc41b096a138287ac1110ed143ce010803507313d262198f48a1e314c40fb8512a1df0aa42c082e2a1db15ec2c0857d159128f651e8a4f096e291251ec4bb097228f2786d0631e1943ae25d8b54a0f341e42d850e9898242fa873c6a10d323e92872c6990d4121c60ef88709f733ee416345c181220aa408685c102d5438e02e839a89eb13d40f5850ea1c3015420650df8a6a0c5c15182388b7f16fc2cc50dd8222111286cc38b0885435e02f839ca1ab044470b50d3a04e112a867c3a90a52) (q (ReplayFast.packedGroup 6 0x304016820d09da0d2c01c87c10f4a1eec18a87c50f0e47f201cc0c909da00e409087e8807300b410680c91e1200e4060835506960e7c090879f067214b43f185c88a5b03240fa880c8243148c090439f8192148c4408121862a1e52064c039019214b4090839f0fd20c2c039801d005a148c15187cb048114b601c80c9073e3d943f4439f807203241cf82991f8a0ccc0d6872a873f1cc401c80c90e761d4a0ebc03b0a5a47dc32b85ce824300e4064812105321d02090c0390192129c430877f0f3e1fa406080870056007404587c106960ce41cf82750666076c395903f0242075a1cfc339011a007404587531fe60e7a430c0390192129c3f4879f018200740168fc50ea61f041a58339073e1f2e39881fa8e0f050472a4651827e3862064c0c1005642bc09986510a461c1c00e834b200a0464380808d010e01f404488771ae2380c6fe8e01019200ec142818b078e1054443478786760cf43c34651810e00ac00e80891fee1942383c30d094d19460a1801d0056046404380890e0e145c2918651078e06b43e54707803a00ac08c85230ca221843834651818200ac186831702661942430c0c100562224099834b10c12226045830f1046383c18e8e1890c321dc18e886090ef022c0a08de290c305046f3483b9fce37d2411c0c1069d1f8e28c81411cc51726031808d010e01f404580891d963a1c6d78ee51c8a3b8c75381bf019200ec07783c706e217223ccd0c51b91145e6cf91f080731cc401c451588c211fa1cfc0870116330201cc039003a02ec7c5431f9ae6140c6bf403980720c7c8578880863f00e465e85170a2a1e64857831f1eca15043a9431f91121f04060808d005e00740458089069e1fa419d8d291a96340c778831f0dda489c365856b091e21844ce883b073e208c1c68d468f3342bc43b4039997a33f428c88850f3200b410680c1011a021c03e808b011200e420a8353094e1f8c19e8cc31a0634a40c380cb0506349a67ec02d041a030404580891a2e33f41a98d1b094e0c743d28787067a1f12913c08d011614f2912c44d02691b4e19586d2a44740f43de4cbd818200ac65e880d24460c54187813319e600ac00e813d023e336a406c8770a4e2032911c5230f2b1e542d24cbd91020304015802d215e08343cc8d1f1a7a0c5c0998cf305ba32f2910c03500660af290fc0211f154786019843d0bf2478424f42ad865e07b4139410b855a042c16151f38b0a04ac19e835923e61972854cc57215232d2640c3c51901487625a8e88894f3d94253521b8ae6120a854c3c51965155e35d90a90aae141a64ac0d501a63252102c1bd0409404e2c090132145486629f8b7aa42f0f44498521584fe080a909c22b18950ff61fe839ea42324bc0898bf68dcf15d4373520f8a7e2e1a906c917022222da905c53f17c5482629f8908a40f15cc2bb92058222297a901cedf1cc20b74792505d86723d9c1ac824320b91b8e15586e2a363119c1474dd79bae00da305c31904710e0621b8380851b018c032806919e5078e069827d037e00f4129828d0c16078a0dcc4df0371174e1ab82810ba542fe25c90be809b01348d84f97867e0abc19040cd84be03347cb4e1f87f2015470f5201860e40a2844c427211147fe2d485a702f947f678f85191da545a62b39168a3f714641d751f996ee2b6c19f8a88a3ef032403b51f59ece0ce47e351f38c821a64172855908bd36760b281691b3947c68f88d809bff059c6ff51f182ce38028f7c33f1b3547b643b875303be1dfa8f5d01b0dd547a60dc86070c59455e1969156a3cf03bc0a651e5865a05fa766c30b1d9938f671e84571c6538960ea824e99af335c71283c71c51477600f91dca3c70abc19151e1833e056209cc1a30271477e04180811b2d4776019839aa3b7038c2a64377806a00cc15e8376a3ab04f46bd502f918e22c4498902f11ad466e07e919aa3a7013c08f508f827204dc05f9037803e3e2a1d7c653075e1b2600880170d9140be81b902f0c623db473788e8a06f0abc1618111122140be1aa83d09e0f3c1c5b681af11e13c1e0da81ad12613aee195829504e5268685a8236933f26044bd899d87c617e248ec0f5026d186e08890368b9b034c2e680768b7b16f47cd45798af224744d145798af20c5c4bd861b133211ec0da899c8c3715e47838945132e0c3c4ac81110b1a2694154831712f604ac30d8eba8af3265c29185a50b1e26644d0859112b215e42b28f07128a10c44c4812b0222149c1d4899f08be143434b838501e13c1e291891d13463bd44cf89a10a4e262277ac31503ea40bc2874ebf821e112a48ec91d13410c2618485a4923b14a44c446759e0e16ca31bc50d22fe0fd475544c38986178a228c329211d0f4646b8451125623a41e886d70c66113c0ed81f523b5114647483d10dae18cc89a88b10c6e076c228463787a21b5c2a08899226a22c419582a30c8e09cc12187e10616231c31b833f11ad18de16788d688a3416446b43d187a2148c29a9063125d0f461e8844f12560a8c8ea845111f6149c49644519132418c497831723a609048068ebe889f14c466343d1a3aa24b41e8892f20c614a447d43d1854624b40ed8899062e14d485785a50a9a231c2b2858f08362474228892b03ea143445883850dd63e0415488fb05820ea431b844f1b9219d412a83d11dea) (ReplayFast.packedGroup 6 0x2c3455a833916bd09be2d5844683af163c2b38f9309b2467c0cf899c815702ac2a684b50052075c787828d08f6138c73c837906be09bc84283fa84df2e6c2a0853f131a2df41378f8687f712d42d786ef0d321bb41fd87f315223e8c3928b8c87f71a34218906102562a6442a854113a20cbc4ab4379972e2ef45d08589210a2a7c218812b197e1174481869706621a3442a8a1c851b0a3423f435f8b0a440a189c5410a7e2622146c1d71e1e02ac2a68289096a163c1bc828d0b4a15341898bb306be43f40d7890286bf0d7c22943138b4a15341fd8313175e2e8c2c184330b5e1bb4346869f088a124408783d7090223ea189c3130a99120631290fc8627169418985af0b06161c54d830d036a2cca189c6ed0d1a06bc0da8313165a237c87a8e4f13f10c4e1af831321fa23e487a88a887f72e3c0d788f5036a43f41af8b28851b16942f285a5051a0fec2408b89071a2ee2240c481174a2e0c5da85830b5e1bb4378869f0d56207c6ed448196fe0e345c285830b5e1bb434690f5141a06d41898b2687f72e045d6428d8b4a0a342eb84d30b5d0de60eb8f0f01563e7c1bc88050a7e1fba1bcc4d109021532184d1cd0ae615c415c917e83af153401483fb096e15341fd8385015612d40eb847b0e6e0de418444479d6e0cb408e4309972e2eac5de8ba1086633442c4868b0d2a11740958a9f0b220c2450e902715e10de614485ef06f216bc376868d19a22e642189061027a111a2f7cb9317162e342c484350b5e4184379812b0cbe2a441868b2920e22b8a0ebc54d070a02ac14484b503ae3e4c2d284d30bae16bc14685e5971e06d418b8b288baf2ecc0da8317166d134e1bc8bb3177a162c54f830d08a706d459b43798b06161c5c98ba71536334418686931666195c576428d8dda1a346688ba3089606d40888b2d0626284a0ebc4530a9a12ac23f83970b1e331c11185a48157153414680ab01c60182055c62101560de426983c3078e075c2d08d4083af188405585d7034a0de426983c7078635342a6828d033e34242f281d71a46146416e85730b4a421456485e91512369c271847e8bd30cec53a45e5889a075c6918519050e0b7441785ef0be23fec337867d041234bc00b853b076a10546b245d78a9a0a341fd8481805242c21bcc3790c4202ac24083c7078633da240c3790c4202ac24083c519f50de614683fb0052068c23583790189134e014854d0c4202ac14683fb09020f142698d51054a3a0a269c621015612041e2854d09a60b7469282171a89134e31080ab09020f146a280290a9a1884055828d07f612041e2818901b210441528217018a34940cf8d0b050e020435e83a90d8d1206014828d07f635ac86580c5034639fa1bcd1950e6e1362146c62101560a342f283791eae0f046b54379878a0ef46ad428d8a9a1884055822f051a3cf41de8f2e851b0efc1e18f2a815702ac014854d051a358c3ef83fb06f242c21fdc01d005e1cc41ce437981560a346b181a31ced0a36055854d045e3cda055c54d0156038c7c5822f00a63c9c1e48f32815700a42a6803906f2357c1e480d91aa60fec73c87190902137423d919509b6075c74181850346067c68f8d49051a33cc6828287010202ac69e8223205a331c69583970a761022055c26f0bae01640558d5d07ce3c12240c0d909ae134c38e81a3033e11346a48cf31a0a075c0778d1f09020b74207882f1aba17a429d85d7200e34ac66281671d251c6638c87378a9a00a4392c4cd21611c662a68d5f00520fec22984b7833e42c2229c45307c614dc24cc719072d114e836847e87f7036427183fb03ae357468f840f08a6120626b84d30e3a068c0cf844d1a9233cc35e8d0486f315342b987df079e0de42d684e30902135c0d18e7289030fec229c4ab072e331c775807a87f70fec24c824486f30f3c3ef85ab08a60e5c25b839d06f20dd420480350a7a09ac24044b780ba050c7184481873a0de41ba917e88a7153466382231e65075e1078cc7210a083405ec021006a0e72014c015017a00a423d80c300e201bc40381d71cf2114c25484af1e1e136c24087f083af01b403587250eea02f40eb854d101e16ac14485731b4e1f1c83f90850f15075e01484e7002a075c27480288903206c7ac8ee70a323d420ebc029084e1fb405e801b0b2a39e44228481101e1f1c061806b069e1e9c19d8d4f1baa3d3429f81d68903203c0618573061a0734196878b0f4e0d4c39b870b067e02446ea40bd8052005405e842723561fb4787841d8a7e200205ec02908f6005405e84a9075712d427540bd901e1fdc26087fa805301c4014801b0ffa04a439d858f090212dc3bd80bd1dea0e6c1d587df083a115c66f441d9092204c20e88470712149c7ab473b825212d43fe807100da0054407877b097211e421b87fa896f04a425a85670b1e3a2425b46578cbe41c22e4c433021e1112296cf691f5a3d9a01cc6570072021c0458f610a5900e639885c900721dcc29287788e0316542434657807216547d584868b931cc415f808701120074015811f02f21c0401c85c90af6385c6f085011065172601c88850a4a21ea1a5c01d005a0d2a296c7470e9a15e2276c331073f15dc8b9434b853207ea064c0c1011a02248d04039807200bc1dc4039819200e418382b30f7242bc3a041218076427c8fb40398192))) (q (q (ReplayFast.packedGroup 6 0x85c6bd47c1a10e35e23ddcd7d0f7306843d2c1411add04ee0d0813a8413103c1b783da825b08746bd400d832a019416e800d204617ac820801304110036006800f02591e7e07f91828f2b3ffc03b4787828232da1aec35d06991dfe0a081331add1dee2098f828ef314643a9c5471b111d3603580e301891d060c582810cf11cee27384d88e6f35ec1788d6e8e4b068c09a47198cae362233ec4190cfa361a378c0d500ed1b9e6bc86b3845e35ea358c0db08491abe1788d7a8d430bb46bd46998a8a362233ec4150822360c6c2808d10f919ce1148d7a8ce311ac6c3466f830e46646b84657846a35ea307cea90f7917c61ab818b23d117be199809b030517a6152854d01ca09021bbc37b06ee0ee22f2c907035a2d022ebc53f145916d62a091248acf159c1ea42ad85320ab22b3c5410e21154e6ac8b708a2b2d3419d8b0289c71244271854109c914068fc8b2306722b22272cac516e60ce458f44e38a82134e2698a87067e2b62269c33d067629ca25bd1f9067a17a2248c49112aa25a419f8986892346944b3833912ed120606d8e6488a70714120444790da4632216cf6915891086542833f15ad0ffe5a888ef022628221fec53f13450fde23b857087ab0f5444a811111150f56086810f128d054e256815286ef0dfc29e434581b60c02184c0d706010af6237813f827e31d2137c0590aea0dd41fe41d7869609e20bad06b084105b602c86e681c30dd41ce40ab922a044445a40298ae602ac01484e503ae169418a80ab0ae600a427281d708fe038415e8175210a076c0b6826f08ce169420d84b5023a08a47838377036a12da166c111021e22e20bac1a5210a0d42070c0ab0ae600a427281d7088e05d407080e5047503860558573005213942d6842d0956135c0cf81d7088e05d423f846108d61c74070827b07ee0c241ff8cc7057a05b413784670b4a106c25a849100e61c8c18a83451e0e114c1ea848109a60d5c16644d38a02138a240cd9b0c1e160c293908312550f567838cc706ee0b341ab8ec1077e3b0a1a2cf0708a60f5424082cd06ae0d121eac4e10d661abc3398f6d07aa16bc1c585830b0e2b0a229cf0708a6134c27086af1eda16bc2da85830b0e0d5c54444d3965e06b447d4491815615cc01484e503ae111c0ba823a81c30384201842c888f152405542bd815615cc01484e508fe0c342b984e50a920af4268835306c90af638e836482db421415e80ab005215cc272826f083612d40b68ab114762fe448c82a909c204347a2416d82da134a15ec0ab005215cc27281d7222109be2b984e5220a43f48a1416d89c21abc7b681b514fe45847e04029815612d422385a509ce05b48578735062a11fc23582bd005209bc269849109ff06d45a644d3969628cc555833d187e0aa47ad86ed0c66417a248c1b5169e12442938b2889230d348b083459c5204f4733426f96a606d45fc4029857a111c05584e70b4a11fc23583150e6a42bc0b6841b096a00a413742bd8156331c27884f503e218da137c26f057a0d1408881b514150d160888a56857b0af433886b109c230cc5d98527071647246f942bd8c661a34222844b0ab20e2c1618a1c84df30bc5628a5d20ce1382014c4470156139c2d2847f08c20c5439a90af02da16ac20d84b500523df4420822f216a08a478783e7068a102c1eb835b0a7605e413a826f057a1c4424881b5183512462198e4d09210af615e8433092239f435086a30d1e1bc46688e6f07162a5a15ec1790a8206b444b426f86ee138c137899f03be2802137c43309221a843478cd1071613fc53d911f13f100a622380ab09ce169423f83150e6a42bc2d5841b096a00a4137828901ce088c14c82bd198e134422982cd09021384358868d09a6138e5438b6322262812269c54107163bba240c9830a822da2166d07f036a1202137c4470156139c2d2847f08ce0c5439a90af04de05b425a85730476472c8c082cc896f12dc4588a1513b6043c19e8cd6896f044416387ff22990dde1bb8a03242e2cbc0878cef070a0e2c7878b6886ef138435886af0c663db42d785530b060b0450342cd83b616ac20d8377028a12dc199901b09a60b345428ad723de485a269c4d30de21aac2718d9b09c240ba271c4e108b912de2d5833502f247ac787881c86ef0ddc25b84e10d5e3db4269c5b51cde16bc19d858314e912de22e85b50dda191c25b904b0f7a276a25bcae913de044466b445d86760cf45384377859a2a145018cf515ad0b3627086af1eda16d42d7858323f10af626b80c9018909be22381758156139c28a857303a242bc106416da10a02ac22385a50e460b342b9816d00ba469c1bb80fb09e20e720b6cf0f088e169413782cd023a05d40b683330156139c23f8461021216ac2b984b70042007c02d82bd08ba15c225bcf0f088e169413782cd023a05d40b683330156139c23f8461021216ac2b9811f006203ec0fd845d88ba14dc852445d883612d48cf820d07ce102c11d83d70512114c22e84b7069a2da45a58a0316da2a144c18ad70716077c19f8ec0896f12dc6178ac1163626fc52b833910e112de83f8481957e15044af445d836a1384358863308ba3f6c502445d8a82267c4be8deb130d114e22981b5166215044bc445397662cbc83f8a96888f02ac27381d687f70cf48c3437995622c1c19c8b52851b) (ReplayFast.packedGroup 6 0x4b6102803d0f2904061e384c8816f00e405b404b8dce012c6c280e50cae362401c806b016f0034062404b825a195c6c48013001a012c6b780b7020242646c0410184fe10441e185190d621a1481090410dc9012e13f80d70cae36240c4804b1b0210441e191fa809735ec114804b1ae502de00984df00ef41f46c3406782821cda009c1011b02092c6b88013083210542088d871b063614273835a8027198c03b83431aea04046c080671ade0a0c0c4814105ee32dc00991d480ef198c0338d6f0312019c6b7812b00ee35f40808d8100ce35bc22683431aea02dc6c380250056003418f873b1d0605443bc91d5002603a203bc1011b02019c6b783431aea019414182dd063e408c2e5904102a214641d48d89093a01dc0a48d7282a30a0c1a186c71ae905261168cb6816f0094015800d0c5604046c080eb00ce35bc05b819708ae0a0c18f85ea816f02dc6ba80671ade065c0808d8105b61f146bc8d7b01ae08741088149196e35cc01e81508293087c10e8d89078e32da05bc149016e35e20a4c0671ade065c0808d8108ae052465b86cd05250bde32986c90769092e12580b780ce35bc015800d016d092e0338d6f068635d412582dd1afa0b6c0068352849735e40808d8100ce35bc1258d7d05ee19f43c342f79af2092c6be80d700ce35bc0c780810202360414180eb004a00ac00685eb089a115c6c38e830e7603a432b854c8497035c1a18d7500ce35bc0c78081020236040328283004a00ac006824b20ee1af417b867b089a115c6bb8d87018a14ec6c1837107ba12248ca424b820236040338d6f004a00ac006824a8687019c3e38d6e85ef019c6b7808100ca0c741a1424b88220dcc062412d825a35d20a8c283017235dc04188868293019c3d2410180660ee203bc077000e080207ec7c51ae9019e0158025001a031406381511afa0ebc6ba806701fa35c4040810101fe0a0c0198c5908ea360c17b83f70ae214e41a98d7705b604bc0e085b90c224104815867b2046092c0a4847285ef00340a882f71af911d629b82f70ae111ce1ee83b706e2360217bc2f706a505460158025001a031433180fd1ae20ebc6ba810101fe00cc1fb81510ce6360a0a8c03302a211cc6c0866301fa35c4040828303220ebc6ba806701fe04040158025001a03141fb85e70cfe0dc4033800d18b20f7424484750ae214e4316447588ea136a0a8c66301fa35c4040828303220ebc6ba8067006603fc080802b004a003406283f70bce19fc2f1900b01d631646c386a11b0612340a8831d1aee14e42b883dd06e2360423b83b68d4335c4339c0670a7618b66648d7687ef31643168d870832105c6c08d83076e14dc1fb462d801a31642398d810822361431684151b0518b621585370ae211d426c447388e60eda2f1c66301fa35c40c883af1aea019c04082830066178c3398d870c5a10442078d811b0611cc147462d8506198c0158025001a18b46c290a10f8119ce20c83b91b01198e012802b001a18ae06380c4875f1abc018820c853719ec1ee428380620a0c14d820c86e73614072878685370a0c3e28d7905021a82141cd7504fe35e4006802b050e35f401280c5050635dc018824f05360d3a177c00d05de0d4a174c6230d6106660c6877a816f1d343c3404b84fe035c0c4806707720dec310836b06e6360c6c38d7f1dee0ba411a866300963622009c519046a3622006c199016e004c6c2800d1b020f2c7c08d7e816f004c6c280b7081e360c2098d87001a46c46c040b78026361406c80b7033332dc0068d81017e1ee205bc00d1b0206140cc83b906f60dcc6c18d7f010a02da0ccc7cb033235d218fc083010a1f7c6bb40b7807e221a006c0131b0a00346b780d9033635c404081850f9635d403381a11afa0a1c0d18d87016e32dc1e2877a816f1f2c6ba8067002636140068d6f01b210440cd8d71010206140d08d7d050e408c8209021017e02dc7c582db00a6423c6bf844d040f0ef46ee400d8026361420887cb1aea019c0c280d9001a115c6c381a5033e35f46b8828705ba02048119041028232dc05bc7cb1aea02fc02883ae801b004c6c280d908221f2c6ba8067030a050465b800d1afa06746b88081016e081c811902107660f0c149c2931b11081e3e58d7504fe35e40a08206816f050465b87cb016e35d2149c23523a900360098d85082203640a08cb70f9635d4143800d016f146438c4013816e35e400982078d6632da05bc013196e035c3e58d7504fe081c6c48067030a02fc33987bb1efa3e2c18f85130046200c149862b0c4e410433c80b71efe3602149c0d70f9635d413f8cb9052635f40d6819d02f223f23ddc013196e3df41038013196e362405f8d7f077e36043dccf8b00463dfa1d7c49d1ae5081e0098657196d004e34c80d10fc61f2c6ba81850026360428c83c7075e066614387ba80271f2c6ba82071b0e1f8c0c28c5906f6360c04287b91afa066482080131ade11bc1db803305d635ea009c28705ba0804009909507751f8e1038d870832105c6c0837b1b05081e0d187a4816f02dc3e58d750a3210641038d87034606946b782dd1af91f7e29d8d828f971f2c0c2814101a235bc6bd81a10336068c10f8211042e35f46b88d871b1235cc6bc8281010200f46898d81078e106444346a18d4235f23e5c12d196d1f1e09687868f8b)) (q (ReplayFast.packedGroup 6 0x6cc4ed47e99146275423d811d0fd1204e366832b065e0ccc16f88151026206e0d688b8902b1b34195832f06660b7c19c834d023a205423d88b70fd228e240ac32f06661b3440a81ad116120560da86cd86560cbc19986cd114e2054504847b035e280a40ac32f06561b344e78a0b06660b7c409c587067e16ac374859b096a1b5c3a786470f611fa618c810f1c311b36195832f06660b7c21b85ab0d9a0cac19987e9151622f423d81af15091fa6195832f06660b7c406881308f62de443687e8902716ac406874f028a0cbc199832b05be3c1c19f858719d2412a406c4cb090e201629a80288fd30cac199832f07fe2a2c15585ab0e9e05147f691e28d9b1b3445e904d14fd1b362c0859b0dee1b5c36a86cd0c8e3db419f904b0fd23f0216fc5ab09ca0b7c56f8a650b0e279446682a9237e2b7423d81af15ad0b7e16f87df836a06b446b42df869a11ec18c82df139a29ac53b86198c32385a16fc2df035a229216fc11d055218646f28e1905be0cf43ef8b248ccf0ce41578667187d200e70c813d1ca90a1e4848b4303662f62142c287050a3b22400c1db1a211ff61c28194858b405c16247f386761ba23f7c19d0205139623582f30e9d134e26984e48fd3051475147e386761ef209dc1b5185903fe07f813a8fbf37dc4fb45e18bc212923e5c33f20b51f1e19f8fc087bf0f7c8f047c5865a35b20a5c19102951f0620a90b284130fa410442078822081a3ddc03b23ed18a62ca86288f4b01fc8ef4161833605823cbc5331de91e567ef91648aff15fc86747878aee2052314c57b0c511dfe2c9914488a7114c11f477b80b63f222f6c5ed1e651de62188e2e8ea70ce439b473b8836420a30fc41b0c3d1cde157884e8e33042488b4707833a057237ac10f1a391bc62578e108be3035c2f846e7872e0e7402c8f8e8dcb1c1c69c46cd96a6044c47844d1818a054e26881528d9714c48d946c98a6233e2363c05d07391af6183811c8d670aac16246af8a660c32350ce430282346234cc14723c519fe0b287688cfb0cfc4ba4283866e0a0a339c2af0d9519c621b8e888a9f153c2d8466f809615ac4ce46679eb61bb4319813d1f29198e19d905a8caf069c29e465388d6466a2f8c5f1197118b631681a50ca63f441968657011240ec89142a185420da232bc62d1fa20cb40c1862d109a436a329d1e5069d18b625684b10e3904e623581388c57043408888e28c33043408888d28beb14942be90388bd71bb42f1c6470d3e3f8a2f0c15902be067c24f45c780ba3cc41ce45b9811e095439c437d86fa0eda29cc0210062046a26dc031006a43cc73d839c899b285c264ca0d071a283a24ec05d1a6911de8ed8f8a815702ac087810d146d11d602c8d3488e70ce419f8b3687ef105c6dc43dd825a104472f43b5891621420adc0f702b50ece15190bc876329b454043af90da2b2a1b9c5430a7e26da1aecbd10a8626e21adc4cd02a50d0e01a824e863f011406581671106053217bc1ef1ce90bbe85182dd9f7639ba149c29d0a990a0e121832084c70ccc0be424b8afa15ec6134205865e07b49004203821e04444584201821e044445741c1811a01bc062400d801a37146d482531b7906560898fe10895064e255814882a3098c2fa82c0829315dc8e141018a7e2bda07ec53f162902de19f82af02563d2a05ac2a90c361b5c7b540778a8226fa025c3e30a79005e08e877480270cb41b2400d801a3bcc12c8eb8801b097c12a8eb08013036480f400786523f4a001c009001a03f405a80770006199c003800d01ce361405a844d009632dc1e284110ef20eca001c00d01fa171c003800d01ce361405a844d08de11ac6c08d870822063400182871af60bbc6be400d816a01dc6bc800d1aea09fc05a844d0026171c3339009016e04040a48203002e0ec2080c04b01d2001a05bc0130b8e35e40068d7504fe02d4226804b196e0f146c2814908d602dc6c340139af200346ba80b5089a19c413f8419031a000e00380c7009632dc03182f7029236141e28002801b004c00686af0265000e2f08003025902de20c8667000e031c0258cb700c60ed4008818d0cf102d6009800d026901de2378d8080cf00fc1e586f0800f00240038d810026003484c40078026003400380b500ed001e0038d85009632dc05b80d700ce35d413f814902021a6203bc009244a00240368151082a01dc6c14151800e361405b80671aea09fc06b82f70293146434c4077801a4042004cd6f00961e1a003c0b700ce35d413f804b196e035c00683c5082200246bb808b018a01b46b781890dea018c81188870bc24104003812b0401002600980091afa05240c48d6f1b8602246b8819300ed05260338d750382020c208804b196e0f1405b827f01ae018c009800d20461784820844d040204ac0a4400980ce35d40e080830822012c65b83c5016e09fc06b80630026003400490230bc24104226820105ba052609a8d6e801310440258cb7078a02dc0338d7504fe004c00681951ade052410086192012171c41e8009026a113484e4149832a35bc16d866e80cf012c65b8013001a019c3bf40b7816e35e2096c3c50de102de3a980fd016e00e400685191fea360205bc0b700da01bc6b78d75025a1e5c16e8d7d06ba35ea096c0b7009632dc0388d81078e01bc6ba80d105b604b46b982231af5) (ReplayFast.packedGroup 6 0x1bda077c4310bbd009e00d87e1226a009a061c4a90b5901b6077806c80e310441d6406d8912053200dcfa70fa6030c00d83150aee0cc400a848709623dd4713841d0fd9006e00a88070036202c68790d519d9009626587b68037030c687801500e201b4012801b0b461684842878b19da047c1549119022218c431c863d0d221da43fd891702561fdc23d84370251245e2c5807100da3ec417349158552161c19e8e6f0dda1bbc319864120be0b9247dc2a9216d23be19c8eed1ecd203e19982728dfb076c800435186663922061c0c31f4e1bf41a847d3835a33c237ec48719da1f4c0848fa9002a01c40368483089a1bf436b86470d1a1da43fd8efb099610dc0a287a71dd21fa43c546fd802a3da47e5878b0dfa36521a8c7d30212030c7d48d0f1c2e33b2061c0c30a6a4202061c53501860d447d3807100de00543c5880f067a23bc8fe88068253441c09448f989de43e2477c06f00da480a474ce250a79236629f8af491a725ac2a18ae081fb03f457b48cd806600942248ccf24011036259840c9077233441d44cd899a28d41c38a26919b05a40b28d928297059c0a54873947a21cc523478f84a6368a327c78f02260b12309c07f010a368221cc4391bad0e4673383571ca50d1e3348613072106460c88347063a193c803814e918f10d45a4443d887e10f401b48bb8a664212328c187031238fa26ac6511a71049610384d502491b6e04086da89272e145e2838b17b90fbe24983ef11b921ce52b84c1147d21a67cf90f71d11215675a859690833da43fecf6f1cdd1b36041807f1b6d1a4e3e0909b10a116ee25784270387153420480df03851126183886887fb0c447fe41c38812070c203424d849a2f7c2a189c2849b15041fe4203866624e419986cb126a023c490891708620cbc45b88db0556162427785bb0d1634cc48041d983b641620d4c24d09f246ba0cac4f903b1023e19981a90406023c0ca8449036a24ba224c1ad011d0b7e2c184b90b65065604781b505be06a4199808f10aa11244918beb161e2e8c0ca87fd183511263ef81ad1081023e42a81a905be0ccc19585ab0d262b5c5b088e9028e2d2c8e28113086618c431c869d0c061a4432a8ded08920f5c047838508161b32349c2df06560ccc42a869311ce2b545a4887316c6065459648738d260b7c195833304062d945a48ad511ce21543fec7fd1a0d1a4e349832b066606bc471469386560ccc42a90f50d2618ec0888f9510e522d680b8768914b051c3f448899402229c0a389e4820b057c71a810500660ee423c4887833e057243ec6490d1e1da243dc1b51245210648887e5822206aa101c84110f621543f282030f5a148c294852b065646cc5b74417882e1b5a420c8550fca0aac10181a9108206cc43e8e471fba15f4619487d90f614a410188550fca21040d98f950c761b840d48fcb1865210642a82030fca3e5431d86e110f606a419981b51082167243dc87b036a21f2442c8c10a7e2322441ca870a7e29f243ec32b066621ec0d788de90f706a41958b2f10aa1f94155820305be21ec441814710f9220e0d4833311f521f61258df690f7215410187e51f2a18c481e87e303522eca43bc097202a40923f2c32b03521f9456b83330fbd1f9619583330fca21ce0d788cc90e32b3c29f8ad88fcb0ccc0d481b30fc921b6468853f11b121861fd8af090ab21540d4832f065621840d68a0290c306bc42ac32f066606a4458832b10a920f6324838b2211080e430832f066606a441e8203065606d44fe4861907a0cbc19981a904060cac0878855836a229a101c2031465213629f8a0c909322cc29f88aa80f70f5c121807a907b0cac199883d0c55211e2958c5d21b1211625c87f2908314a4496483d836a06a41998111021a24423f2c1b511ad0b361668919021a28ea083c12f020d1e6e163861993ee23740898b068c0b044c0d5449387de22ea0f7c1e703de00da1f7c79b11e20cfc45e41a985be0ccc197847b03520fbc24986050c32249c41989170356236a30cc6b30c32234a359c33b1ee1181645788b7115a2294454857b0fe6166c25a86d70d1a33441c386f11155124e0d681a8882f1a343b443ef835206b4199832f11720cbc23d833305be24641f7892711aa092c10086f687df0fbc30c88da87df06ac86a883283573f843b441a988f60b7c199832f065606a40d588e311de435445341ab941606ac8268b52835711ec5bc41a986560cbc199883d04a206a450089fd1412043c3bb41a9907a21045b28b5110662b743f28147086617243458693035206ac34e903d0c0a18ec24b84930f7a37b4359841706820fbc4394841907a15ec08686f71c2e2b4241ec8e711c623bc78088a690674834087810d147120be19e833b1399207e8a389f6901b279482589ce8fd30ce48f1479b86760ce446546cd967e0e1c59742df901a0b7a0cac38b03290b7e16f85ab06661d3c17985930f6d199e0d98a04875f109c2a642df86660cbc19582df0d9a1fa433383390676232c1bc81131c2e0ebc54f8195070a0e2c68384d28ccf0cac1978333069a16ac272866708f60c6408e88028ccf0cac1998f070fd21b34195832f06660b7c2d581b50556204c33384b50e9e05143cd86490c6a19041618815827a463a409c1ad118d1fa6366832b065e0ccc16f834d1026278c451833b0fd2))))) (q (q (q (ReplayFast.packedGroup 6 0x30dc5da8bfb181e06ec7b586d70daa1a347b690fb11be2f720ddcbfb0dea24ca08ac0f10f3e00e42c984750b6e14a45dc8b910ebe15dc18382b308920cc44668109022a1ddc0dd8ba48ebf14a43af45b788ea164c078879f007230dc5fd857b12ee15dc18382b30662233484689890b6e307c0ddc827037525de86a8a5891bf15ec21391330b5d11d623a80f111be25dc29481ad11f925de23a80f111be06b449948df96de14a459840f18a5614945de857b17261e7c46f84b101e2248c50c48df8a5614945c988ff209a28641028b0c919f10c48e8479f8f3e233c2948bad036a233c294879f08ea2cc2467c79f08ea2dbc0da8c2a90bb150c5ee484b8a7e2f2a3fdc54113651e7e292852b08ea2ccc0da8bae88eb1c047668349054600e429184750a991b8e2948c3682a710dc0a944d9817e136223ac42b0189101e203847508111ad621386e7211101ae03581828cd710ac2a645eb8b2a120a2eac541130d057e07b815e81e304442cd8de11bee1b5c281855901e116de74a906514b2042422444a1a0b2217483843fd81ea0bfa162c43102260b1422240e1884e0d4402fd16b1882017c070438d83b60bba1adc33f237212e40a385ea86a702d45df8bb7153a2bbc33f835312020d6c5d88b95071a286c19f82af07fa2ea45df833f172a17545cf8437106e25dc3188f6d243a3f021c6c33f055e0ff45d482bf071a064c907435b977e2edc5778901172a1e7c1ad8ba909520cac2d685610cd6286c19f8587106e18c47b6903d2096051425084b50b6d0d6e1578587028e10cc825864906b61ad21a9c67f016a2a74577835317622efc5db87fb14361e7c14e8bbf067e25dc38683510486076c37147fb972a0abc19f83fd175212b449143fd8b0e12e4219867506b713bc5dd43538cfe02d45db87fb177e2bbc1fe8a1b153a0cfc1a9899314ea42ac0a286311df618f439b8b9e86a741540e3856106b60d4a3fdc0b5172a2bbc33f83fd14362ea40d580b50cfe0ff43f9c11114351c2e219911b1f2919fe05a867f176206d459a467f816a2cd433f81ad120119fe33f80b5177e2bbc1a68a9d176e0cfc2a08993063232640e3467f816a2edc335c53f0a822e1c4308992871b15041898e2b128504a619b9054816b19ac094870b016a04a433587f31f961b5c346863315d62b8c41b89e70a820e344b545c98cfe3d221c6c10f0b92112c573838d03262b823f9c8cf0e170cfc7b8466b825219ac05a870b15e11d962a089948e17240c5dc8581172e166c36b853f0c661a345c48837143a38ac5d584fd886613f2094c0b5153e2a6445f8a6715221c2c7e581290dae14fc2a08633151e255c8e287fa8e1722fc5488a671f961b5c29f85410c662a3c4ab91c5095e05244e8466b816a121c335858107f61c2c7e586d70daa191c31e8765055e412c1728841028a237c89e81471df62cb23b2cacd035a233a385c903035a2cda335c3fb153e2a6445f8a7b0dd212d40d9853f0fe62a5a094ca971f961b547b690bf152902d6243866b0eca02d43858b2f109612d437883fd24321604094884c9683090c75d4b2f9722160409483fd142d1c2e5758b2f0e1502d65788b97165e0abc1fe8a1d016a1f940888ba117560b0c77d8631028a488a3b2c66b0eca299a597c33716470a8c00947658eca2a7a3f9c6f1151d1d962bd8b2307fa2742385c6e9096a1bc43f8466b8fe616041fd8b410e162da44208b2f1096166c33584b509721b5c5958b2d0c8e12b43b2874e96d31c2c1fd87f3168216042768841165204a44fc470b95c6121c276870a96832bc45dc8f690dae191c2a0853f23c626545c4814506662cfe05284b302fd1fce54c83fb153e299c2bd8a7b0fe613b459189d0964b12d43784b2382522a423f9ca970fe6211433584b5152a14fc549915307c62a3a430c4af029111ce1ce83751f1d0fee1fd8a7b07f611cc56643fb90c20ce41fd8a9e961b15044c84af7835e2eb2576c1ad16610fa657683eb07d2371a576cf2907e2372a565cf73002529d65778a75207d2afe3c58fb694eb29d450d4279866609e255ac0e31f1529de8cc817c86fb48841be4a7583be264a532c19d02f910f606f80ac802b005421e4439802a10e23bdc0150ef507be00a81ee89a300542684a3d802a42c232bc0150cad136e00a84da9473005480849cd802a3d724dfc015214113ce00a84f2936f00548cb49a3802a45f24cfc01522f1262600a912090ff005443f429f802a0a7a4c1c0151d050a9e00a82a6818b00540624037802a00da4bbd20f176d23ce1c688f2925b10c42c484ef0bbd24ae2a1898e924715dc7ea491787c6128a405ce3d1be5201e1ac824305121c323fdc19313a11fde29f8b268fe314fc57047eda15e2a623e9c54112851e9e5db879f8a82264a3c5c10910691d7e86a8a168e1743544f346f7865a43f2339c1470b923a848f144fd8ce613f46684279814a09e2265c33706450da6195836886533d647aa848d1d390c463738f9e846f2e548958bb6834f15c408bc015034d045600a913080df46643db406b802a045c08a402781ea04d200dc79f0269005600d8015062e009a00ac01b05463ea4035801b002a33b418583110f161d7c2c081110dee1e9a035cfa9003601bc035841d002a1fc438582370652076c823875e8653006c1948368883b0cb41b441298222) (q (ReplayFast.packedGroup 6 0xab4430824308e6117429681ad11b911ce23981ad110911ce3368f97035a21b2210c5e509da02dc2108473035a17562a088a088e706b449b44218bca13b405b842108e606b45664473835a2322210c841016f179402b8315226a02dc5b88a8b15ba0abc21082ad174a090c5b28b510cfe20f41904421816e44d402b831508e502de2f2913509da02dc5b98adf151a23c42ea8ba516ce19cc5a940b7a26a179405b82ad10c2090c21040b7a26a2e0c89a85e509da1d1c33680b723c61e5c3358541112119ae89a85e50e8e13b433691e3028e02dc3cb81451f2e090c33585410cde26023cbc14516b23bec5da474795b215044b4445d965a2b12210cfcb0dae191c4418f9710e10ec61d8845d08411b9612181450cdd19ae2a0853f0b7606b444945e580ae0c54243437386e62f3a2ddc53f0a8225ea239cb710a822612231cadf055e2a3217bcd510282399a168c0310bc1048e0918c1b19c50ad61bd83b9014f00d4231405780ae0b44053832f06620bdc29a910f08ee16ec15a42f785a2179417b8057014e0cbc1988cc1084e19ac806805308e519ae16885e505ee330489a80a7065e138c1a686f1090611ac37245e583ea33ac2b682d6856b0b5c15a82d885ef015c17b8477072e43cc0fa82d8892707d422742f7814e0b4402b8531226a0cbc27191dd069a200c17b8133017e018202bcb8b05a2029c1978331226a179429a8fcf0b1e15a416b910f0776138c26a8057084e3e1c13683ae80af0d3402b849289ab0144112866a89273c942498f1d0e8e13548cc8d9a8e8f23d447988fc8927124c6a383c71e7d124e1e683bf1a9111b615b846d0a52124a2f2d135014e0cbc271833119820d343a3900d16fe17923a3c67f09c60d343a3842721120dec5f5474789c60d342f2cf1d0cfe1d1c08a83870bc90b463cb805d014e0b441988bbb0a6213d42f48f8b05b11e5e05383310a720b443cb85350bd21b0416c4797814e0cc45e282d119ce44d41a6832f0cfe1e5c39183b909c63c8c78e83bd1e3d1e5e89a80a705a2339c1988539178a0d3419784e3226a0b44673867f05b20ee42a28bea8b7707d40f98397073a0dd42dd447780a63df423b474787120e2c59c81ad12090e7e1cf833f067a2b3a1cfca69067629f2053c0a7073e3302397c68d09a60de429f8769167a2bd419d8bd28d7313dc28bc34307c10ec658d8b6d06722b02146c28d07620cfc5368ad288eb2ef45df8525177111b6294852b17f5045608a853f0a82265a189c5ed05a70c4c23a42b7856e0b4c5fe446389ee45fa1bfc57701850de61bc916106760cf453542d9841a08f216ac7470e5d0b4e1c3838b17bd0ade1c4838b178d07b61a68b78814f029c62c80e300f203945e1822d0a99029e0f682d305aa15a47e782d305aa0adc16c81f303ea330489a8577090619fc3ba80a71eea0e5a053d19908de04cc05f80a70d72145a169c37f0f2e2eec1bf8cc108f6247489a834d0aee3f3c2b482d303e6046c01983b713421ae42f6437f86fe07d470a8b7d21e10dfe5dd91350cfe120c66085770b5a13a42f68463077211b41bd837f11d126861fd86e483db07b44d04cc188fe121c2c78fce997f26dc8bf4517869a145c1f78bea997b489c21c43e187c214f265bc54317c531766a281411cc131660288f8b009e0b6226ac4d51ca92f565f9838717a930fe1c4838b1781048e0a1812297d730fc5f583c107963d1a61fcf411a8e0f1479f45178a2e3c841e08d9d1bfe000a615cd151a6e094c6984c2780660e7260dc13d19f52fae6a483bd1a992f865f08d18970f150c5c34be19dae0f1476d4bdd80ba03ea5e2c0330046046a5e1ce1505b117b62f68bc321923502066c1bd019a4852344c6890d152f0e74083bd1a752eee02e86c70066046a5becb7d05b12ed6475814716c50f7e1ef899e97671f8c5d7c1651f2913f634684fc83af022c04381d704ed231e89688c6975b14fc59c4ba5895205225d1c2431f2d2e6609b877487bb0db41ee479f8f3e295a4d0c29913412e36087811111512e2e0fa8ce6970725542a08a869443290429f8a20934309cc13d80b913412e06195914889b700b426d41b981b206e25bfc4271f0d0f7e25583de8c27020430940ff85ea03fa066c27f0199134621b84d087bb0f141ee48298b0220a22dcc2890b71136e01084da8e83035c3a04009831a00220dcc18d03712df602e8e14852f027c14b4b7989c63c925b4c38b07122bca39bc33f0e6d231e4638b468b9b09fc2e64b2f8a4a2972596c53f154d140682c90a314e50bde69c81431c31028619980a105ed12de25b8500911303c4562852515912036444880c961b0a8c2294acd8a82223254cc11321a5124e1c38492816b165405a4a91a16a08ea53aca3b20022ac24e2d001128527062ca852b016925de2c082a920e5205640a8fb6926703d4392492b8666389a07dc0fb0235248e04f840891bf12c47d04295852a1072466c33122e503c607885232366148c07887010b2a45ec75585230aea0ebc25782a3198e16b40fa833490bb15d42789176904f2ce42a1897c8f3f27bc19d8a028eef148c78744f3806e13cc1c9850c8ebf267c21c46f5885203122dbc529142d11d64958b82889321744e041bb938a150c5f041159356150c5e140f18f3e03c408a8529172211d425889230ebd045608a80f10f3e) (ReplayFast.packedGroup 6 0x13f45f84345840208ec22c809f0b32055c27d80b5047608042138459011e3dd414c85990dae1a343238633013e0d3432b910b06f2190c6538c9122ba0d148b646578b321b547b686d70c8e18cc305863710ce39bc1664637957a29bc5d988c48c172d24541883711cd055e36a8f6d0dae1a340ab860b221628744e88e6f13f1182e36a8f6d147627f473789d482af1b547b68a4f13b239bc500409f9f56109c25783e30bf23e7c2048059013e09ac337865702ae031222cc63708b117564be89a9036622521e8c57b0b020f4222cc5410baa2542100c201055b14ac27d80b48403015c156860b04760cac7b285f9040219ac2c084588cd7232c1208ab088b308042cc86d708b213f612084fc88b3191c319916d08b2076c5a044fd91ba246446584fd125117e625583e31f6a158424f85f9033e031437a89228c170ab4195823b040233844f18a3b0b321b5c4fb8647055e13f45278fb50ac2157c4ce804b028a090c19345d58c162282156c2010baa0ab410085410c1741344d743d18a82259a156c2010a822542100c0570c6e182c100823b065619ac30590630daa3db436b868d0c8e18cc1aa83d12026076c2828ebb04863e5c15690bf15fe20dc46a43d1a0c61b547b6866d217e0f441208aaa8cdb2aa482688c4840308ec195866b20c61b547b68201146642fc518420184760cac33590630daa3db436b868d040242fc8858a148403284c1c582008cd73ed42b086248c6f1504305823b20c61b5c31986370cd637ec2bd91c112a519ae83186d51eda1b5c346893d1296250c85f89490cd610bc86c89468cd7418c36b8647133a0514825893e8c6f08ec30590630daa3db436b864711322274446888b09de433485f842f112e26740a2904b111d18968b88e888c1708ec59284548477015c08a81db0a7e08ec305852b20022a3a305c11503b6404c460904d154108ee29f860b0a4a08ea305c53f022a076c4e985810b321b5c35d8a2909de141c50685eb8716287a148c6d70c66191c5d9411580ae04542278291035a22cc86a8912822b015c227811505222814475810d10522a1c07887ad15b1175e0478334882f105c83144519f5a2062148c0570a7e1144148890b145a03c41208bc88acf044c16385051f990a4622880f10a8214fc08a82910ace418c36b868d0c6617944f48af30bae40722f2c33b0c85175e5b48ae08acf2ce44fd8e69159d0a4683186e10cbe1b5c31988e111a222ac8388e4b20b2035c1484451889e2704228455380ae2862228c11500ae114429f8a2d154e2d144858afb0b020aa419c86c502ca3f720ffc1ff1cc9114608a853f08930e7c321423b80ae28a2094c38b218504560948521061603c4228844f023a08ec38883971c360454266423b82521484078845104761122290c30b0fc108ee22781158ace08ec08a444982520c2c22887e105a7150429f89448253113c224844f05a63aec876859702521b5c32386330486015c32185210aa60b3c1668fb714f1163651a8fb71559112623a8f710252112223ac59508ea14ac37144498b2a0d4c295852908910f8627b83e08ad7151431b451780ae182a0ccc4b102f901ae198806a81b303640cc431f822621f20c3c187063d0b4e22790ed0b2e1b5c346863300ae0b4c08a8567089606ec08a838b0a2d154e02b85d68a4324dc52e8dfb1589145e29085168a731b5c19b8647059d148683186d70c6604542a18907144e20dc55245179356253444d883712c1139661f8bd486e70dcc2a0912689c70cb4416449390e642e2122c4f1048a14f222fc45f168d11de5d9891088bf1b5c323863317d228bc4868bb315f911665838a3b17e23e2448c40258b2612a427280248403112c668820087030c2c369430788c213aa124d1550e4a092216bc5e922bd0096254802485ab12b48db42ad961e33445804241822608ee3ff8e130b2d07d614683fb075212da0f4c0af015a007c16a40b78b1a1a6c7d2405780ae42bc05b405780ae393c05b84830b260c1c02b81f503d209020fac1f50aee2e2c278873107260e5407d82d70ada268c1ca8510840b11dc11d41f38d2e117a02bc2ad00ae42bc1568057040a124c0f94237856e08da1bbc55318710c4e7c890a685ff008410641f383e6093216ac0bf02b107ce0f98205016d04b601e812c83e7124c0f98313016e0ab42f581e983d2085410783af198107ce15680b706260b542f581e983e607a415991350aee164c65e82ff05f613dc097882313110b561898215041e02dc0f981e905660ab42bb85eb197a15ac2a682b519821dfc21582d501890c4e05b82ad062617ac120c2b3211a48047578577048214e42c985ab06ee023429b843917ba43821bbc5ab0812189402a8d34862702dc2f582b3055a423475791350a720e04120856b178a14e412783771da211641dc8bc521c60c4a1bbc34f1fa20ddc8ad43818f0e0e048bf42418e4609020ddc5b5037500de08b8517006d09062a28549048111ce277852085a30b448bf44218fd21b947b343158a7e25b2156c307016f124c1569135016e179402b8315088e13b41f784d3174a21841bc867f021e14ac3978dee855b44d427180b78bca015c18a8577016e0ab4210832f09da3dd422e81ad241111760d68934884317942bb88cd016e015c1568315035a227c2a08934855b02dc2f284ed0842))) (q (q (ReplayFast.packedGroup 6 0x7f402b8087022e01e44ef8a61140e296451b833d071639bc10686ed0dde1a343208cd105c21684525812b03a210dc5214079822e149c02b8a5d13ba28142c381fd1cde1bbc3208078822f07f402b8a1d13f227442c38e6f0dde19048e789e6810f084410f8513061e084410f84db0419004e2be8012806f015c01b8a610b2a003410880871416085c10e821f06320bb41788116810f475c597403780ae1654006803701e20c6201bc57b00ae003410b821d0422087c0fe85990dba1aa401b82ed05e2021c663811708e62812043c057010e281a08bc479072205046a8408780ae27cc19d82f6806f15ec2cc86d50c7a07f401b89df140e473c4f94037998e15ec2cc86d50c7a07f401b8a0513ba01e68e789f0806f07f42bd801391f21662006c2110616004c156844f0019004e108830b062e00dc02b831700f2253c009830b01720d5410b821d0422087c6158a6313c2045c08c81e3010e3bfa08cc9e1010e3c5a08bc9e11d8e021e19f89f480f30c2c05c8217042205ea009c30b041a074c1088ceb00ae0c5c18589e1066e297c2c581fd001a004c17185c30de616c4531401380ae004c4f082af13e9003618b805714b6087c10e807906160ab418b82170422003203cc05706160ab403c400d817207f402b800d19c2113c4ee8ebb129a30ac0a085970daa18f4043400d94b6153475d85130dd600344a7408785ce0abc4f8403780ae00dc15691d700f316dc52c403780ae297c50d844f0a4e296a016c51d0c59009636586af003a0e54242401d8546118c18587e1072a015c185841d003a118c08e8ecd069200940ae80a10b2611ec06282a1085616a42d584eb0a9a0c1c83e8195005a08b440e80e8805b015c08e802d00f21dd2016c11d022e00dc65f8115046e20cc70d401d80ae00b400e802b1bbe1cc408c82a320d207ec8578fab022a021c39542b98572253a0d2c1a510fd16fe75685be8c17396c7ca435f8d1a18cc2b342838c160d7c59582831736198c335c2a30a6242f427a8362848b14bc2ba832d105a355437b8f0f1d1a0912331c2830d962e6a1afcba115ca0d7c155833b1c7216c40ed86ed0de6191c32f85f922c641c447b82430512094c407898c85072e841af8ae50506198c0ef8e388cc726345ce8ba115ca0a0c32b8b9f215e2a4c1778e6f03b61bb437986470cbe17e482e833311ed195e19d863b8a4a190a141cae5055613ec5d0835f173a2cac31d8b9f06a614942cc914f0a821b5c0ed898d0616191c195904f05063aea31dc541131a18de18b87e08c17015c50845f98c7619345d945e1943a416457845b58c661a7c16090590ab22ba4573871515e1154e2cc90630afa2ef2296c67d12c9126678784f10931041e08391a68307060c0bf80f723a5144669f8d43091a340227ecf6d05bd13ce29f8b888393072402b81fa897b1bcc331437d86fa0eda240c01f184d0e0e1c183e488f30e441ab81411a6d0ff63688119133e0ff2231d0af0905117e018801f03f5106676b84191db9116e0788642887716ac138840a857712ac7d740a185760282153c22d0a21072e20e81cb054d0f4629884f5237613ca1cac53109ea113c42e9189139a3c3a1c9c4ab07c617821b1c4f10ad50c7e1c98395133d0b2e600811312710ae64d68113113d082e199910483ab11941654087810e0074016808923da07ec41d41578572055a0e5c32d06920d8a0cac2b90416072c0ea819483db023c2fc41e7828a12ac48b41a9828e0c7c3de415783ce06a2025ce890096267426c819f10fd041e15990931d5d016e02d81fa814310ec083409b87160e2459c402f803a00bc1ce91bc80bf032404d80a504a20ab40b1859509f6015c14c80a1069a017c21480b50a56151418c8f8b1a8a3c4c6e78f25050212f202fc09b01920a641a884fb00bd026e04d84270e01026e06484fb0e02026c29585250ff212d42e28889139242ec2a9409b8b2a0ab402b831903da13ec15687010b2a015c18c86b906220ee405a834d07a2165c36b81570c8e1a342a0809b092221541678f231e3e077424083c51e1608cc69c44598c66191c1f7409d80ae31040528333096620d404e817e83db13ec0f6431187c60c42156c05700270ab4009409d81ee469a009c0130e01026e4b7910b12e1004e064809b0de2377c15180131306027431643ef9f2a1c643de4301a0f60ac40be409b89f60324196830103ae1654380829d065a12c400981c70ac215741f787c5013646a21f7c4b1018a370c53281a51e620ee423c8482868b15044b7430181920a8c2da919d0025080619585f88193015c06441b7828e1252064c2ad04020d14064845908be116c23181b304020fbc46588dd0b02404c0db85bf060214b2231ca8d11e2118c829445b95820ec44988b1b08b6307222fc45f036a418c36a8f6d040206bc1f788e7237222f222fc2010762190a22dc1470d89116667085990daa3db436b864708b6117c22c8a4f13ee22e445289e288b306cc22c445f948e0ec44ed88b10d3227ba22cc3ef114646e4457423b94ae282c0d988b8819316541a2823b08b212ac06485f9011e11f21a2d0ed0689116e4068a0a868b0d14100823b084e116404f859902ae1b5434a8f6d0dae1a3425784fb016a13f4885845f086a13ac25a90e908b6300a27ec5990daa3db436b86470c66080430586371cde) (ReplayFast.packedGroup 6 0x4b4002c0e71db6104410480c7017e13648ca84dd0912107c34190070cf640c406c87c10a36001476c8e0909360dbc4998e850ca20532096c05308d211842b885091a69041e013800a81b3031c05f851b012a1f041234071801603740134067866e0d5c3a083670f91009e17b8d1880231884005c0e71db63b7426f8edd00163b5c0088dad00fe01a40738edb041203640738edb082608240138d1901c63b3c13e8ec905e21a1434190210cf614ec76c837107d621441fb83d908ae3a1424481611c85009e0738edb0826082406380270d0a0fcc20f402780e608240738edb017e02ec64390210d42050c1738e0901ea009c226859308ca081c0388ed506d601743bd81068023002c76b8edd00223b6406e8d1901ce3b6c76e8209025a019c76a412d882600fc2fd40679db2021406f8ecf00d2039c76d820900ce3b2413e80d880cf016406f80dd01ce3b6c033812d04d23c6c0e4412d9a3204b475240678b9e188c033401181ce3b6c2098209018e004421240678412039c76d8413032d004606e806901ce3b6c2098209018e1a1434090210722002436d80110d423a141d6844d2335002e76e800b00ce3b641768dad0723037c1c842ed9dba002c0338ed905da346407183919d9e09f429d8ec885db039c76d841304120bc434285cb0f75019e0738edb082602fc1c886850d06172c33d903100ce3b3c06f80e31b5a0fac28d8e090d4211bc013406781ce3b6c1408ed300ce36b41768405019e122424681630e0e3a12033c0dd1a32039c76d8f8100ce3b521c8c20901ce3b6c063841f07d636b406f86b11d9d002e0738edb1dba104c0058dad01ba0bc468c806301ce3b6c20980c70d021b6c35088431d090bc610480e71db6065e06384248017039c76d8edd08260824063807f0016390c03281970cf2179c3408665083e0f9c1f883eb1daa3b647cc8489098e11342ee400b80fe039c76d8edd08260bc422683910cc20024005828f1db20fac1ed43918412039c76d80c70d02107c1f885dd1da90bc676e818d00fe039c76d84130412031c1c886790c3a1a04244841f07ce0fac1784391841211bc3fa42479c120dbc76c420981ce3b6c12382091dbe0f2417642f19f323b62104c24701ce3b6c7c08ed505e20dec07180dd1db20fa47678dad072a17443308208848f039c76d8be11dae0ef41e18ed51dbe038c767806901ce3b6c20880dd1b5a01fc20e85d10e823b4c2ed86230cc2410c02980c70736111c76e82471db21f04244871d09ba3e32123c0e31d9e14ec76482470721111e0718ecf01ba36b402980e71db610742e890430736176c3118411018e137c2114247a086091a1cdc0e71db60f9c1f58ed906ea14ec1cd8ec90a16091c752441d80a60e541f6c3e707d6359c76c4395812e0e461168ea486df058c0b38e8501ee332a073c0e501ce151411f43078df6015c8d342f78d42050c23589331c110bc668c8edb17c20f2c176cf811da90b9e68c86a102863a7c70442e398de16b2170c3391f8e1082168c1db089d0b2e2ba8f76830306041218f348543015c51a425786720652129c1db23ad07665c688f5021a283a03dd1c50c621a7481e865500f632220e8c433022638ea0e5c5311e1d02460488b20832b20d40848f950c6218cc81e865b100e0b3a048cc3b012206520aec4b9028e178a048c09116ea07640ae905922a218cc32d81d1054230c20aec2bf02ba072c89d8256839702445ba833b04a60b3c323865b03a2072c618425383b60764144824304a6271c407815c83b302445ba833b06b2128432d81db0c8e0b3c121825b138e07645f1853f186a452c0ae41d984f205720e8c09116ea41c40d9893903b2454413089c7066607445f1853f04af45ec61a41d981222dd48388289057e090c12b89c70666074413981d917c602445ba833b14be18c4319903d0cb60b3c838824304ae14fc4e3914b18690a8612b81cb138d078e19d80a503a2196c31986471f2a39b43de41d1a0e20a2459f8351028a20020e5c1cb01222dd4590833b1875072e59081cb0962071c276892b14be30d414c8c01240e3e54318903d059e090c386920a8397300449c805714be2c8408991c50c6218e481e86910f7a05140a38c251df63f5c60a415d81222dd40d6893881230574365819503963094600809122262b1a0e5c15d186a2204100920a82bb057449c81cb03a1074e27884ab07c610dc16841cb8396309402b8a5f02ba24e40488ac7021a37ec31c86910ed230020e5c05714be057449c89c701222b1c0e98efb191a072a0e9c05714be05740488ac7182a24e46fd86390d221d1460041cb97c605142e0417b8aea237a0aec9c7196e12cc4e391b702f502460ca81cb16423e5431c86ab0d223004048832d02ba30c487a90dd1ca230942178385105a15d461a88690ab505760ae809083970424003920518010246590805714be0aac0e58be3127204347ca86310c7240f43018091028a051c6128c01204e305477d81d1835e30c2048c4cb0121072e02b8b2114be072c6128c01059606aa0e5c1cb110208020e5c0251be102460b5809120aa271a0cac05714bd05ee2a08c3482bb377c18581ca8233111c02f84d2822f142c1cb40879bd2287203cc36f07da0fdc88e809480df12ac0378efc801b00dc108821f00ae003450d8cc7218d00361878573001a)) (q (ReplayFast.packedGroup 6 0x286a046c5830b12306203cc0790aea12bc2d686f1011a015c14c8531054600a48bd8334811b01e421390bc80f314c403c854d09d2331c2ba85ad0932099a03cc531093201e203dc14700f501e62788547198e3bac29e407192ea272c19d898480db043c08689d480cf42d40c14063a3ae430a01bc2fd006e0c0a02eca41085e0e14646886914a1015686a8bfe808312cc19980a5030209e201ac035004607ea01dc05500ba01540318bf5007626a402b8a3317f21b2c1778bf303b60102031d0af1555015602a8bf300761b2c4d4405597ee011402f853f178101165fb804516962c045fc80498676116a022cb0117ee03c45fc90630dae01243238633007626a4155905903b63aec1218321066e0e0201dc045155601545a58bf500c62fdc1568bf309e200ea031c05500bb2d2c18b8cc080ab011455582510a82150c5f98bc100aa2fdc2978d551e1e46245fc83f50b0e1534144805c80ab165402a405d95562c0419c835905c219647b6916f17f101560228bf7155615045f984f100762fd2022cb01215e2fdc022804980ae28ca022c0f1055615045f98bf50afa166436b863305a20b02020cbf900ae28cc0228b4b009242bc0208aaa80932d2c5fb86571601011602b8a331d7618dc1218bf7055a0c2c40c8b010a721b4a020ce6f0dda14fc319864717822c0455f84768077015c5198ceb03b6404c2948b8e805b0cf483c402780ae171c2998486803712bc2588114802311bc1db400b99721d04313400981ea013c00d400581ea469a000c001000a34640048e43027a1b047044009800a3464004800b1dbe004476d800100c23b548cd844d108608b41198ed7216a3a947678dad04be0492008c00b1dbe002404480051a3200041168723216a08cc7528e091b5a3b3c0b485d31b863b4a005c009033602240028d190002148c0058edb137e44e2005d19b089a000442180610ca63b5c76a8edd077e081c81086850d7d00260028d190002002481b907d1dba382400080611daa01247428165190e014485a80571d4a36b40bc80cb00f23b640058edf04663b3c2e98ed3034204cc09a853703a9002e752907d1daa140c005828f1dae0efc67388fc80170124226846f1dae10641b683bf1bba2e341a34009800a346400086c0800b01cc3508d13000a01cc01381431c121a8400480570342030407a91a7001604dc17d85910905002e03986fb1daa106476b80f5190e11342328471001636b402a81a6801301cc01384191dae050c70486a101ea034409a844d00ae469c76a86fb007e122c6ee400580e6009c76e81431c121a8407a80d1000200246d6803b005a0b6c17a82b3234e3b5402080451dae10640028e8502c20bcc0cd919b1472454a002c03b1dba0634068816700f23b6404681451da63b7403180110a763b241428004808b11bc8cd8e8502ce01e41478ed8808303d48d38ed5007601cc37d846f051e0edc8cd8ed90da23a140b18078805b00246d68073004e050c70486a101ea0b9c8cc891d206a03042268ed708320c1c008401b80ae047a008ce851dba002c76a805d023e268c1b58375075a3b64334848d0535002e1b68121075900262b6856902863824643805501f6321c0bb4005863a020425f831d0102053c0c8900b0985000605d80bf000a15a40008dad01ba3464004816302860b9c70482b300aa0ff2004c0011b5a037c767800b1dba039c76d84df0826082400482e90c1100260008dad0036037c76780dd00163b740738edb000a02fc0dc83571da60bd4173400180163b740738edb09be104c10480c700fe004420f86830d021a1c8188607023606e404a8001008600ec0048ea51a320894767828b0131006e06e86a0801703640168005017e03746d6810300823b540738edb01ba36b401680050016041c06785d10be6006c07f87ef232a390c0368e848037038c767802d000a002c2b68569017e321c769836706ae239400d82491c8604ac45e402d81b2058c0208ed501ce3b6c06380e301ba3b3c6d680cf008a1764317802d1da60d5c8564041800a08240738edb018e03e468c80e301ba3b3c6d6873d1dae01a4208811b012e01c47048041008a024c2e880670c5a3b4a04bc0f91a3203746d6811b01c6002c0028209025a03fc04b412d9d9e3b4c1b390968237001405f81630207059c0818e84820f062c0c48ed301fe390a07cc07301b3002c002856d0ad202fc643801b0d41011600285690ade321c128825501f1002e083800b08ce3b5a005c0d91daa03746d6804501ce3b6c1f8844d040e19a433d90310015041e22680d91daa039c76d8d1908ce3b5c01f83dc81f3389476440979c86025c00240d9800a11ac7218097827a3824038c05701f2469a008c0e707e63b6a005c0dd1b5a146c70480c7017e025406c816302ce12240ad8e84800b002c0088ed700e236b408380971daa01a40738edb08220fc408d8ed30412031c002871d232a1374226841f1f0a081a08dc0e31d9e01fc10480e71db6031c140818b1fb100160738edb07e2104403482090912046c742849b1db21a4c2268004823701140738edb07e2038c76786c3030e0a0407580ed1da63824016804f0235025e08380711b5a039c76d805307da041c0718ecf00e236b40738edb00223b5c2088209018e04b47528175012d04b608380711b5a004476b800b190e) (ReplayFast.packedGroup 6 0x18d434780ad02263392056c7450ed501f6040807f02a5001e003875100c6150403c8874800f0cac41c80ad0c961efc195807d00c6020403f80830e860c94193877d066e0abc2bb879d01860c14814800702be0d8413682651b2d02b603e872900c60204042807f0c061a8c6f686550efa0dfc42f407d815a018c02b877d16460cdc258832d00fa1efc0c680d10212299406240ad8ea2018c0bd819080c7018c056810f10be015c3be8197815e20e20c8c54110e9043e02b8191021e1d9c0428081032e125441f41978d4a19343a187aa821f39c4057810f0dfe065c37b8762832f02140408dc1070e1d820c8c76f105604443d9818d9d521d0a083c7430f65018e056886b10ae44d4031803b015f044473840ad832215cc2718637015e0c340148107062e02b439382b5032e05660c68158832f071415182d6831b1c9c03f8083032e063429d8daa832f1c9c0ac807f010614ec6de418d8a3214ec3664159810a01fc6ec8db0820f3a2421b847e815f18dc08385730b46167c05783e30d7205642a28f9f00b20e720acc5450e9102be271808100fe02bc0568d9920ae151c1b340ad887a063405640af89c6020403f8083015e36cc0f48e8a815f138c0e780af069245a471240af810201fc712824f087e00840ac80af1b3106460c888750a821d44081853f104106460c882d50e5106460c880570ef9064641c808100fe37b42fe903d0e861efa0a9c10f02d504a627181af0dfd02d602f8153016a14fc0c88bda816b14fc27d80b503360e2c42385550a56167436b86bb0a0e076c0a986e10cbe191c094805f01920ab42a081970666072482e8afb0a56074e19e8642839311245534197832e26620cdc15300be03242a0853f16f62a842958f690dae1b8432f81c903b6404c0cd41c98c8e265c1998aa120ba2bca0a9c05f055a15045d6805f01920ab429f897b0f9e29f459383330b0214ac423809b0252166c2aa843316761b5c59e86bb0c8e054c5a28507053e2b3c0ed8ba304e506e602b89fc834f14fc59d419b80ae287a0cbc9a50af22564831833d0dae1ba432384b50972266c256874f0f6225b20c8c05f15460cf431d8bd6825314ac094418f8546330400e818f094e3c0c1b384eb1fe2260a0c7ccc10a8a0074151854d161a13542158f8b05fe08e20c6cff106cd0306060805082ff03f450d40dd9f1603740bf418b8a7e30820c4c3e50a7900ae019801f005600c42ba85090ebd061e2ba831f0a1210e20c0c0cb02ef319c2d6406d80da230c08888a282eb015c52141678a7e2f22060cf95012902de83a80c1091e02da01fc03f0b99059629a900282b7416404a414f975e1ef209ac2a90d9e3eda099c057063104b63c58fcc824b03c42ce41218b0218d436c90a304a6166208dc53505320eba083c6af0a5e3c3c151831707663df42294105916a3eda081cf65040102362be808c8203063c8f340e1a36a038207fc887020903f607c80d700f214c4857917b198e00940ed81f123120f5c07d80f10aa61b5c31985b520b20f8c46940fb976224040d98b3481f3035c29880f9117e01e454b8cc71e1e07c48c489570a862a3c1fa81b31fca29ea07cc531153e45ec66383a1048a076c53d8a9b0b0638e453340d781ae2baa06fc0f120c50366201827a81af035c06c87ed01f2036406f8b31065a0a8c8ec40df97720cfc2c385b117720b6c07c86ed0de618cc323865f0a023d9c83881db11de037a07cc8fd15da036407c88fd05562bdc23d8b91058a0a0a07cc1db215e14d418b90df161a17a490f820c81b32ee45db835301e2391c30b835301f2036459840f997722edc2bd835301e21664370865f0dae191c8a781db0676392c83885bf01bf090c144880f131d035e02b8a1680a3018c52a802d00a21b2c52885210559018e016863700a100b65298063005a03c48578a54805b295c501809513b639bc37786410dda191c7b3858b00a2094401691cf01ae07fa031ca0314ae018c52a8f0d0daa3db406f8e6f13b5037e0318a5514ae1e7c22d4063a15e14d401d8a0314ae276c19e8a1500a2160c04a834d053239bc37686ef0d96191c3568a510a7e3d9c239838b144a090c0fe8f4307c2435c102405180c6295429a80511406037c2788a1514a6018c52a8a57215e276c07c80fb05121db47e7858f147e0ea48f940fb9e1e15341fa849881f3037c8c48cc680a3018c52a80df198e0c340e282a3062e3f9411f80e500a1037e52885411295018e4a580df00c6072a06fc54114a1018e4a580df01ce0e1452b857b0076018c7f4908a80c7074c1f18a3f2312018a073c59522f5037e2a18a2481b30c2c7fe40d18bde2e0408481450c1d02560688095163200ec5748b170a52015c4f7824122f6235a04ac0d10a5e036401d805713de044404a8cee81b3076c22780d195d22c5402b89ef01a22c6429580d915ae15044b980fd0532037c0ed83510fbd037e2a089731f720424086883511ad036658a80d90a8225ca06ccb1501a22c6429080d881a32c5407e90af01a1036602f810081a3034429a80d9221a1cd206ccad700ae27bc5388b1b01b225cc0ef82ee81b315cc7bd87de81a3017c58c40cf99660f0465640cb9066032438840c19ec63e9205dc3e70229026688784f10d921db427a856b0a99025e2978f0e812b0e1478740519efa0144289409380ae)))) (q (q (ReplayFast.packedGroup 6 0x2eac1c58057215e293c55e82a921c90136614804d0a7e2f4a026c595009a015c03f404d80be03c42a089bb0b3a0ccc05286d71c5e18cc34685510ab20134527812d0a0a40e2026c54113760ccc052805f01e216747178779181210bc432878709f213dc026407f97e224a452781131c2e30a2035c7390b720964759401188de0044019921b05d5018e1fa839880830424020404d814a12cc035400fa2f622e2003c00700c61b5c09280850f86043c041804d00fe3d9c3248635000e47d403186d70b0218fc8e780b1001e02cc04088192156403a040c083000e013403f8f670c92048443c407f80c61b5c003859d00ae1d5404180811ad2076c8eb807f0f2614fc3c64085800e018c636407f800e017c3c9406380c6015c323804d0102020c3ab8e410f01018e00390d50c8e015c03f404d80c6013403ec30b031d018e026807d010a018c89b8006810b0ecc365853123ae1ddc0e28f810dd60564393407d800e0134156806301ae1e4c2c0807d0a521c9a03ec599000d018e02686d70252018c02b8647010a01f403fc7ab0e861d9a03ec007055a191c078807d09c6158429f807f0e861f0c31287a880ff001c3c086250ec501f62ff807f00fa1bfa03fc6470bfe020403f8743020d018e36b805700c50216404877080c71a7c3238081010a018c0a887430291054634f86470f561d0c03141298aea1b5c34f85ff0102021403f812900f2025402b87570f8612543d984e31fdd04a602b857500f21b5c323874300a21a7c04080850f021254094876e829319543d940638102021403141079bda1c12031c7670caa1dba026c04d00ae0b443ee80070e4e11440a4404d80c61b5c02b875b000e400402640638c8e015c0a4404d8b3a03c43c44007820e001c02b875b009a018c0a886010c6a37ec857878882a3041c00380570eb601fc026810d010205aa083c1ad009903463229070815f150406b404d809a02bc38190af00c502be02680570dfe02bc37c8081010603441308d690e09034602680af0df2015c37f82a900c601fc041815103b6077c6aa8720815f015c0268007015e1d6c0d686fe815f02bc0688007020e054c0d7803a82a73fac42b81b50fb1041e068804d0102021438d87130caa1a9432687430e0902be0318081010a02bc2fe869d207a041c32a8497086a11ec412410780ae0344083876e815f015c068804d010201fc0a980af0e361dbc6f6882a82a70134003808100fe1c240a9875a815f01340d680570dfe02bc38941498eb61d0c3d140d181a21f0c02680d10e5a0344040807f107e052432586031bda043a0a4c0d10e86043e02b878081a3001c02681490e12043c06880630ae6020403f8fb50faa1f343d1853f0fba35540fc8d210eb505260da810e81a30134047814903661c1406887170c9a12f20a4c04d000e06bc384410f809a001c040807f021e1c243ed84a902921e8c3ad87430c96180c0a9cded0fa9043e02681ad0e3e01e404f87210a7e1c3a068c04d000e020404187051c821c22031c0070fce01340d68728809b013402b877d00c6065c42f4063809a12b43df804d00ae1df40b180630ea2080c0c68109106a208429f8e2710e9018e02680810106015c3be87bf1ad2076c0ef844f10e901360038063009902b6088803a809b02b4026830f0102021403f8dcb021e3a5a056c04d0102021403f834d015a03443e18785067a054a068c04d015a0d342b98081010a01fc0af87a106723a6c0688dd282bf0134056834d0102021403f833b02a73a6c0878dd2815b020404287a30fd61f6c3c4833f2096192c32686a30de612547e087cb0fb212d48a987d6809b020402684b5015a42bc0a987a30f12412c83787c682a7013425a80ad02a606d404a41538102020c0af8862815b21bc0da87ea809b020c29d80ad009a01fc0878dba815b1c9c026810f009a14ec056816100fe020c0a98db5069a06741c78db305620dec774415382e2054c0b74171867a0cfc3d1416f8f120cec3c2415380fe020c0a94161821e1f0c3f5807f01063ce46da833902a61e82056c53b009a01fc041828f02c205bc429810f015a1b320b7c081010612ec2c187af22ce1f5a056c45723363632026c53b0102020c74887a5015a0204041816109be3a3c1fc8e1f009a37e40a18cfe82c3020404187db10de02548b3815f8b061c9a0a9c30f1b65043e2b980d182e205cc2d640ad84160344056808500fe184c0b08d91066639e40b7813d000502b60a9820b01a214ec19987a500fe020c79c8db521fa020c03f87a502c236346dd8f99015a1b3422b810e82a70344040807f02a602fc0cf81a302f2362c36081411975054e10584d6821f1f5c429833b0f5d03461998573105a015c05280d102a6043c29f8816821f0204042810f0ca9054e29f8810821f043c29f8762821f1a9432687430a7e1ea2068c057010202141d087b510b61dc43a1864b0d46195441840ad82c23e642b9858f1ac20e0a031d1c7000e015c23d8063015a1d9a031c0810106018c3ad876b0eae1e042c2916680c704440c6873300f2018a056c08101061f54412873f0f561d0c6b4864903be1904418875311761e42031c1110a8206343da400780c6001c89a80ad0ece455c389810d031a1eaa056d13508f615cc05680d111be1bfa068c47b226a02b4088818d22ae1c12056c07d0c02) (q (ReplayFast.packedGroup 6 0x21c057d0af0039021e0438a9f02ba2cdc0578159066606b44814159810e162c0ac80d709de015c50e801d0ae639e429f8b8909663ed4481804d03a22e5a0aec08702b2035c05784f3226a287400e86f70576240c0268b97022606ac5784159815e0e8400e4087810e076c00e809701ae02bc2b980570c6e14d4857802902c20fec77886ed0c8e05647bd811b02ba22a402889d113ce0d6c2108a1282bb191c1778a9714ce22fc0ae82ab2346079c54a41598a7e05645064161810e076c00e80af0c6e42bc53d805713f20fec88a8ef0810f007404b80d7015e021c31b80d90fed021e043801d012e035c05790af0a7e03640acc161151d036600e90af053214d406c85ab02b209d405c853b040a102a0acd0af0532059429a826b07f214f427c820d1521036614c816501b239e2043c15906aa007404b80d7015e15cc02b90af00a2274404389e71de21bb429f8647141a3dec21088a906b6284a0acc01d012e035c057805702362132096c4330ce902be00e809701ae1d9406b8159025a007405790af12ae058619e8ef10dda1bbc31986411029056602b87d2825b04b4040801c825b25e40578121812e007204cc5f90de5024e85a86c105f1007604c83530126026400e848681fb385c0ac8441025903ee19d83ee803b007406b4099812613ec02b809905b603ec8bd80fd04a2049436b869f1152150c506844f00f2014450e918913ce0f5c1f181b7142503ee0498099024a1b5c31980f100ae1b2c22781db0241026607d805709f6026416880930d96271207dc09300ae13ec04c917b00f213c4298850f01f6076c8008051036622a207dc09300ae094427d809901f627e4278850f03d60d8c1d940fb89e21bf4287409380ae286c577809317522e543f981aa8127024c07d8993015e45ec07d8993170e058454e890102d618c441b8b9482d72bbc0b08a9d207a2efc7cb86e5209505860b084fb057e0b6c0bf41618f4e03ee36580d7241e040c59a809f15de12ac5df805701f6286c0afc33303c5056e0fb844e82b303c478a41538026231c221406b8e7201ac3c78dbe82a30a9c787414994e627c45888b030b023a52094c575066a3ed204bc0970a5e01e488782231aa9049e8d38b98812f049c09481270a5e15341fa8096825314bc24c412787424624227410f89324622085c589119d03e60ad805081c303c422a80510972280402489ec81bf049436b86330476026e82c879a813303e44e8406f80de037c607406f80de026c04881250dae18cc02b8a4301322c247ca8109021a247c41a884a813742bc037cc17156601bc5ad805714860264070809b17962c2412b81ad123d026e04d8c0a81c32acc4258057148603840378b5b01321bb43198abf0366247a070c06f1cde2d6a04cc9b30132037e0378b5b00f206d4605406f81c226cc03780998a82303a037c06f123e037c02b8a430132440429985650a1a143c5f3838503b6193a037c0e113660cb40858c0f059601ba085c7fb01c318dc04c40df80ae290c1558b08813305d40488099181e0ab42a089b3061618a414a8b092382247a04cc09100ae0264521409b8a7e01e4607409981322acc09286d70c66113c0ed905916110266168900080df150c5e5401380de004c243406f969e2d4c2c18013007601bc04c861f02c9026602b809903b627f44be81df1aaa2d32037d0af0132076c5a98013007612d425c84bb16922d1c2c7806f104e14d414c8165011e42448af409981362d3429780130131026e04d8a7f002602d45a88b530ae600ec2a0853f12fa2ce47bd88e301be27f40c98ad106b62d2206fcb4f09de004c04d8a7f016a2d445a9853f1672162c01d90a30c623db4866842f0a6a00a474485af09722d2204dc09b215e2d4204dc1250dae18cc56890590371004e5a78079169a026c5a8805713fa004c2fa82ab15a1004e04d8b5100f22d34009805f1759004e03c8b4d00ae27f40ee81e101be2ca414c8b4f01362d44292857d09de1f4416d81250dae1b7431986a90a7e2ce407088e315a22d4c32180130a3e042c1a083a50015026e2b980df00f22d345a78057023614d40e389fd16520e5c04d811d0c56149c71640df80f2430203bc077185d00661a28b02801700646664007800e002a053c0070e81027600381268033001c00c403f800e406200ec0a7007e03c402b801d0aa61b5c3198647013a077c06f810f05320ccc070880f04861fc47ca8c89021205140cc410f932a26444bc865712d5037e0ec8f9521aa2b8a04ec0f100ae287429f8a0d0fa6109c507809d013e076420b8a12814f13ec078805701be2874507853f141a109c08784171426027c1f180a70621043e02b810903b220d43e940df81e2043c06f914f0dae43440888ae2821f2e5c0888fb8807f076c27d80f100ae043c01f85530dae15044a190ff131504864a185e1229e25aa01fc251038e0a640708397024208ac10a822d1896323c64d803f000104866568c97194613541088c57007e322a087c1db01e2015c00e81d90aa61b5c86888a9035a27e2083c4c901670e242f540b1835e06b45b040a5835a246a042c0571445020e5f6904d124901360268c2900ae293c86a8bf0809b01346048bf100ae293c85788fb1579020618b818e809b0204611804d17e102062c7910108f62d9c0da8c1c80ff0444706404d809a) (ReplayFast.packedGroup 6 0x29240498e1717d9029e03480a580fa0ab2049c057149204445f64083a2f600f2034c06917a2062c365835d00d300f4034917b184101a6001803d09663e84589804d16ca0cec01e85411372065402b8a4c80cf0e2c00e40598dc2197c36b864720e20c248b1403d807a007201fc097157100f601f8069007a01640d68b6480b300fc03381ad00b200f403c8b6280cf092c01f8067021a00f42959033035a2b5201fc069124e015c457803f1c2e243a034c05908f601a404181ad121e019c47d90af1189020e02c847b00d2019c01e801311f642bc5414069807a02945aa406780ae00f450081ad115d016602c887b007a02c202cc03d0162239a01fc10d0222243a01ec07d007200f4040803f124e2aec6108bef055200741c58a98807f00e401e80c9010500f602b8081149a032452480398d9619aa01ac097180d00ce00882db0192015c50282a920a623aa017c0571409004602b80110dae3da2008c01105b6032452e89370c66191c269814f163d008602b8a5c80230cf432182db0b2a148c0198289005e00440fe802105dd00be16d80c9005e015c52c4033a25e382c32e402f8012074a010c1db0a2d004619e90ef0b864142004c5290039001e02b89dc8007008400880070012169c2d485730aee08a485a8067106600bc11a821d040a00242d4827b0b4e15d42b982e318c2319463480030a06097c4e14021804212d42ba80330b8a11d2019c033004212d422a80070b4e16a42bb8067059900ce00880070012169c2d48577216a08a403380bb005e31940018c61043a318c13f8876805f15dc08e402199ba004400385a70b5213ac072822901261bc408a401199ba15d42b980110a8a109c00e8ca3072e11b464d40118b4e004464e862109d500460048007003a323c65080db09ba169c2ba806908220ef464d839700a60e741f384eb06ea108c20486810a3a029c64c4007804200442b9803318a200740038c4f077a00e462a40078aea0e5c010803318a201a40048c49000e00bc200805904de31541ce80d924260354629840f001231242af8035068614f201ac0090b52094414b8273007e061443f402f800e008461e8575072e0f9c0048c490b4e1514204837521ae310c43b827d0a76311a003c0210aea169c1cb802f006631440348009189200442a683f50852314c4c18415000e3132010c021006718840084021803a004425a85750ae600841cb803500660f2c1e082b71962139c7ce84e4806700742ba83970065008600e80110ae6008401e83cb078232c4273847d08d6050463c403d803a00ce008857300720412010c0110ae60084019803989ce121a019c573090e00242ba85a7005e00740088033195e0dd413786c721ae03a462d8c6b01ae260c0b480ce8067137465880091926034c2ba83e707ae103c7c686e70d060dac35b40218aea120400e8011078a3374213814120fa31ea008c575002215cc08c8121072d004608c8021006600f466e801d079a0f040578cb3002200e2057c01d078215d42b98427056e04b426e85770282050c115811502c617c409880af07723cc462f41318b4e16a463c8301194904b60048c93015e05046394121884e121a01ec03d015e050463b403d803a151401e4021804200cc08c8575003a3374213839719360f046898c9c806715cc24181210232106c2ba857319a60e8c00e8cdd084e0e5c6278c4b046e04b478c803308da315a019ccd30012169c2ae857704560ee408a87b700663cc456591fe825b03c4092867707a5048608c8573090611bc2438575084e00741cb80350a8a315a08fc3bd003904662d3857309d6121a082cca919560f1462740d584fe035462240d98012325406d8c4881af320464140d5843e312a067c009192632942e98c5a815f15cc2378482807b01cc0678035806a1d2c6284035877e0f1c62740098012486a010cc750282312a004c55f244e00243a68034801300d407180210b4e15d42d485730aee08bc01e80af001203540c040af99ba133c3dc8cd2807b15742b191908073050463e4035854600842b98039006a00f404880af03b6036478c80d7026228f206bc573006a024401082a3054a00e401e80af03b6036478c82990aba158c18182b51306334a057c299020a02bc78c8223188628f4098814118e102be2d385750b5215dc11e8c4b0002117c28c8d2d193a0af40bb403580420a8c01c80d7006900e6113823101b100d615285730532169c2ba855f0b5215dc082803901e204cc062823d006a117c696817701963a342688a65015e0622082cc850446328a06bc2a30042076c06c8f1901e208c42a48cb518ae035c00e40d98b4e15d411e8c4b0a96328400e83cb078a326c64e839706f605b420440d7a1523e041e58cac807b0a642ba85730aee00e41a591ed1909008610b82190b4e15d42d485730aee312c01e820d004200c408f8177019604fc06ac5a70b5229da01ec2170432312c1078c7f007a086c65182a5089a035c098846f193a0f1c2a481c11942327c06a83b481af050463a40af8232326200ec0af0039021e25c812c803b021c54d801d1666048406b8057143215044c88087177a14fc5c2838d01b1007609080d7010e2a6c0438b93226a286400e815911fe150429f811313222e1408282bb174d05660438b93226a2864154801d0ae6138c8248ba6810f))) (q (q (ReplayFast.packedGroup 6 0x76c86881090aae0e1441a801d071618cc82c82bf0daa3db42ca8619003e035c05780b10089007e0ed832b087609c41f18b7f003d00b603b8015057e016414c83510b2a1c0406b85d70905007e00482bf024a1b547b686d70c6603e485f80de802b01dc02b805f024a1b7c355805902ae0294044808b07c6027c0f6802d002a007c05183930e920074217841b108e138451d84bb145d00561f184ab07be00544ce849f00960bcc7e88565006d022e02f80a50116164c07f805900be015c03b80a50116023c06b80a10486038409286d700121a3432380df225202ca050c3e100be015c03b80a50112016414c808b011e09dc06b82730146076c0f7899f01be0284097845b0d7a464a045c07700ae017c09286d50d2a3db400e808b14c22914277857e8117002405d808b13e645d44f540bb940e45d4014408ba17212d437888728113049436a8f6d00b213ec044808b03ae3eac3c187590eba19bc2eb8492814b034c02c407780fa017a02cc0a500ae01dc06481250dae1a343198541017601644478567127d016603b80c90a82049436b80bb0c66016445091c512a101de0688541130e13ec06580d1036a01da068c0cb0a82034404a81b512d1034602b80598a8203cc07880590bca250202cc0f3024a034431982ab20b2016486a8012819703cc09286d51eda032c07e857b1d8a1bc207ec0cb0a82109c35c80d10d1a007427d8311135e442c00440cb81e6049406880cb0a8216ec18a863309f60aac82c8059037503ce27d800681a313ec36b80cf824a001a065c53f0a82032c27689448197150402f81250daa3db42588427019e0cc449f894112a20eac85c40bb802626bc024834480d30e1c00e4047808e03440348047019603ca023cc2d008e02ea076d06f23c503460798b1d01a200243f28bfc808f2c7402b8a5b0556011c004904917f9034622e8047808e10dc02b8a5b021a03b41268c39133a2c741bb814501a103b60868b71010a04ea023cc3918222c742c2810d16e2015c52d833b0556011c2d986ed0c8e03f4191404780ae296c155810d16e20cec2568163091212d426281170c66191c16182c122c60c8c0768047037e05140a684a30bee18340f2825107c6093208bc10d16e20cec2c286ed0b6104362568104819724d40868bfd022e12a458e8f95204e18c431c8c11207a180c77d81ad028a2dc46448ded019609744e1411780122c745fe8605126901a60348b7081a32dc40688195207e09844e14105865a02ba068c0d10fc503f658e86331f2a41642568109028a098c4e186470556096c8b18c3881e7015c52d406f895e032a014cb5f01e642bc540805713fe14d407e810516b215044bf811b01a601bc5ab802911ca13bc08b86311bf5045e2c38f6d219a16bc2178e8921d503f607e8105812e03ce0798b5c808341647ca81db008103f60d38b5881e700bc02b89ff024a1b5c319801302223e54569400380063de2074c00306f9030e00180c281b7000c20340d9800623a206bc0031ee90356001849c81a7000c7bd40cf800645ca065c003039902ee0d78934816728ec48c8f89160d02c685f803589560022017c00709e21b240038531000e00bc2ca917b00ae00d41d990ed198e076c787838500f204a42cd80090dae1b543468f6d19a200ec85f8a74806b3c3c66383f5231100be003844f005e045c0f88eaa805f072c003c057000e007401a859500be0e5c065802f071614fc058402f800e017c05d8595003a001c29580cb20c61b5431e86d70c66017c1cb8035026600bc19e881501660d3478e40cb800e017c00e852b0b3a1b5c0b386330a7e2a9c88c8a2c817714fc55040b182660d341cf8f1c810b000c0e3402f800600d400380b50192071c02f85ba800f00d40588021006a02c40038035016200bc3fe8084816302c404286d50c7a1b5c3198093002620545564093810a01fc36b4035a26a00d4156809301632b144bb8bfe815f000c2d640938af60ab404286d70c6602bc36a8f6d0126002474a8aad01e6042405890bf007502c61568aad065a021436b8647096205f40a2904b029102be3888e170b19024e00182ad010a1b5c2ca807f155a03cc27180ca810b3f2c21640698006237a026c003227d00d689a82ad13ba007452e8a590a5200d201fc3870e22112a01acfb313e100260048097007e00d45b1801d007e00d4009838b00d22a0c56a82af00ae4394500403f8102002201ec5ed003900d601e80350012015c04b8a48807b000c01e803f1ef600d4042403f806a150402b8948806b02bc2a0803509ba01340498069017500d605880690012033c04b803f006a2fb2067c069009a024c55b403580120444058847b1c0a00d205dc03f001102c62a080af809a00240578093036a42bc55b40af801202bc058847b136102c602680af00d2257419e82a9109e18fc30d89a6815f000c0e3803c812706d401d808385ba4462034d0af00130134034803d010645ec05790630012307a041c003010601a402f84fb007a02d40e38372810701a40418093016226040248970816301a4092803d22f61504057c6d70c66020c5b1805716222924053d05905560162049c093014e015c03481250dae1a34319803d13da03f457f40a781261b2c46c8b1081271b2c0348049000600f4199808316c614fc7bb8b3c810701a402b8083014e) (ReplayFast.packedGroup 6 0x294023805700420aac003804500ce4392003c009000e0242004c02d00ae0084155801b009a029402380b30676019c06980b521a5001e2c180570042006c0268033005a02940238541000e00242d986ed0de618cc32380410cbe021c7ca82cf016a0d640ee8ff88013051425a80a10012018c25c814700ed001e2c1802d00ae0084155801b009a00cc191860f0c92193408486350de620d4003905b05be16cc00f8014803700cc01680a5008e150402c804b00aa019c01b809109de160c02f803500de03bc2ef8025085e006c06284b5028a015c010802f0b26434c06c80df0ada041406d80710e7500be068802f01da1e52037c2ab0231017e2c18433097233442ef8fc30d160c6c27e403787ae37440614033805a029402385410066016402586b90d6a0f5c0618433008e019c2a0809109de160c6e085df028e0aac01084ed00bd00ce052804701ae00b42a0804d011e0cbc05d809100420234155803300de011405980990b6100ce0338a99004100b60528047005a035c01b808f0122043401980a709de023406480671f361a2428f4037814a011c2a08036805b02940238541006e0134069802d014606cc04a40a580f2121a00ac0a5002a06cc0144087a0b2021c1634007800e0302085c10b01e6040c6a0410b82163512092c09f022601f2043c02d022600ca00cc121096612c40548163007e027c045808900920cec02b8019055645ec02380910b0613bc04341218a7e45ec023411980ae008208bce23022e386c2ee8e1d01e6040c66a8f7d1c41045e07383bb1c390456033892c80eb03e40818074821f04f472e410d81220044023410b81fa3cf2004c0350186002200ec3a70039040e1e1801c81ff0f0400e40fd878a007207dc3cb003903e61e7801c81e70f1c00e40f187920072073c3bf0039033e1e6801c81930ea400e400989460022062c4a50011030e1f18008815312b4004409b89520022031c4b302bd01761ba8062807313c40a8402180ba013401085410072011a02ec019035a017200cc0190136017400c80a9008e15040108085016306d402840a9a2f6006204dc04d065a00842a08543008e0b2c04d406f80b201bc00940a1814212d405884bb0ce200a2049c10b01250136243806f20aa0a7402680bf20760da2026c6cb072e033c0548487009a44d47b280c50fc2068411a80c9023a1a9c66c40a98656121c0618009009a00743658047053a0a4c1d780a90856033c1cb83650e0e069429d80910a4e0ca2020c6330c8e0102003c0072421011e003804681c3001c1434071800e01c206fc00705710346003852c8123001c04840cf800e08da065c0070499032600388328177001c10140b5800e0ffa059c007230902c60039158814f001c58540a5800e3032051c00715b902860038b6a813f001c5e3409b800e28aa049c0071799022e0038b428113001c5ec407d800e242203bc007125d017e003889e80bb001c5044059800e26b202ac0071379012e00389ca8093001c5f24045800e301201fc00715f100de00389748067001c582402f800e2592016c00711b500ae003893a804b001c4da4021800e253a00cc007116d005600389208023149c00e400f82aa0022003c00f0d96001a007c019001e4354008804b000e003c00a8021066612c45818515019e116436b40218096005402b8033155a00dc0924019801e005402a40118096003c86a80490075001e017800721aa003a003c00f0022049436b8633000e015c00c844f03b6026a00cc0e7000d004600380110076049436a8f6d00ae039c0128013217e002409480190a86175200cc1b31209004603c8007800e0494010801500562d345ff800f00220062015c07d000d0086010800f002a024a010c00f0222049436b86331c0e003a008c6d70c66029a007c057002a003c010857b005622cc1508011129a1c446d28e3700123f2c2a186d7144e1a343a28ebf00ba1112008c0150056015c0088a050a42001a008c057002a00ac00788b306aa00444ee802d144e007409286d70d1a003c02b8015005600fc150402b8d9600bc02c80250e6213c409286d70d1a003c02b8079089e0f448228051005604a41c2804502a606cc4564059801e0454298810e8043005401084f102b6015c51d87830a62113c82286c909ea0e142de8a45005e061c755400f801e012e0c7830b005d003e02b8015001e039c4f8400f8b2a015c0b180150096003c010404b80ae005435980e71409012600a84fe805b005452e802d14820124004809f0206199c0284049824a1b5c34f801509823ef40a389f0805b005452e8773011e07b451a80d7001200b4028404599a2110c004842f009500de00a8bff002628d44898291160500b67e586d70d3e1a342e4401f896a006e3388008802b016400a80b5010a032200ac057024a1b5c00d81db003e18cc00a853f005a27ec82c8ace805b005400d81db024a1b5c29f8633005a28b482c8afa805b00b429f801521aa01244f4402d8036076c00a853f024a1b5c3198a1f20b22bca00dc01f024a1b5c34680150b2a007401680092216004c00d80450a7e2f244228af28037007c09286d70d1a007401680092216004c02b8059002a045419986470c66006c29f8a1f179203ec579402d80b2005408a833301861c0200fc52100b1005602c805f024a1b5c0788015005a)) (q (ReplayFast.packedGroup 6 0x2b0a003c007000a00240418000801300040018c37001a2b22002c0050026000c00080090102010408980690552002a004c1630011002e009801f21a500260098003000200cc02082ab008601a404885870222446430781350c1618c4686863d0c220b9480381ab020100160378003800200241548005001e045427782a90016150401189af0006021405b803a801f0024000800f002624545f48049036a00ea007c00500120004006c111055200fa005c91500250016004801500020014009891517fd00160008009002a00340028c13009e01240054005800201fc00a8041000900362c582a9086204ac064861b03e500260208015000e2b140008aad00fe001637680931de1000600d80090162000400a8005001206b442440058002047400280490082109c25783af0386009c008828f001d00060248041002a003421383af002e00440748000801b005401a8397000a0124020803100f23d0c00b800d1dc2008479f851905a62962002c0850012206c04d8049002a2884020804913ae026c00e8015006a3e6c3458f6d006216c2000c049000a1fe424080010e4a003a004c00900aa00542a080768013004c0048051002a01dc00c8071003e06bc03d800309723efa004c04100c6004c0388049013600a403e80090d1618f439b803c8033106c00c402380962462010c05701d1003e010800f0625008618980750245007e033801280030274000400d801a000200bc08b000100461178000801f003c08180f919b5003e67180fd1c65001e000804700ae14fc2a0801b001e25644b1801712be12bc21380490776009c4ad800700221fe408e806d1015005e0008541008e003c0da8064801f000402384fb001e025404d80d300a606bc043400f8a7e13ec0008047001e06b444281b5010a2a8a007c001008e026c06981b510250016000805f004a00aa000c041002a000402b801b012e02248478137005e0a642294001800a000423f400b836a0132002c089012d000602483bb0002001402b80168003015c002800b0156003c000801f027a146400d8e60803f04f472c400fa16a015c05c8213043201ac13a83d48017015c002811d0092006c08b400580360014005802109ce01242ee80570eea049c62e805d01ee003c00f85108017001402b801b00b21594042850d0eea439c02d82d8800b00b40118049077642d47be8061000a3fc478f81031e4a00dc0058396805b01241dd90b50962015c011806101c6060c199808f008a1e64016824e804701e403980490142139c39180e51f16008c1db8803013200e40468e571e5a115c04f40a1800e1fe2010c0490041027e79380611a7900c6018881f00e100b605e803709e900ae04f802d0055027e6ab8f5701e63d3a04ec5c705920352046c08d00ce024a003c805000d011602281f48137046c0034099808a0a3204bcfcf000d02560228882812701142694091808a12da047c0450921023602283788117168400340898b1e001a043c0451179020602288ec805301140144013808a004a03ec04513f501ee02288a680f301141a64077808a2812038c045141501be0228b6e80d301145444065808a2552031c045139d017e2d1800680b316940034055808a2502029c0451509013e0228b72808701145bb403d808a2792019c04515b500c6022882f2281009e09c84ea803b012c456400b881a014c24080bd136e3cea002c057001635040a188591c42001401e846f1e620eda005c04500ae00c40878e21009e1b0485a8ab5017e3734788800b23a6439c08e80f709623a6406e8333069e093c791814b1df1002e23f800708f6443c00380570062043c710804f156a3c4485a8dcd0d82031c8e980eb1e6211ec72e8065044208b401383b900023af47958f33037a033413f804306da007404e800a8063001c02b80551c4201642c7847b006242d40d781b51b9a1694110822d046600cc0004059800e42bc847405581ea474a026c007012e30bc0268011186501360228007012e30bc01d806700ae42bc29a83b1069a3d0c2e380311c51012e02281ad0025012623d8006808f0c3c00340458102001a020d0af000d00fe03390d2806f14cc0034035820e1332019cebd0c2a3c42018c0ad00a1008608585dd004100be018845f05b100b606780e71abd009601280f901e2040c6a94025804a356c08f8d6280573d7c07f8d6a804b03ec07e8f52804334f40858f3701f23cca00fc0f31b1d006e29a8006803305940034015812e001a004c0691f35001e0038009235a032a004c0070032006c0b1800904a2001c00a8025089e011c29f809f00920cec02b8021024a0d7c00f860b0cb607740d88e6520e1009600a801b0012001c0ed81f1008e14fc04f80490232007e19d8163009a0aac160835f01c218c4376809b015e153c0478093012100560268007002a022a00dc00700121b2c023853f00fa000e0548002801301340038009003300fc00ac53f0d96011a004c00700120124022853f002a011c010853100f63c3c66380bb00560e140ed801922961c2c1218269021239ac6b440098012001c04f80b30a7e005402380210a6201e4663803b0122076c8c582de8013001c00480570042006c29f804700f601e409080768037022c044833b010a06a403e40098fca008400480158a7e011c0fc844e801306d40454007805a) (ReplayFast.packedGroup 1 0x57002a001c0018c03000a00040208915155d001e0208001000a000c00480070106))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26935 : (runProg 6 (evenMask 217) (s26935,get4 s26935 0) p26935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h100 h106 h108 h117 h119 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u115 := (R u120 (R u119 (R u117 Z2852 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2853 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2854 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2855 117) 119) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26935 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4490 u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z938 u20 20),Z5344,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1963,(R (R Z5781 u106 106) u115 115),Z1963,Z1963⟩,⟨Z3454,Z7061,Z3454,Z3454⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4704 u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z5434,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R (R Z2291 u76 76) u106 106) 108),Z6374,(R u108 (R (R Z2291 u76 76) u106 106) 108),(R u108 (R (R Z2291 u76 76) u106 106) 108)⟩,⟨Z3689,Z7290,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z428 65),(R Z5000 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R (R Z5544 u93 93) u106 106),Z1392,Z1392⟩,⟨(R u54 Z2573 54),(R Z6769 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z4060,Z7661,Z4060,Z4060⟩⟩,⟨⟨Z703,Z5239,Z703,Z703⟩,⟨(R u65 Z1703 65),(R Z5656 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z3022 57),Z6894,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1006 84),Z5364,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z2053 u56 56),Z5826,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3522,(R Z7132 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z290,(R Z4936 u127 127),Z290,Z290⟩,⟨(R u84 Z1225 84),(R Z5454 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2344 u125 125),(R Z6550 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3737,Z7383,Z3737,Z3737⟩⟩,⟨⟨(R Z491 u106 106),Z5027,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5579 u93 93) u115 115),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2635 u55 55),Z6812,(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z4099,(R Z7735 u28 28),Z4099,Z4099⟩⟩,⟨⟨(R u71 Z748 71),(R Z5263 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5679 u100 100) u127 127),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u108 Z3107 108),Z6926,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4590,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1022 84),Z5384,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2145,Z5962,Z2145,Z2145⟩,⟨Z3575,Z7182,Z3575,Z3575⟩⟩,⟨⟨(R u71 Z324 71),Z4955,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5493 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2413,Z6720,Z2413,Z2413⟩,⟨Z3789,Z7531,Z3789,Z3789⟩⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z5195,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨Z1568,Z5602,Z1568,Z1568⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6843 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨(R Z4216 u106 106),Z7771,(R Z4216 u106 106),(R Z4216 u106 106)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5298 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1822,(R Z5710 u106 106),Z1822,Z1822⟩,⟨Z3337,Z6983,Z3337,Z3337⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨Z88,Z4644,Z88,Z88⟩,⟨(R u54 Z1089 54),(R (R Z5411 u115 115) u127 127),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u108 Z2216 108),Z6114,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3620,(R Z7255 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z364 71),Z4980,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1362 u28 28),(R (R Z5521 u93 93) u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6745,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3864,Z7597,Z3864,Z3864⟩⟩,⟨⟨(R Z651 u93 93),Z5216,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1654 u128 128),Z5625,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2952 121),Z6866,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4267 u100 100),Z7834,(R Z4267 u100 100),(R Z4267 u100 100)⟩⟩,⟨⟨Z884,Z5325,Z884,Z884⟩,⟨(R u117 Z1903 117),(R Z5742 u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3385,Z7040,Z3385,Z3385⟩,(R Z4451 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4495 u100 100) u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,Z5350,Z943,Z943⟩,⟨(R Z1974 u118 118),(R Z5795 u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3475,(R Z7097 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4732 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R Z5438 u115 115),Z1182,Z1182⟩,⟨Z2295,Z6426,Z2295,Z2295⟩,⟨Z3696,Z7326,Z3696,Z3696⟩⟩,⟨⟨Z440,Z5010,Z440,Z440⟩,⟨Z1424,(R (R Z5554 u93 93) u115 115),Z1424,Z1424⟩,⟨Z2596,Z6774,Z2596,Z2596⟩,⟨Z4071,Z7676,Z4071,Z4071⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5247 u100 100),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1724,(R (R Z5662 u100 100) u127 127),Z1724,Z1724⟩,⟨(R u57 Z3032 57),Z6899,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4558 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1010 84),(R Z5368 u115 115),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u120 Z2072 120),(R Z5837 u127 127),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3546,Z7143,Z3546,Z3546⟩⟩,⟨⟨Z295,(R Z4940 u100 100),Z295,Z295⟩,⟨(R u57 Z1239 57),(R Z5465 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),Z6602,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3754,Z7495,Z3754,Z3754⟩⟩,⟨⟨(R u12 Z499 12),(R Z5035 u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u126 Z1539 126),(R (R Z5588 u100 100) u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2674,Z6820,Z2674,Z2674⟩,⟨Z4115,(R Z7742 u28 28),Z4115,Z4115⟩⟩,⟨⟨(R u16 (R u12 Z759 12) 16),(R Z5270 u106 106),(R u16 (R u12 Z759 12) 16),(R u16 (R u12 Z759 12) 16)⟩,⟨Z1773,(R Z5685 u100 100),Z1773,Z1773⟩,⟨(R u126 Z3206 126),Z6957,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4602 u115 115),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u53 53),Z5391,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5986,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3593,Z7221,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z335 7),Z4960,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1317,(R (R Z5502 u115 115) u127 127),Z1317,Z1317⟩,⟨Z2426,Z6731,Z2426,Z2426⟩,⟨Z3833,(R Z7568 u28 28),Z3833,Z3833⟩⟩,⟨⟨Z615,Z5200,Z615,Z615⟩,⟨Z1585,(R Z5609 u106 106),Z1585,Z1585⟩,⟨(R u120 (R u119 Z2914 119) 120),Z6849,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩,⟨Z4226,Z7782,Z4226,Z4226⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5306 u115 115) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1830,(R (R Z5716 u106 106) u127 127),Z1830,Z1830⟩,⟨Z3352,(R Z6994 u28 28),Z3352,Z3352⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4655 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R Z5420 u93 93),Z1108,Z1108⟩,⟨(R u108 Z2221 108),Z6138,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3644,Z7265,Z3644,Z3644⟩⟩,⟨⟨(R Z386 u80 80),Z4984,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1366 u28 28),(R (R Z5525 u93 93) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2491 108),Z6751,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3880,Z7612,Z3880,Z3880⟩⟩,⟨⟨(R u16 Z663 16),(R Z5222 u93 93),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5632,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2957 121),Z6875,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4276 u106 106)⟩,⟨⟨(R u84 Z892 84),(R Z5329 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1925,(R (R Z5760 u106 106) u127 127),Z1925,Z1925⟩,⟨Z3424,Z7045,Z3424,Z3424⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4515 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),(R Z5354 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1984 7),Z5805,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3500,Z7112,Z3500,Z3500⟩⟩,⟨⟨Z267,Z4924,Z267,Z267⟩,⟨(R Z1206 u56 56),(R (R Z5444 u100 100) u106 106),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6498,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3713,Z7340,Z3713,Z3713⟩⟩,⟨⟨(R u12 Z456 12),(R Z5014 u106 106),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u84 Z1431 84),(R Z5560 u93 93),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2611 u118 118),(R Z6796 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨(R Z4082 u106 106),(R Z7692 u28 28),(R Z4082 u106 106),(R Z4082 u106 106)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5253 u100 100) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1736,(R (R Z5666 u100 100) u106 106),Z1736,Z1736⟩,⟨(R u121 Z3048 121),Z6911,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4331 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4567 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1014 84),(R Z5374 u106 106),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u57 Z2086 57),(R Z5845 u115 115),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3563,Z7153,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z302 7),Z4945,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u57 Z1250 57),(R (R Z5472 u106 106) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2390 126),Z6634,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3759,Z7510,Z3759,Z3759⟩⟩,⟨⟨Z538,(R Z5041 u127 127),Z538,Z538⟩,⟨(R u126 Z1545 126),(R Z5592 u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u120 (R u84 Z2705 84) 120),Z6827,(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,⟨Z4196,(R Z7748 u28 28),Z4196,Z4196⟩⟩,⟨⟨(R u16 Z772 16),Z5277,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1789,(R Z5691 u100 100),Z1789,Z1789⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6965,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,(R Z4390 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4618 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z5397,Z1076,Z1076⟩,⟨Z2202,Z6002,Z2202,Z2202⟩,⟨Z3609,Z7242,Z3609,Z3609⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4968 u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1331,(R (R Z5511 u93 93) u106 106),Z1331,Z1331⟩,⟨Z2440,Z6736,Z2440,Z2440⟩,⟨Z3841,Z7582,Z3841,Z3841⟩⟩,⟨⟨Z625,(R Z5207 u127 127),Z625,Z625⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5615 u106 106),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u57 Z2940 57),Z6854,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4247,Z7800,Z4247,Z4247⟩⟩,⟨⟨(R u65 Z851 65),(R Z5315 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1840 u44 44),Z5730,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z3372,Z7001,Z3372,Z3372⟩,(R Z4429 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4675 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1119,(R Z5424 u93 93),Z1119,Z1119⟩,⟨(R u108 Z2225 108),Z6178,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3653,Z7272,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z401 1),(R Z4990 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1375,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1375,Z1375⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6756,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3885,Z7637,Z3885,Z3885⟩⟩,⟨⟨Z686,(R Z5227 u93 93),Z686,Z686⟩,⟨(R u1 Z1672 1),Z5641,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6885,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4291⟩,⟨⟨(R u84 Z903 84),(R Z5334 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1937,(R (R Z5767 u106 106) u127 127),Z1937,Z1937⟩,⟨Z3430,Z7050,Z3430,Z3430⟩,(R (R Z4474 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4528,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R (R Z5358 u100 100) u115 115),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1995 7),(R Z5816 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3506,(R Z7128 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z271,Z4930,Z271,Z271⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5448 u100 100),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2323,(R Z6534 u28 28),Z2323,Z2323⟩,⟨Z3719,(R Z7357 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z5020 u106 106) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1443 u76 76),(R Z5570 u93 93),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2623,(R Z6808 u28 28),Z2623,Z2623⟩,⟨Z4088,Z7712,Z4088,Z4088⟩⟩,⟨⟨(R u7 Z725 7),Z5259,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5672 u100 100),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6922 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4352 u115 115)⟩⟩,⟨⟨⟨Z35,(R Z4583 u106 106),Z35,Z35⟩,⟨(R u84 Z1018 84),(R Z5380 u106 106),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u121 Z2123 121),(R Z5862 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3569,Z7161,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z317 7),(R Z4951 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),Z5482,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,Z6714,Z2404,Z2404⟩,⟨Z3775,Z7520,Z3775,Z3775⟩⟩,⟨⟨(R Z544 u76 76),(R Z5049 u115 115),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1554,(R Z5598 u106 106),Z1554,Z1554⟩,⟨(R u119 (R u117 Z2758 117) 119),(R Z6839 u28 28),(R u119 (R u117 Z2758 117) 119),(R u119 (R u117 Z2758 117) 119)⟩,⟨(R Z4208 u100 100),(R Z7754 u28 28),(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩,⟨⟨(R u16 Z782 16),Z5290,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R Z5697 u100 100) u127 127),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨Z3318,Z6976,Z3318,Z3318⟩,(R (R Z4403 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4624,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5403 u115 115),Z1082,Z1082⟩,⟨Z2209,Z6030,Z2209,Z2209⟩,⟨Z3614,(R Z7250 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4973 u93 93),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨Z1340,(R Z5515 u93 93),Z1340,Z1340⟩,⟨(R (R Z2452 u103 103) u127 127),Z6740,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3860,(R Z7591 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R Z646 u93 93),Z5211,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5619,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2947 57),Z6860,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4260 u93 93),Z7815,(R Z4260 u93 93),(R Z4260 u93 93)⟩⟩,⟨⟨Z859,Z5319,Z859,Z859⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨Z3378,Z7016,Z3378,Z3378⟩,Z4439⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4691 u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1127 u118 118),(R (R Z5430 u93 93) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2241,Z6206,Z2241,Z2241⟩,⟨Z3661,Z7278,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z421 65),(R Z4994 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1388,(R Z5540 u93 93),Z1388,Z1388⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6761,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z4055,(R Z7647 u28 28),Z4055,Z4055⟩⟩,⟨⟨(R Z699 u80 80),(R Z5235 u100 100),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1695 65),(R Z5652 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z3018,Z6890,Z3018,Z3018⟩,(R Z4296 u115 115)⟩,⟨⟨Z908,(R Z5340 u100 100),Z908,Z908⟩,⟨Z1954,(R (R Z5773 u106 106) u127 127),Z1954,Z1954⟩,⟨Z3446,Z7056,Z3446,Z3446⟩,(R Z4480 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4491 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z940 u20 20),Z5345,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1965,(R (R (R Z5782 u106 106) u115 115) u127 127),Z1965,Z1965⟩,⟨Z3456,Z7062,Z3456,Z3456⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4707 u115 115) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z5435,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),Z6382,(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2292 u76 76) u100 100) u106 106) 108)⟩,⟨Z3690,Z7314,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5001 u100 100) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R (R Z5545 u93 93) u106 106),Z1393,Z1393⟩,⟨Z2576,Z6770,Z2576,Z2576⟩,⟨Z4063,Z7667,Z4063,Z4063⟩⟩,⟨⟨(R Z704 u80 80),Z5240,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1704 65),(R Z5657 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z3029 57),Z6895,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4548,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1007 84),Z5365,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2054 u56 56),(R Z5827 u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3524,(R Z7135 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z292,Z4937,Z292,Z292⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5457,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2345 u125 125),(R Z6562 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3739,Z7385,Z3739,Z3739⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z5029,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z5580 u93 93) u115 115) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2666,Z6813,Z2666,Z2666⟩,⟨Z4100,(R Z7736 u28 28),Z4100,Z4100⟩⟩,⟨⟨(R u71 Z749 71),Z5266,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R Z5680 u100 100),Z1765,Z1765⟩,⟨(R u108 Z3117 108),(R Z6949 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4592,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5385 u115 115),Z1023,Z1023⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5974,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3579,(R Z7217 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z327 71),(R Z4956 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5494 u115 115),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2418,Z6722,Z2418,Z2418⟩,⟨Z3800,Z7532,Z3800,Z3800⟩⟩,⟨⟨(R u16 (R u12 Z557 12) 16),(R Z5196 u100 100),(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨Z1574,Z5606,Z1574,Z1574⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6845 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z4218,Z7774,Z4218,Z4218⟩⟩,⟨⟨(R u1 Z825 1),Z5301,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1824,(R Z5711 u106 106),Z1824,Z1824⟩,⟨Z3339,Z6986,Z3339,Z3339⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4646 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),(R Z5417 u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 Z2217 108),Z6118,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3632,Z7258,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z366 71),(R Z4981 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5522 u93 93) u100 100) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2481 108),Z6746,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3866,Z7598,Z3866,Z3866⟩⟩,⟨⟨Z652,(R Z5217 u115 115),Z652,Z652⟩,⟨(R (R Z1655 u80 80) u128 128),Z5626,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u121 Z2953 121),Z6867,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4271⟩,⟨⟨(R Z885 u20 20),(R Z5326 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u117 Z1905 117),(R Z5745 u115 115),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z3386,Z7041,Z3386,Z3386⟩,(R Z4452 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4506 u100 100),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z945 84),(R Z5351 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1975 u118 118),(R Z5797 u115 115),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3489,Z7101,Z3489,Z3489⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4921,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1184,Z5441,Z1184,Z1184⟩,⟨Z2308,Z6442,Z2308,Z2308⟩,⟨Z3707,(R Z7333 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z446,(R Z5011 u127 127),Z446,Z446⟩,⟨(R u84 Z1425 84),(R Z5557 u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2602,Z6777,Z2602,Z2602⟩,⟨(R Z4074 u100 100),(R Z7688 u28 28),(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R Z5248 u100 100) u106 106),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1726,(R (R Z5663 u100 100) u106 106),Z1726,Z1726⟩,⟨(R u57 Z3033 57),Z6901,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4559 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1011 84),Z5371,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u120 Z2076 120),(R Z5838 u115 115),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3547,Z7145,Z3547,Z3547⟩⟩,⟨⟨Z296,Z4941,Z296,Z296⟩,⟨(R u57 Z1242 57),(R Z5466 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2382 126),Z6610,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3756,(R Z7502 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u12 Z503 12),Z5036,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1541 126),(R Z5589 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2680,Z6822,Z2680,Z2680⟩,⟨Z4116,(R Z7743 u28 28),Z4116,Z4116⟩⟩,⟨⟨(R u16 (R u12 Z769 12) 16),(R Z5271 u106 106),(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1779,(R (R Z5686 u100 100) u127 127),Z1779,Z1779⟩,⟨(R u126 Z3209 126),Z6959,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R Z4383 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4603 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u53 53),(R Z5392 u115 115),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z5990 u28 28),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3595,Z7231,Z3595,Z3595⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4965 u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1322,(R Z5508 u127 127),Z1322,Z1322⟩,⟨Z2428,Z6732,Z2428,Z2428⟩,⟨Z3835,Z7569,Z3835,Z3835⟩⟩,⟨⟨Z620,Z5201,Z620,Z620⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5610 u106 106),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u120 Z2923 120),Z6850,(R u120 Z2923 120),(R u120 Z2923 120)⟩,⟨Z4230,Z7784,Z4230,Z4230⟩⟩,⟨⟨(R u65 Z845 65),(R Z5312 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R Z5720 u115 115),Z1831,Z1831⟩,⟨Z3353,(R Z6995 u28 28),Z3353,Z3353⟩,(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4667,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1110,(R (R Z5421 u93 93) u106 106),Z1110,Z1110⟩,⟨(R u108 Z2222 108),Z6142,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3645,Z7267,Z3645,Z3645⟩⟩,⟨⟨Z387,Z4985,Z387,Z387⟩,⟨Z1370,(R (R Z5526 u93 93) u100 100),Z1370,Z1370⟩,⟨(R (R Z2504 u80 80) u128 128),Z6752,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3881,Z7620,Z3881,Z3881⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5223 u93 93) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,Z5636,Z1659,Z1659⟩,⟨(R u121 Z2961 121),Z6876,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4279⟩,⟨⟨(R u84 Z894 84),(R Z5331 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1928,(R Z5761 u106 106),Z1928,Z1928⟩,⟨Z3425,Z7046,Z3425,Z3425⟩,(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4518,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),(R Z5355 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1986 7),(R Z5806 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3501,(R Z7118 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z268,Z4926,Z268,Z268⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5445 u100 100),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6506,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3715,Z7347,Z3715,Z3715⟩⟩,⟨⟨Z459,(R Z5015 u106 106),Z459,Z459⟩,⟨Z1433,(R Z5564 u93 93),Z1433,Z1433⟩,⟨(R Z2612 u118 118),Z6800,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨(R Z4083 u106 106),(R Z7695 u28 28),(R Z4083 u106 106),(R Z4083 u106 106)⟩⟩,⟨⟨(R u7 Z720 7),(R Z5256 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,(R (R (R Z5667 u100 100) u106 106) u115 115),Z1744,Z1744⟩,⟨(R u121 Z3060 121),Z6918,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4347⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4568 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1015 84),(R Z5375 u106 106),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u57 Z2089 57),(R (R Z5846 u115 115) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3564,Z7156,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z309 7),Z4946,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1265 121),(R Z5476 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2394 126),Z6646,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3760,(R Z7512 u28 28),Z3760,Z3760⟩⟩,⟨⟨(R Z540 u76 76),(R Z5042 u115 115),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1546 126),(R (R Z5593 u100 100) u115 115),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u84 Z2707 84),Z6831,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨(R Z4199 u93 93),(R Z7749 u28 28),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩,⟨⟨(R u16 Z774 16),(R Z5280 u115 115),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1790,(R (R Z5692 u100 100) u127 127),Z1790,Z1790⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6972 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4619 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,(R Z5398 u115 115),Z1077,Z1077⟩,⟨Z2204,Z6006,Z2204,Z2204⟩,⟨Z3610,Z7246,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4969 u93 93) u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1336,(R Z5512 u93 93),Z1336,Z1336⟩,⟨(R (R Z2448 u103 103) u127 127),Z6737,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3854,(R Z7588 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z629,(R Z5208 u93 93),Z629,Z629⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5616 u106 106) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2941 57),Z6856,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4248,Z7801,Z4248,Z4248⟩⟩,⟨⟨(R u65 Z853 65),Z5316,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1843 u44 44),(R Z5731 u127 127),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z3373,Z7003,Z3373,Z3373⟩,(R Z4430 u106 106)⟩⟩,⟨⟨⟨Z141,Z4686,Z141,Z141⟩,⟨(R Z1124 u118 118),(R Z5425 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2233,Z6190,Z2233,Z2233⟩,⟨Z3654,Z7273,Z3654,Z3654⟩⟩,⟨⟨(R u1 Z402 1),(R Z4991 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1377,(R (R Z5532 u93 93) u106 106),Z1377,Z1377⟩,⟨(R u121 Z2541 121),Z6757,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3886,Z7641,Z3886,Z3886⟩⟩,⟨⟨Z687,(R Z5228 u93 93),Z687,Z687⟩,⟨(R u65 Z1689 65),(R Z5642 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6887,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4292⟩,⟨⟨(R u84 Z904 84),(R (R Z5335 u93 93) u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u54 Z1940 54),(R Z5768 u106 106),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3441,Z7051,Z3441,Z3441⟩,(R (R Z4476 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4530,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1003 84),(R Z5361 u100 100),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2030,Z5817,Z2030,Z2030⟩,⟨Z3517,(R Z7129 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z287,Z4931,Z287,Z287⟩,⟨Z1222,(R (R Z5449 u100 100) u115 115),Z1222,Z1222⟩,⟨Z2336,(R Z6538 u28 28),Z2336,Z2336⟩,⟨Z3722,Z7364,Z3722,Z3722⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z5021,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1459,(R (R Z5571 u93 93) u127 127),Z1459,Z1459⟩,⟨Z2629,Z6809,Z2629,Z2629⟩,⟨Z4091,Z7720,Z4091,Z4091⟩⟩,⟨⟨(R u71 Z742 71),Z5260,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1761 u100 100),(R Z5674 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6923,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4584 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1019 84),(R (R Z5381 u106 106) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2125 121),(R (R Z5868 u115 115) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3570,Z7165,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z318 71),(R Z4952 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),Z5486,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,Z6715,Z2407,Z2407⟩,⟨Z3776,(R Z7525 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z545,(R Z5056 u127 127),Z545,Z545⟩,⟨Z1557,Z5599,Z1557,Z1557⟩,⟨(R u119 (R u117 Z2761 117) 119),(R Z6840 u28 28),(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,⟨Z4212,(R Z7756 u28 28),Z4212,Z4212⟩⟩,⟨⟨Z811,(R Z5291 u127 127),Z811,Z811⟩,⟨(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R Z5700 u100 100) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115)⟩,⟨Z3319,Z6979,Z3319,Z3319⟩,(R (R Z4404 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4627,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u54 Z1083 54),Z5406,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z2210 u44 44),Z6074,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3615,(R Z7251 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z344 7),(R Z4977 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R (R Z5516 u93 93) u115 115),Z1341,Z1341⟩,⟨(R (R Z2453 u103 103) u127 127),Z6741,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,⟨Z3861,(R Z7592 u28 28),Z3861,Z3861⟩⟩,⟨⟨Z647,Z5213,Z647,Z647⟩,⟨Z1633,(R Z5620 u115 115),Z1633,Z1633⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6861,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4263,Z7818,Z4263,Z4263⟩⟩,⟨⟨Z864,Z5320,Z864,Z864⟩,⟨(R Z1894 u53 53),(R Z5737 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z3380,Z7024,Z3380,Z3380⟩,Z4443⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4692 u127 127),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1128 u118 118),(R Z5431 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2274 108),Z6214,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3663,Z7280,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z422 65),(R Z4995 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1389,(R (R Z5541 u93 93) u127 127),Z1389,Z1389⟩,⟨Z2560,Z6762,Z2560,Z2560⟩,⟨Z4056,(R Z7650 u28 28),Z4056,Z4056⟩⟩,⟨⟨(R Z700 u80 80),Z5236,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5653 u100 100) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3019 57),(R Z6891 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4306⟩,⟨⟨Z915,Z5341,Z915,Z915⟩,⟨Z1955,(R (R Z5774 u106 106) u115 115),Z1955,Z1955⟩,⟨Z3447,Z7057,Z3447,Z3447⟩,(R Z4482 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4492 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z5346,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1968,(R (R Z5788 u106 106) u127 127),Z1968,Z1968⟩,⟨Z3458,(R Z7085 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4708 u115 115) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5436,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),Z6394,(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3691,(R Z7322 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z431 65),(R Z5002 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1421,(R (R Z5549 u93 93) u106 106),Z1421,Z1421⟩,⟨(R u54 Z2579 54),Z6772,(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨(R Z4067 u93 93),Z7673,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z705,Z5245,Z705,Z705⟩,⟨Z1712,(R (R Z5658 u100 100) u115 115),Z1712,Z1712⟩,⟨(R u57 Z3030 57),Z6896,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4555 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1008 84),Z5366,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2055 u56 56),(R Z5830 u115 115),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3531,Z7138,Z3531,Z3531⟩⟩,⟨⟨Z293,(R Z4938 u93 93),Z293,Z293⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5458,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2346 u125 125),Z6574,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3741,(R Z7491 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z493,Z5030,Z493,Z493⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5586 u93 93) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2668,Z6816,Z2668,Z2668⟩,⟨(R Z4102 u115 115),(R Z7739 u28 28),(R Z4102 u115 115),(R Z4102 u115 115)⟩⟩,⟨⟨(R u71 Z751 71),(R Z5267 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1768,(R Z5681 u100 100),Z1768,Z1768⟩,⟨(R Z3119 u128 128),Z6950,(R Z3119 u128 128),(R Z3119 u128 128)⟩,(R Z4372 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4596,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R Z5389 u127 127),Z1044,Z1044⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5978,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3589,Z7218,Z3589,Z3589⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),Z4958,(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5498 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2420,Z6724,Z2420,Z2420⟩,⟨Z3823,Z7533,Z3823,Z3823⟩⟩,⟨⟨Z599,Z5197,Z599,Z599⟩,⟨Z1578,(R Z5607 u127 127),Z1578,Z1578⟩,⟨(R u120 (R u119 Z2910 119) 120),(R Z6846 u28 28),(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩,⟨Z4220,Z7776,Z4220,Z4220⟩⟩,⟨⟨(R u1 Z827 1),(R Z5302 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1825,(R (R Z5712 u106 106) u115 115),Z1825,Z1825⟩,⟨Z3341,Z6990,Z3341,Z3341⟩,(R (R Z4420 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4648 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R Z5418 u93 93),Z1103,Z1103⟩,⟨(R u108 Z2219 108),Z6126,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3633,Z7259,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z367 71),Z4982,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),(R (R Z5523 u93 93) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2482,Z6748,Z2482,Z2482⟩,⟨Z3868,Z7599,Z3868,Z3868⟩⟩,⟨⟨(R u16 Z653 16),Z5220,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R (R Z1656 u80 80) u128 128),Z5630,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2955 121),Z6869,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4274 u106 106)⟩,⟨⟨(R Z887 u20 20),(R Z5327 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1919 u103 103),(R Z5752 u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z3388,(R Z7043 u28 28),Z3388,Z3388⟩,Z4461⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4508 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z969 u87 87) u115 115),(R Z5352 u100 100),(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R Z1976 u118 118),Z5800,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3491,Z7102,Z3491,Z3491⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4922,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),(R Z5442 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2310,Z6470,Z2310,Z2310⟩,⟨Z3708,Z7337,Z3708,Z3708⟩⟩,⟨⟨(R u12 Z452 12),(R Z5012 u106 106),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1427,(R (R Z5558 u93 93) u127 127),Z1427,Z1427⟩,⟨(R Z2607 u118 118),Z6794,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨(R Z4076 u100 100),(R Z7690 u28 28),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5249 u100 100),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1729,(R (R Z5664 u100 100) u106 106),Z1729,Z1729⟩,⟨(R u57 Z3034 57),Z6905,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4327⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4562 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1012 84),(R Z5372 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z2078 u100 100) u103 103),Z5841,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3548,Z7150,Z3548,Z3548⟩⟩,⟨⟨Z297,(R Z4942 u106 106),Z297,Z297⟩,⟨(R u57 Z1245 57),(R Z5467 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2384 126),Z6622,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3757,Z7503,Z3757,Z3757⟩⟩,⟨⟨Z519,(R Z5037 u115 115),Z519,Z519⟩,⟨(R u126 Z1542 126),(R Z5590 u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2692 u20 20) u56 56),Z6823,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨(R Z4119 u127 127),(R Z7745 u28 28),(R Z4119 u127 127),(R Z4119 u127 127)⟩⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z5275 u106 106),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1787,(R Z5687 u100 100),Z1787,Z1787⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6961 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,(R (R Z4384 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4614,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1056 117),Z5395,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2189,Z5994,Z2189,Z2189⟩,⟨Z3596,Z7232,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z337 7),(R Z4966 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1326,(R (R Z5509 u93 93) u100 100),Z1326,Z1326⟩,⟨Z2431,Z6734,Z2431,Z2431⟩,⟨Z3837,Z7572,Z3837,Z3837⟩⟩,⟨⟨Z621,Z5202,Z621,Z621⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5611 u106 106),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R u120 (R Z2930 u118 118) 120) u128 128),Z6851,(R (R u120 (R Z2930 u118 118) 120) u128 128),(R (R u120 (R Z2930 u118 118) 120) u128 128)⟩,⟨Z4232,Z7794,Z4232,Z4232⟩⟩,⟨⟨(R u65 Z847 65),(R Z5313 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1834,Z5723,Z1834,Z1834⟩,⟨Z3357,(R Z6996 u28 28),Z3357,Z3357⟩,Z4427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5422 u93 93),Z1114,Z1114⟩,⟨(R u108 Z2223 108),Z6146,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3649,Z7269,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z392 1),(R Z4986 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R (R (R Z5527 u93 93) u100 100) u115 115),Z1372,Z1372⟩,⟨Z2507,Z6753,Z2507,Z2507⟩,⟨Z3882,(R Z7633 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z684,(R Z5224 u93 93),Z684,Z684⟩,⟨(R u1 Z1663 1),(R Z5637 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2962 121),Z6881,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4282⟩,⟨⟨(R u84 Z901 84),(R Z5332 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,(R Z5762 u106 106),Z1931,Z1931⟩,⟨Z3427,Z7047,Z3427,Z3427⟩,(R Z4470 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4520,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1000 84),(R Z5356 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1990 7),(R Z5809 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3503,Z7122,Z3503,Z3503⟩⟩,⟨⟨Z269,(R Z4927 u106 106),Z269,Z269⟩,⟨(R u84 Z1219 84),(R Z5446 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6514,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3716,(R Z7355 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z472,(R (R Z5016 u106 106) u115 115),Z472,Z472⟩,⟨(R u84 Z1435 84),(R Z5566 u93 93),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2616,Z6804,Z2616,Z2616⟩,⟨(R Z4084 u106 106),Z7699,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5257 u100 100) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R (R Z5670 u100 100) u106 106),Z1757,Z1757⟩,⟨Z3071,Z6919,Z3071,Z3071⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4571 u106 106) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1016 84),(R Z5376 u106 106),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u57 Z2095 57),(R Z5855 u115 115),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3566,Z7158,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z315 7),(R Z4947 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),(R Z5480 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2401,Z6682,Z2401,Z2401⟩,⟨Z3762,Z7513,Z3762,Z3762⟩⟩,⟨⟨(R Z541 u76 76),Z5045,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R Z1547 u93 93),(R Z5596 u100 100),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u120 (R u84 Z2710 84) 120),Z6833,(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,⟨(R Z4200 u93 93),(R Z7751 u28 28),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z5283,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨Z1791,(R (R Z5693 u100 100) u115 115),Z1791,Z1791⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6973,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4620 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1079,Z5401,Z1079,Z1079⟩,⟨Z2206,Z6010,Z2206,Z2206⟩,⟨Z3611,(R Z7248 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z341 7),(R Z4971 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1337,(R Z5513 u93 93),Z1337,Z1337⟩,⟨(R Z2449 u103 103),(R Z6738 u28 28),(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3858,(R Z7589 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z632,Z5209,Z632,Z632⟩,⟨Z1606,Z5617,Z1606,Z1606⟩,⟨(R u57 Z2945 57),Z6857,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4255,Z7806,Z4255,Z4255⟩⟩,⟨⟨(R u65 Z854 65),(R Z5317 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1844 u44 44),Z5732,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3375,Z7006,Z3375,Z3375⟩,(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4687,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R Z1125 u118 118),(R (R Z5426 u93 93) u115 115),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2234,(R Z6194 u28 28),Z2234,Z2234⟩,⟨Z3656,Z7275,Z3656,Z3656⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4992 u100 100) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,(R Z5534 u93 93),Z1379,Z1379⟩,⟨(R u121 Z2542 121),Z6758,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z3927 u100 100),(R Z7645 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩,⟨⟨Z695,(R Z5233 u93 93),Z695,Z695⟩,⟨(R u65 Z1692 65),(R Z5645 u115 115),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6888,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4294 u115 115)⟩,⟨⟨(R u84 Z905 84),(R Z5338 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1951,(R (R Z5769 u106 106) u115 115),Z1951,Z1951⟩,⟨Z3443,Z7054,Z3443,Z3443⟩,(R Z4477 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4532,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1004 84),(R (R Z5362 u100 100) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2041,(R Z5822 u127 127),Z2041,Z2041⟩,⟨Z3519,(R Z7130 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z288,(R Z4932 u115 115),Z288,Z288⟩,⟨(R u120 Z1223 120),(R Z5452 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2339,(R Z6542 u28 28),Z2339,Z2339⟩,⟨Z3733,Z7375,Z3733,Z3733⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z5022,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1461,(R Z5575 u93 93),Z1461,Z1461⟩,⟨Z2633,Z6810,Z2633,Z2633⟩,⟨Z4094,(R Z7733 u28 28),Z4094,Z4094⟩⟩,⟨⟨(R u71 Z745 71),Z5261,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5675 u100 100) u115 115),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6924,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,Z4363⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4586 u106 106) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1020 84),Z5382,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u121 Z2126 121),Z5954,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3572,Z7170,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z319 71),Z4953,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1282 u93 93),(R Z5487 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2409,Z6717,Z2409,Z2409⟩,⟨Z3784,(R Z7526 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z5193,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨Z1560,Z5600,Z1560,Z1560⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6841 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨(R Z4214 u106 106),(R Z7761 u28 28),(R Z4214 u106 106),(R Z4214 u106 106)⟩⟩,⟨⟨(R u1 Z814 1),Z5296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1819,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1819,Z1819⟩,⟨Z3326,Z6980,Z3326,Z3326⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4631 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1086 54),(R Z5407 u127 127),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z2212 u44 44),Z6078,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3616,(R Z7252 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4978 u93 93) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R Z5519 u93 93),Z1358,Z1358⟩,⟨Z2454,Z6742,Z2454,Z2454⟩,⟨Z3862,(R Z7594 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z649 u93 93),Z5214,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1637,Z5623,Z1637,Z1637⟩,⟨(R u121 Z2949 121),Z6863,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4264,Z7820,Z4264,Z4264⟩⟩,⟨⟨Z873,Z5321,Z873,Z873⟩,⟨(R Z1897 u53 53),(R Z5738 u115 115),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3382,Z7025,Z3382,Z3382⟩,Z4447⟩⟩,⟨⟨⟨Z194,(R Z4702 u115 115),Z194,Z194⟩,⟨(R u7 Z1132 7),Z5432,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R (R Z2289 u100 100) u106 106) 108),Z6226,(R u108 (R (R Z2289 u100 100) u106 106) 108),(R u108 (R (R Z2289 u100 100) u106 106) 108)⟩,⟨Z3666,Z7281,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z424 65),(R Z4996 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,(R (R Z5542 u93 93) u106 106),Z1390,Z1390⟩,⟨(R u54 Z2566 54),Z6766,(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z4058,Z7654,Z4058,Z4058⟩⟩,⟨⟨(R Z701 u80 80),(R Z5237 u106 106),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1700 65),(R Z5654 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z3020 57),Z6892,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4307⟩,⟨⟨Z917,(R Z5342 u106 106),Z917,Z917⟩,⟨Z1957,(R Z5777 u106 106),Z1957,Z1957⟩,⟨Z3451,Z7059,Z3451,Z3451⟩,(R Z4486 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4494 u100 100) u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R Z5347 u115 115),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1971 u118 118),Z5790,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3472,Z7090,Z3472,Z3472⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5437,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R Z6410 u28 28),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2294 u76 76) u100 100) u106 106) 108)⟩,⟨Z3692,Z7323,Z3692,Z3692⟩⟩,⟨⟨Z436,Z5006,Z436,Z436⟩,⟨(R u84 Z1422 84),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2584 u58 58),Z6773,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨(R Z4068 u93 93),Z7675,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5246 u127 127),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1723,(R Z5661 u100 100),Z1723,Z1723⟩,⟨(R u57 Z3031 57),Z6898,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4556 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1009 84),Z5367,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u120 Z2070 120),(R (R Z5831 u115 115) u127 127),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3545,Z7139,Z3545,Z3545⟩⟩,⟨⟨Z294,Z4939,Z294,Z294⟩,⟨(R u120 Z1228 120),(R Z5463 u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2347 u125 125),Z6582,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3750,Z7492,Z3750,Z3750⟩⟩,⟨⟨(R u12 Z496 12),Z5034,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5587 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2669,Z6818,Z2669,Z2669⟩,⟨(R Z4103 u115 115),(R Z7741 u28 28),(R Z4103 u115 115),(R Z4103 u115 115)⟩⟩,⟨⟨(R Z754 u80 80),(R Z5269 u106 106),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1771,(R (R Z5682 u100 100) u115 115),Z1771,Z1771⟩,⟨(R u126 Z3205 126),Z6953,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4374 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4598,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u53 53),Z5390,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5982,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3591,Z7220,Z3591,Z3591⟩⟩,⟨⟨Z334,Z4959,Z334,Z334⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5501 u115 115),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2423,Z6725,Z2423,Z2423⟩,⟨Z3830,Z7537,Z3830,Z3830⟩⟩,⟨⟨Z609,(R Z5198 u106 106),Z609,Z609⟩,⟨Z1579,(R Z5608 u106 106),Z1579,Z1579⟩,⟨(R u120 (R u119 Z2911 119) 120),Z6848,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩,⟨Z4224,Z7777,Z4224,Z4224⟩⟩,⟨⟨(R u65 Z840 65),(R Z5305 u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,(R Z5715 u106 106),Z1828,Z1828⟩,⟨Z3351,(R Z6993 u28 28),Z3351,Z3351⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4654 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,(R (R Z5419 u93 93) u100 100),Z1107,Z1107⟩,⟨(R u108 Z2220 108),(R Z6130 u28 28),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3642,Z7263,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z370 71),Z4983,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R (R Z5524 u93 93) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 Z2485 108),Z6750,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3875,Z7609,Z3875,Z3875⟩⟩,⟨⟨(R u16 Z654 16),(R Z5221 u127 127),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5631 u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2956 121),Z6871,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4275 u106 106)⟩,⟨⟨(R u84 Z891 84),(R (R Z5328 u93 93) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1924,(R (R Z5756 u106 106) u115 115),Z1924,Z1924⟩,⟨Z3390,Z7044,Z3390,Z3390⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4510 u100 100) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),(R (R Z5353 u100 100) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),(R Z5802 u115 115),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3498,(R Z7108 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z247,(R Z4923 u93 93),Z247,Z247⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5443 u100 100),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2313,(R Z6494 u28 28),Z2313,Z2313⟩,⟨Z3710,Z7338,Z3710,Z3710⟩⟩,⟨⟨(R u12 Z453 12),(R Z5013 u106 106),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u84 Z1429 84),(R Z5559 u93 93),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2608 u118 118),Z6795,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z4079,(R Z7691 u28 28),Z4079,Z4079⟩⟩,⟨⟨(R u7 Z716 7),(R Z5252 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,(R (R Z5665 u100 100) u106 106),Z1735,Z1735⟩,⟨(R u121 Z3047 121),Z6910,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4564 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1013 84),(R Z5373 u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2083,(R Z5842 u127 127),Z2083,Z2083⟩,⟨Z3550,Z7152,Z3550,Z3550⟩⟩,⟨⟨Z298,Z4944,Z298,Z298⟩,⟨(R u57 Z1248 57),(R (R Z5468 u106 106) u115 115),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2388 126),Z6630,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3758,Z7506,Z3758,Z3758⟩⟩,⟨⟨Z535,Z5040,Z535,Z535⟩,⟨(R u126 Z1544 126),(R Z5591 u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u120 Z2703 120),Z6824,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z4192,(R Z7746 u28 28),Z4192,Z4192⟩⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R (R Z5276 u106 106) u127 127),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨Z1788,(R (R Z5688 u100 100) u115 115),Z1788,Z1788⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6962,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5396 u127 127),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2200,Z5998,Z2200,Z2200⟩,⟨Z3608,Z7241,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4967 u93 93) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1328,(R Z5510 u93 93),Z1328,Z1328⟩,⟨Z2434,Z6735,Z2434,Z2434⟩,⟨Z3840,(R Z7578 u28 28),Z3840,Z3840⟩⟩,⟨⟨Z623,Z5206,Z623,Z623⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5612 u106 106) u115 115),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u57 Z2939 57),Z6853,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4235 u115 115),Z7798,(R Z4235 u115 115),(R Z4235 u115 115)⟩⟩,⟨⟨(R u65 Z849 65),Z5314,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1837,Z5726,Z1837,Z1837⟩,⟨Z3359,(R Z6999 u28 28),Z3359,Z3359⟩,Z4428⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,(R Z5423 u93 93),Z1116,Z1116⟩,⟨(R u108 Z2224 108),Z6162,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3651,Z7270,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z398 1),Z4989,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R (R Z5530 u93 93) u100 100),Z1373,Z1373⟩,⟨(R u57 Z2509 57),(R Z6754 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3883,Z7634,Z3883,Z3883⟩⟩,⟨⟨Z685,(R (R Z5225 u93 93) u106 106),Z685,Z685⟩,⟨(R u1 Z1666 1),(R Z5638 u115 115),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2963 121),Z6884,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4283⟩,⟨⟨(R u84 Z902 84),(R Z5333 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u54 Z1934 54),(R Z5766 u106 106),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z3428,Z7048,Z3428,Z3428⟩,(R Z4472 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4523,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),(R Z5357 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),(R (R Z5810 u115 115) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3505,Z7123,Z3505,Z3505⟩⟩,⟨⟨Z270,Z4929,Z270,Z270⟩,⟨(R u84 Z1220 84),(R Z5447 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6526,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3718,(R Z7356 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z483,(R Z5019 u106 106),Z483,Z483⟩,⟨(R u84 Z1438 84),(R (R Z5567 u93 93) u115 115),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2621,Z6806,Z2621,Z2621⟩,⟨Z4087,Z7703,Z4087,Z4087⟩⟩,⟨⟨(R u7 Z723 7),(R Z5258 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R (R Z5671 u100 100) u106 106) u127 127),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z6920,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4582 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),(R (R Z5377 u106 106) u115 115),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u121 Z2121 121),(R (R Z5856 u115 115) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3568,Z7160,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z316 7),Z4950,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1271 121),Z5481,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2402,Z6713,Z2402,Z2402⟩,⟨Z3763,Z7516,Z3763,Z3763⟩⟩,⟨⟨(R Z543 u76 76),(R Z5046 u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1553,(R (R Z5597 u100 100) u127 127),Z1553,Z1553⟩,⟨(R u119 (R u117 Z2757 117) 119),Z6837,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,⟨(R Z4206 u100 100),(R Z7752 u28 28),(R Z4206 u100 100),(R Z4206 u100 100)⟩⟩,⟨⟨(R u16 Z778 16),Z5286,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5696 u100 100),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z3237 u55 55) u61 61),Z6975,(R (R Z3237 u55 55) u61 61),(R (R Z3237 u55 55) u61 61)⟩,(R Z4400 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4623,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u54 Z1080 54),(R Z5402 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2207,Z6022,Z2207,Z2207⟩,⟨Z3613,(R Z7249 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4972 u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨Z1338,(R Z5514 u93 93),Z1338,Z1338⟩,⟨(R (R Z2451 u103 103) u127 127),Z6739,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3859,(R Z7590 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z638,(R Z5210 u100 100),Z638,Z638⟩,⟨(R u16 Z1614 16),Z5618,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u57 Z2946 57),Z6858,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4259 u93 93),Z7810,(R Z4259 u93 93),(R Z4259 u93 93)⟩⟩,⟨⟨(R u65 Z856 65),Z5318,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5733 u115 115),Z1871,Z1871⟩,⟨Z3376,Z7011,Z3376,Z3376⟩,Z4435⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4688,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1126 u118 118),(R Z5429 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2235,Z6202,Z2235,Z2235⟩,⟨Z3658,Z7276,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z418 65),(R Z4993 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1386,(R Z5535 u93 93),Z1386,Z1386⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6759,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3939,(R Z7646 u28 28),Z3939,Z3939⟩⟩,⟨⟨Z696,(R (R Z5234 u93 93) u127 127),Z696,Z696⟩,⟨(R u65 Z1694 65),(R (R Z5646 u115 115) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6889,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4295 u115 115)⟩,⟨⟨(R u84 Z906 84),(R (R Z5339 u93 93) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1952,(R Z5772 u106 106),Z1952,Z1952⟩,⟨Z3445,Z7055,Z3445,Z3445⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4535 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1005 84),(R Z5363 u106 106),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2052,(R Z5823 u115 115),Z2052,Z2052⟩,⟨Z3521,(R Z7131 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z289,Z4935,Z289,Z289⟩,⟨(R u120 Z1224 120),(R (R Z5453 u100 100) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2342 u125 125),(R Z6546 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3735,Z7377,Z3735,Z3735⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R Z5024 u115 115),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1464,(R (R Z5576 u93 93) u127 127),Z1464,Z1464⟩,⟨(R Z2634 u55 55),Z6811,(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨Z4095,(R Z7734 u28 28),Z4095,Z4095⟩⟩,⟨⟨(R u71 Z746 71),Z5262,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1763 u106 106),(R Z5678 u100 100),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u108 Z3105 108),Z6925,(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4587 u106 106) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1021 84),Z5383,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u121 Z2128 121),Z5958,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3574,Z7175,Z3574,Z3574⟩⟩,⟨⟨(R u71 Z320 71),(R Z4954 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1288,Z5488,Z1288,Z1288⟩,⟨Z2412,Z6719,Z2412,Z2412⟩,⟨Z3787,(R Z7529 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u12 Z548 12),(R Z5194 u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1566,Z5601,Z1566,Z1566⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6842 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨(R Z4215 u106 106),Z7769,(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5297 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1821,(R (R Z5707 u100 100) u127 127),Z1821,Z1821⟩,⟨Z3333,(R Z6982 u28 28),Z3333,Z3333⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4643,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,(R Z5410 u115 115),Z1088,Z1088⟩,⟨(R Z2213 u44 44),Z6102,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3619,(R Z7254 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z363 71),(R Z4979 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1360,(R (R Z5520 u93 93) u127 127),Z1360,Z1360⟩,⟨(R u16 Z2463 16),Z6743,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3863,(R Z7595 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R Z650 u93 93),Z5215,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1643,(R Z5624 u127 127),Z1643,Z1643⟩,⟨(R u121 Z2951 121),Z6864,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4266 u100 100),Z7825,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩,⟨⟨Z882,(R Z5322 u115 115),Z882,Z882⟩,⟨Z1902,Z5741,Z1902,Z1902⟩,⟨Z3384,Z7037,Z3384,Z3384⟩,(R Z4450 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4703 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5433 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R Z6362 u28 28),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108),(R u108 (R (R (R Z2290 u76 76) u100 100) u106 106) 108)⟩,⟨Z3670,Z7285,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4997 u100 100) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R (R Z5543 u93 93) u106 106),Z1391,Z1391⟩,⟨Z2570,Z6767,Z2570,Z2570⟩,⟨Z4059,Z7658,Z4059,Z4059⟩⟩,⟨⟨(R Z702 u80 80),Z5238,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1701 65),(R Z5655 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z3021 57),Z6893,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4308⟩,⟨⟨Z932,Z5343,Z932,Z932⟩,⟨Z1961,(R (R Z5778 u106 106) u127 127),Z1961,Z1961⟩,⟨Z3452,Z7060,Z3452,Z3452⟩,(R Z4488 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26935 ok26935)
