import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s26555 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 774702701744422923) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 8043708269824413548682) (lf 8781325793804024987656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17181573296) (lf 1071978764487688286) (lf 17181573296) (lf 17181573296))) (node (node (lf 900799099506311300) (lf 900822189115768890) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 1008916274136809536) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 882780300735184904) (lf 1728595) (lf 1728595)) (lf 14093884496544902529086)) (node (node (lf 14027202705) (lf 1117018059967332363) (lf 14027202705) (lf 14027202705)) (node (lf 136901614297241) (lf 1103473177297993736) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825498701903) (lf 104465953882174) (lf 69825498701903) (lf 69825498701903)) (lf 3162407)) (node (node (lf 120409073868947) (lf 1026915279751708712) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1103486373316771876) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 1071965573703647302) (lf 61029808136231) (lf 61029808136231)) (lf 3375445))) (node (node (node (lf 1138823) (lf 100059182333963) (lf 1138823) (lf 1138823)) (node (lf 26940786663433) (lf 8043681236124437119030) (lf 26940786663433) (lf 26940786663433)) (node (lf 121509793849541) (lf 882793497022201864) (lf 121509793849541) (lf 121509793849541)) (lf 2023635)) (node (node (lf 95117487743109) (lf 112155286831115) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226791) (lf 1144039658134208576) (lf 12819226791) (lf 12819226791)) (node (lf 2023647) (lf 882786900220870668) (lf 2023647) (lf 2023647)) (lf 2105569)) (node (node (lf 10201768082) (lf 981868287690604568) (lf 10201768082) (lf 10201768082)) (node (lf 103916399648923) (lf 1103473177566429196) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114587295) (lf 8191048005539336503318) (lf 17114587295) (lf 17114587295)) (lf 3178801)) (node (node (lf 10805829787) (lf 119852807749672) (lf 10805829787) (lf 10805829787)) (node (lf 1026932878649893058) (lf 134703329247300) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 57731273498697) (lf 101166076461092) (lf 57731273498697) (lf 57731273498697)) (lf 3375457))) (node (node (node (lf 4630814725) (lf 126453166161960) (lf 4630814725) (lf 4630814725)) (node (lf 12550774955) (lf 9150620988537844842550) (lf 12550774955) (lf 12550774955)) (node (lf 6375989323) (lf 6272640657369000624136) (lf 6375989323) (lf 6375989323)) (lf 16712130791)) (node (node (lf 81605370723245044590002182) (lf 981894679258415176) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 9150593976835685220424) (lf 3959873587) (lf 3959873587)) (node (lf 16711950537) (lf 8781388846397831544844) (lf 16711950537) (lf 16711950537)) (lf 3178765)) (node (node (lf 12282159251) (lf 8043618169236979400728) (lf 12282159251) (lf 12282159251)) (node (lf 69823350956087) (lf 10738630779) (lf 69823350956087) (lf 69823350956087)) (node (lf 17248821457) (lf 1071957876451164182) (lf 17248821457) (lf 17248821457)) (lf 3506491)) (node (node (lf 1008894837821472912) (lf 1026940568519524392) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1646665) (lf 1103492972668338246) (lf 1646665) (lf 1646665)) (node (lf 15973761226) (lf 8781650069469870669862) (lf 15973761226) (lf 15973761226)) (lf 3342697))) (node (node (node (lf 581639) (lf 900819990092513334) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 9150503897146556252218) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 828759097586614280) (lf 1712209) (lf 1712209)) (lf 1153058410315284664)) (node (node (lf 1187857) (lf 1144026463994478603) (lf 1187857) (lf 1187857)) (node (lf 101717107957927) (lf 9150612001129799385178) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 96767761874992) (lf 121510733373595) (lf 121510733373595)) (lf 3424537)) (node (node (lf 101715631349909) (lf 9371846792941266337816) (lf 101715631349909) (lf 101715631349909)) (node (lf 1144019321196298398) (lf 1103492969447112726) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 57731139018789) (lf 6493992588950267789338) (lf 57731139018789) (lf 57731139018789)) (lf 3211591)) (node (node (lf 1351717) (lf 7379535393577343860780) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 792714907404861448) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718439) (lf 108864000032838) (lf 17114718439) (lf 17114718439)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 837753102903230488) (lf 155659) (lf 155659)) (node (lf 88859811084653856798556166) (lf 837769590544482358) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 6272586614173472079880) (lf 44535388921869) (lf 44535388921869)) (lf 1007715)) (node (node (lf 106507) (lf 981886982677020730) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 1144024264971190336) (lf 4228243499) (lf 4228243499)) (node (lf 1728659) (lf 8191264170624869285896) (lf 1728659) (lf 1728659)) (lf 140204310388927)) (node (node (lf 10134659219) (lf 1117019159478976523) (lf 10134659219) (lf 10134659219)) (node (lf 136351858475160) (lf 1103489669972656136) (lf 136351858475160) (lf 136351858475160)) (node (lf 12913288357382577569822) (lf 130854232948846) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309863)) (node (node (lf 8043618172539877081226) (lf 100059853537320) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8338874188302428700867) (lf 1103496268921569316) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526567) (lf 7674593222366639472676) (lf 131407143526567) (lf 131407143526567)) (lf 3490133))) (node (node (node (lf 1204363) (lf 9060220968) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 9150485880549023481910) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510062301325) (lf 87970057879560) (lf 121510062301325) (lf 121510062301325)) (lf 1728691)) (node (node (lf 774698310208405636) (lf 125353386082368) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622121) (lf 8265060189303468556360) (lf 35737416622121) (lf 35737416622121)) (node (lf 2023575) (lf 999880490532716556) (lf 2023575) (lf 2023575)) (lf 3293443)) (node (node (lf 1237015) (lf 6862963498122637312024) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 134702523580428) (lf 102816351084699) (lf 102816351084699)) (node (lf 23623114846) (lf 7453223278585886048278) (lf 23623114846) (lf 23623114846)) (lf 3375413)) (node (node (lf 10671579287) (lf 136347495432232) (lf 10671579287) (lf 10671579287)) (node (lf 1026932878448541828) (lf 16443179112) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273269289) (lf 7674737337554715590692) (lf 57731273269289) (lf 57731273269289)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 819749693805658123) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 981886979388473402) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7231871349203642138632) (lf 7449862223) (lf 7449862223)) (lf 2089207)) (node (node (lf 1433745) (lf 1035937874518523976) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 9371972920119112007752) (lf 12550824099) (lf 12550824099)) (node (lf 136354475868312) (lf 101164465848332) (lf 136354475868312) (lf 136354475868312)) (lf 3211535)) (node (node (lf 18790686742) (lf 9150422813661565763608) (lf 18790686742) (lf 18790686742)) (node (lf 69823216705567) (lf 16443179156) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 7453376400973216923670) (lf 1859683) (lf 1859683)) (lf 3277119)) (node (node (lf 2885984291) (lf 1026943867054456872) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 134704133898320) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857051963562) (lf 855785096081817648) (lf 130857051963562) (lf 130857051963562)) (lf 3309935))) (node (node (node (lf 1630343) (lf 981884783653765174) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 8486484160886587736122) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085573325) (lf 882806691161735176) (lf 123709085573325) (lf 123709085573325)) (lf 1007725)) (node (node (lf 3288473609) (lf 1117012562409111559) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 9150621011627589025888) (lf 101717107859607) (lf 101717107859607)) (node (lf 999920078253867162) (lf 108862389780550) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244315)) (node (node (lf 101715631349897) (lf 8486484142194890063896) (lf 101715631349897) (lf 101715631349897)) (node (lf 175926223028272) (lf 1103512760656707606) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134550210374361710628) (lf 792724804620124198) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3342663)) (node (node (lf 6778331173) (lf 1026915279751872556) (lf 6778331173) (lf 6778331173)) (node (lf 1663051) (lf 909808497716707336) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 891817186803892286) (lf 17114718439) (lf 17114718439)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 1008889888475185176) (lf 548883) (lf 548883)) (node (lf 819750800901554310) (lf 8412553067204515938358) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928820162573) (lf 7231817306008113594376) (lf 59928820162573) (lf 59928820162573)) (lf 811059)) (node (node (lf 1155211) (lf 1035930178205564986) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1008926169741606976) (lf 7449600047) (lf 7449600047)) (node (lf 2785362) (lf 693635715870965772) (lf 2785362) (lf 2785362)) (lf 1153061708849987774)) (node (node (lf 10403111059) (lf 1144050653854679160) (lf 10403111059) (lf 10403111059)) (node (lf 34638576050203) (lf 134699302060040) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114603743) (lf 999907978860281926) (lf 17114603743) (lf 17114603743)) (lf 3162411)) (node (node (lf 2326540) (lf 102258876825640) (lf 2326540) (lf 2326540)) (node (lf 6778593349) (lf 882796794684669990) (lf 6778593349) (lf 6778593349)) (node (lf 131407143297191) (lf 828759099465662500) (lf 131407143297191) (lf 131407143297191)) (lf 3440987))) (node (node (node (lf 1597587) (lf 109960491499560) (lf 1597587) (lf 1597587)) (node (lf 10920940888539839889416) (lf 8265123229802647207990) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 990904631520952460) (lf 828752500516749320) (lf 990904631520952460) (lf 990904631520952460)) (lf 2023543)) (node (node (lf 918828891447050372) (lf 126450682822667) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702701) (lf 9371864833728054919240) (lf 11879702701) (lf 11879702701)) (node (lf 16577519767) (lf 7453160222693544607756) (lf 16577519767) (lf 16577519767)) (lf 3514795)) (node (node (lf 10256632915856673923078) (lf 9150359763266782461976) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 846779546229620890) (lf 882782501033508876) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123710025212113) (lf 7305676347593705472022) (lf 123710025212113) (lf 123710025212113)) (lf 3506485)) (node (node (lf 14966579351) (lf 1008916274136809512) (lf 14966579351) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 1103490773510832196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500509225) (lf 792724800862027814) (lf 66527500509225) (lf 66527500509225)) (lf 3457381))) (node (node (node (lf 11074183301) (lf 1026915282369413164) (lf 11074183301) (lf 11074183301)) (node (lf 59926403964965) (lf 7527172404258653405242) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040730831) (lf 8191102041038283653128) (lf 16040730831) (lf 16040730831)) (lf 2023607)) (node (node (lf 1695883) (lf 1117002668079775816) (lf 1695883) (lf 1695883)) (node (lf 20669939748) (lf 9150566957436944203852) (lf 20669939748) (lf 20669939748)) (node (lf 12765696389844703002650) (lf 87970997764118) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3326223)) (node (node (lf 10268893333) (lf 1026904284635594776) (lf 10268893333) (lf 10268893333)) (node (lf 105015911309471) (lf 134703731605578) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789635) (lf 7674755344256643710998) (lf 15369789635) (lf 15369789635)) (lf 3408193)) (node (node (lf 11476967587) (lf 1117018059967332392) (lf 11476967587) (lf 11476967587)) (node (lf 44535120437257) (lf 6124949611188743929864) (lf 44535120437257) (lf 44535120437257)) (node (lf 1957999) (lf 891817192172601406) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 1026920779927552054) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915728511117) (lf 9150593969139103825978) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432137) (lf 999900281473581064) (lf 14027432137) (lf 14027432137)) (lf 2105533)) (node (node (lf 10805715085) (lf 1026943869403299936) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 9372063007504822370404) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305051) (lf 10738630760) (lf 15101305051) (lf 15101305051)) (lf 3375389)) (node (node (lf 6789122479188201341064) (lf 9150611964845915668504) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 21475369008) (lf 134703329050692) (lf 21475369008) (lf 21475369008)) (node (lf 134155788370116) (lf 96767761514544) (lf 134155788370116) (lf 134155788370116)) (lf 3260747)) (node (node (lf 125905692565667) (lf 8412616112101741101100) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 5682272789415183171592) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248936145) (lf 936856481612562500) (lf 17248936145) (lf 17248936145)) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 1116976279800709144) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1008906378532094006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124497688531337228) (lf 738678308946083848) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 2007267)) (node (node (lf 1155085) (lf 1144016569262653498) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1117015860944044096) (lf 16040468655) (lf 16040468655)) (node (lf 1827027) (lf 765693309909024780) (lf 1827027) (lf 1827027)) (lf 2105599)) (node (node (lf 14161240211) (lf 819738698689347608) (lf 14161240211) (lf 14161240211)) (node (lf 11585104749883086422042) (lf 1103464381473275916) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070927) (lf 114359142252624) (lf 14967070927) (lf 14967070927)) (lf 3326251)) (node (node (lf 6375596059) (lf 1026922976333217832) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311491) (lf 1103496269324222506) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108012517094375590) (lf 792723701350400036) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3244383))) (node (node (node (lf 872488965) (lf 123151745089547) (lf 872488965) (lf 872488965)) (node (lf 10994466657705893576714) (lf 9371954895824997842998) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 7453223270889304653832) (lf 5436465223) (lf 5436465223)) (lf 8523800679)) (node (node (lf 647185) (lf 139647037456448) (lf 647185) (lf 647185)) (node (lf 450611) (lf 9150566955237920948296) (lf 450611) (lf 450611)) (node (lf 1843353) (lf 6493992581253686394892) (lf 1843353) (lf 1843353)) (lf 3227913)) (node (node (lf 10268893331) (lf 9150404799263056248856) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 134699570495500) (lf 1564735) (lf 1564735)) (node (lf 123710025113761) (lf 7453277321781414592534) (lf 123710025113761) (lf 123710025113761)) (lf 3424567)) (node (node (lf 88521290481808) (lf 1144024264971190312) (lf 88521290481808) (lf 88521290481808)) (node (lf 127007486189767) (lf 1103503967650562116) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040878283) (lf 855775195645329446) (lf 16040878283) (lf 16040878283)) (lf 3408231))) (node (node (node (lf 1105927) (lf 100064618348598) (lf 1105927) (lf 1105927)) (node (lf 59926403915789) (lf 8486403096093294919738) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972615) (lf 7231889363602151653384) (lf 14966972615) (lf 14966972615)) (lf 25233924214)) (node (node (lf 1433759) (lf 1144024265844047944) (lf 1433759) (lf 1433759)) (node (lf 65425170161687) (lf 9150621000632472748108) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610379350227) (lf 87971266199578) (lf 122610379350227) (lf 122610379350227)) (lf 3277079)) (node (node (lf 101715094462601) (lf 8265042148516679974936) (lf 101715094462601) (lf 101715094462601)) (node (lf 140200551833775) (lf 134706147524718) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859747) (lf 8781587010278994346006) (lf 1859747) (lf 1859747)) (lf 3547567)) (node (node (lf 12013854883) (lf 7379517379178834346028) (lf 12013854883) (lf 12013854883)) (node (lf 13490512069) (lf 8190984947447971807240) (lf 13490512069) (lf 13490512069)) (node (lf 1958119) (lf 936856486981271620) (lf 1958119) (lf 1958119)) (lf 3449251))) (node (node (node (lf 79791760605869319544422404) (lf 1144014370239397942) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 846771849111306380) (lf 9371981919621785370682) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206729) (lf 7674701293364533772296) (lf 15101206729) (lf 15101206729)) (lf 140753864720572)) (node (node (lf 11879456905) (lf 1117015860944044043) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 134700107628552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 101166211039270) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 6107389979) (lf 837764092583575592) (lf 6107389979) (lf 6107389979)) (node (lf 97322144410151951708749891) (lf 16442982504) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 107762877792324) (lf 1892455) (lf 1892455)) (lf 3490125)) (node (node (lf 1026915284114751620) (lf 9150503889449974857772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758980291) (lf 7453160220494521352200) (lf 13758980291) (lf 13758980291)) (node (lf 17181819088) (lf 8781587036667273412678) (lf 17181819088) (lf 17181819088)) (lf 3506559))))) (node (node (node (node (node (lf 155653) (lf 774702708119928856) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 9371972904725949218860) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 720660611901636616) (lf 1679437) (lf 1679437)) (lf 1007735)) (node (node (lf 900803497552822404) (lf 900822189384204346) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4228259887) (lf 1026930672914726976) (lf 4228259887) (lf 4228259887)) (node (lf 745555) (lf 8781532959386884407304) (lf 745555) (lf 745555)) (lf 14093884496544902398014)) (node (node (lf 7674638256168252833928) (lf 1117018061242564708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416630936) (lf 1103475376321282056) (lf 12416630936) (lf 12416630936)) (node (lf 69825498701855) (lf 108864000393286) (lf 69825498701855) (lf 69825498701855)) (lf 3211559)) (node (node (lf 837756402512576650) (lf 1116987273641295912) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13624729795) (lf 1103489671851704356) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 114359947558992) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391829))) (node (node (node (lf 1204359) (lf 100064886702120) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 8265042165009354391606) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713566560397) (lf 891800696276959240) (lf 112713566560397) (lf 112713566560397)) (lf 2023603)) (node (node (lf 112709673787525) (lf 119852807749643) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452263) (lf 1117019159478976576) (lf 16040452263) (lf 16040452263)) (node (lf 1826967) (lf 891794099475628044) (lf 1826967) (lf 1826967)) (lf 3187075)) (node (node (lf 83572884127876) (lf 1026904284635398168) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 747674512212148236) (lf 103916399583387) (lf 103916399583387)) (node (lf 9371954918371161129118) (lf 1071944682311630870) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211569)) (node (node (lf 10805829783) (lf 123151745286184) (lf 10805829783) (lf 10805829783)) (node (lf 918844288368394372) (lf 134703463465030) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498665) (lf 7305793448880598712356) (lf 57731273498665) (lf 57731273498665)) (lf 3408225))) (node (node (node (lf 9463472261) (lf 136348502523944) (lf 9463472261) (lf 9463472261)) (node (lf 12550791339) (lf 9371981917422762115126) (lf 12550791339) (lf 12550791339)) (node (lf 7449731147) (lf 6494001586253917896712) (lf 7449731147) (lf 7449731147)) (lf 2040055)) (node (node (lf 1187979) (lf 1008916276754251848) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 9371954905720602493000) (lf 12550856883) (lf 12550856883)) (node (lf 15101141145) (lf 765688909446594572) (lf 15101141145) (lf 15101141145)) (lf 3195149)) (node (node (lf 12282224791) (lf 8264979098121896673304) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956079) (lf 134701181468708) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101206689) (lf 8191210135125922136086) (lf 15101206689) (lf 15101206689)) (lf 3522875)) (node (node (lf 123156108083344) (lf 1035947767908483112) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535120453701) (lf 1103496271203270726) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973761194) (lf 792726999885283370) (lf 15973761194) (lf 15973761194)) (lf 3162479))) (node (node (node (lf 1122439) (lf 900819985864507403) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 9371864826031473524794) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 7010555456314998652936) (lf 53331750395977) (lf 53331750395977)) (lf 1040507)) (node (node (lf 1140957193) (lf 1008926172358901850) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 9150621008329054142554) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 12349341844) (lf 122610245001371) (lf 122610245001371)) (lf 3490073)) (node (node (lf 10805780629) (lf 8412634115505134338072) (lf 10805780629) (lf 10805780629)) (node (lf 1144019321196232862) (lf 1103496267982045206) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 59930162274341) (lf 7453223280784909303834) (lf 59930162274341) (lf 59930162274341)) (lf 3227975)) (node (node (lf 3020234789) (lf 9150422824656682041388) (lf 3020234789) (lf 3020234789)) (node (lf 13490495625) (lf 101165002981384) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 111063023288394) (lf 16040911023) (lf 16040911023)) (lf 3375485)))) (node (node (node (node (lf 286731) (lf 83571943931928) (lf 286731) (lf 286731)) (node (lf 88859811120682653817520134) (lf 7379535399074901999670) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928551710789) (lf 6493947543058389352456) (lf 59928551710789) (lf 59928551710789)) (lf 1007699)) (node (node (lf 221195) (lf 1008908580172857402) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 981896874993221696) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 936823496263729160) (lf 14698569923) (lf 14698569923)) (lf 140203773386943)) (node (node (lf 10403094675) (lf 1117019160754192486) (lf 10403094675) (lf 10403094675)) (node (lf 136351858475160) (lf 1103490769484300296) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321435) (lf 891820488291565636) (lf 15101321435) (lf 15101321435)) (lf 3326247)) (node (node (lf 2326554) (lf 900819985864507432) (lf 2326554) (lf 2326554)) (node (lf 1613893) (lf 1103503965503078436) (lf 1613893) (lf 1613893)) (node (lf 127008828350631) (lf 747687705076613156) (lf 127008828350631) (lf 127008828350631)) (lf 3539285))) (node (node (node (lf 1335435) (lf 4295294987) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 9371846809433940754486) (lf 57727112224777) (lf 57727112224777)) (node (lf 990906280989769924) (lf 6125057697579801018376) (lf 990906280989769924) (lf 990906280989769924)) (lf 1108019663920054450)) (node (node (lf 918813498284261508) (lf 125351036977163) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416605737) (lf 8412634141893413404744) (lf 35737416605737) (lf 35737416605737)) (node (lf 14967005383) (lf 81373256548364) (lf 14967005383) (lf 14967005383)) (lf 3318163)) (node (node (lf 30238650343447) (lf 7379472332187444281368) (lf 30238650343447) (lf 30238650343447)) (node (lf 855787295844221098) (lf 1103486371706159116) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 193520556818512) (lf 7674584207470803320854) (lf 193520556818512) (lf 193520556818512)) (lf 3391797)) (node (node (lf 12819095707) (lf 139646432968744) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878649892996) (lf 1103489673596534846) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 66527500738633) (lf 891802893152731172) (lf 66527500738633) (lf 66527500738633)) (lf 3539297))) (node (node (node (lf 10000375941) (lf 819749699509993516) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1008908577555349562) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 7305658325498614562824) (lf 14027448523) (lf 14027448523)) (lf 17114783927)) (node (node (lf 1695889) (lf 1035937872303685643) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 9150620998433449492552) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 7453340366678639755276) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 18790686728) (lf 9371783742546483036184) (lf 18790686728) (lf 18790686728)) (node (lf 96111964126363120197550110) (lf 134702926299198) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 7674737329858134196246) (lf 6913040483) (lf 6913040483)) (lf 3309887)) (node (node (lf 2886000675) (lf 1117015860944044072) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 666609719791681544) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693645) (lf 891813893100847152) (lf 7315693645) (lf 7315693645)) (lf 3342703))) (node (node (node (lf 1122313) (lf 1008906381149601846) (lf 1122313) (lf 1122313)) (node (lf 103915460059277) (lf 9150566947541339553850) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027448525) (lf 891813890416492552) (lf 14027448525) (lf 14027448525)) (lf 25502367852)) (node (node (lf 5435957257) (lf 1117012562409111563) (lf 5435957257) (lf 5435957257)) (node (lf 135802102669479) (lf 9372063005305799114848) (lf 135802102669479) (lf 135802102669479)) (node (lf 999920078253801626) (lf 111061413036106) (lf 999920078253801626) (lf 999920078253801626)) (lf 3277083)) (node (node (lf 10805780617) (lf 9150566928849641881624) (lf 10805780617) (lf 10805780617)) (node (lf 21475369022) (lf 134701181567012) (lf 21475369022) (lf 21475369022)) (node (lf 13134568224772871192612) (lf 101166211137574) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3162443)) (node (node (lf 6778363941) (lf 1116987273641459756) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 936830095480979464) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718415) (lf 7674755366246876266558) (lf 17114718415) (lf 17114718415)) (lf 3473789)))) (node (node (node (node (lf 548899) (lf 1035911486239457304) (lf 548899) (lf 548899)) (node (lf 1035923583015338118) (lf 9150422830154240180278) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928551661581) (lf 7453178234893030866952) (lf 59928551661581) (lf 59928551661581)) (lf 679987)) (node (node (lf 1269899) (lf 1116994970222805003) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 1026940568519524416) (lf 11879702699) (lf 11879702699)) (node (lf 22817685572) (lf 87970863480844) (lf 22817685572) (lf 22817685572)) (lf 1153061708313116862)) (node (node (lf 12013723795) (lf 1144050653250650123) (lf 12013723795) (lf 12013723795)) (node (lf 11585104751532957909034) (lf 1103512759717183496) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321375) (lf 108861584113734) (lf 15101321375) (lf 15101321375)) (lf 3195179)) (node (node (lf 1302559) (lf 900822184887795752) (lf 1302559) (lf 1302559)) (node (lf 6778626117) (lf 1103496269055787046) (lf 6778626117) (lf 6778626117)) (node (lf 135805189808295) (lf 7010555471708161441828) (lf 135805189808295) (lf 135805189808295)) (lf 3490139))) (node (node (node (lf 1597603) (lf 119852807553035) (lf 1597603) (lf 1597603)) (node (lf 10920940892388331913224) (lf 8412697182392592056374) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 990906280989720716) (lf 7010501413119470108680) (lf 990906280989720716) (lf 990906280989720716)) (lf 8523817079)) (node (node (lf 139275) (lf 126453166161984) (lf 139275) (lf 139275)) (node (lf 11879686289) (lf 8265123239698251857992) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568218308758) (lf 7674521151578461880332) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3383707)) (node (node (lf 10256632915856606773254) (lf 6863008534118911098904) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 855786745484361882) (lf 1103490769752735756) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321425) (lf 7453250300183650320406) (lf 15101321425) (lf 15101321425)) (lf 3522869)) (node (node (lf 14966841503) (lf 1026930672914726952) (lf 14966841503) (lf 14966841503)) (node (lf 12027736542807803314182) (lf 891820486613844036) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13282196222757368004680) (lf 855785095410728998) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506533))) (node (node (node (lf 13221666949) (lf 1035922481624170540) (lf 13221666949) (lf 13221666949)) (node (lf 26941055082509) (lf 8043681238323460374586) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 747672311913824264) (lf 13893198023) (lf 13893198023)) (lf 2039929)) (node (node (lf 1302663) (lf 1144024264971190279) (lf 1302663) (lf 1302663)) (node (lf 2523172) (lf 9150593979034708475980) (lf 2523172) (lf 2523172)) (node (lf 12765696389844702937114) (lf 101165137297430) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162391)) (node (node (lf 88520954929289) (lf 1116976278525181976) (lf 88520954929289) (lf 88520954929289)) (node (lf 140200551866551) (lf 134704134258768) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789603) (lf 8191264178321450680342) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 12013838499) (lf 1144039658134208552) (lf 12013838499) (lf 12013838499)) (node (lf 57729259970569) (lf 6272523563778688778248) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648378493358686254) (lf 936853188446388286) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3375481))) (node (node (node (lf 79790579942186610048679940) (lf 1035927979182309430) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 846773498580123812) (lf 9371954898024021098554) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101206733) (lf 101164197412872) (lf 15101206733) (lf 15101206733)) (lf 2007261)) (node (node (lf 11879456909) (lf 1035951068658057312) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 9372063008604333998182) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832853197) (lf 792723704303190052) (lf 14832853197) (lf 14832853197)) (lf 3391773)) (node (node (lf 1269787) (lf 9371972893730832941080) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 107762877947972) (lf 4765294659) (lf 4765294659)) (node (lf 134155788370084) (lf 104465953980478) (lf 134155788370084) (lf 134155788370084)) (lf 3293515)) (node (node (lf 125905692565637) (lf 8486403088396713525292) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 6124994647185017716744) (lf 120410416455883) (lf 120410416455883)) (node (lf 17248936113) (lf 7674755370644922777670) (lf 17248936113) (lf 17248936113)) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 1143997877296545816) (lf 1204357) (lf 1204357)) (node (lf 26940786663461) (lf 1026920777310011446) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912724082885) (lf 747685508200841224) (lf 114912724082885) (lf 114912724082885)) (lf 2007251)) (node (node (lf 3020038157) (lf 109960223064128) (lf 3020038157) (lf 3020038157)) (node (lf 11745452199) (lf 1144037459110920256) (lf 11745452199) (lf 11745452199)) (node (lf 1728711) (lf 792714907673296908) (lf 1728711) (lf 1728711)) (lf 17249067233)) (node (node (lf 7748434236364146507923) (lf 837753097467265048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105016045559979) (lf 675616918174089228) (lf 105016045559979) (lf 105016045559979)) (node (lf 17114587355) (lf 122055723647070) (lf 17114587355) (lf 17114587355)) (lf 3440941)) (node (node (lf 4228112407) (lf 1116994970222805032) (lf 4228112407) (lf 4228112407)) (node (lf 125907840344261) (lf 1103490772168654896) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108016365720617126) (lf 882806693040783396) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277151))) (node (node (node (lf 2483101701) (lf 125351036780555) (lf 2483101701) (lf 2483101701)) (node (lf 10994520702000933650442) (lf 8486529194683838267446) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6376005711) (lf 7674584199774221926408) (lf 6376005711) (lf 6376005711)) (lf 8523800631)) (node (node (lf 253963) (lf 139647305891904) (lf 253963) (lf 253963)) (node (lf 483379) (lf 9371927884122838220872) (lf 483379) (lf 483379)) (node (lf 2040009) (lf 828752500785184780) (lf 2040009) (lf 2040009)) (lf 3260681)) (node (node (lf 100615985504407) (lf 837753097870065688) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356244535) (lf 134700241944598) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305041) (lf 8781442895090918227990) (lf 15101305041) (lf 15101305041)) (lf 3359035)) (node (node (lf 1008894837821472912) (lf 1026932871938015272) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503794375) (lf 999906877670932548) (lf 15503794375) (lf 15503794375)) (node (lf 16040878251) (lf 8191246172719034187814) (lf 16040878251) (lf 16040878251)) (lf 3424615))) (node (node (node (lf 73735) (lf 100059853537291) (lf 73735) (lf 73735)) (node (lf 11068262641749675245580) (lf 9150485882748046737466) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040714439) (lf 7453250292487068925960) (lf 16040714439) (lf 16040714439)) (lf 25233924200)) (node (node (lf 1695903) (lf 981896874993221643) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 9372062994310682837068) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 90170692108324) (lf 122610379350219) (lf 122610379350219)) (lf 3293463)) (node (node (lf 10268893321) (lf 8412616101106624823320) (lf 10268893321) (lf 10268893321)) (node (lf 140200551833759) (lf 1103472078725873686) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876069) (lf 8781650060673777647638) (lf 1876069) (lf 1876069)) (lf 3359043)) (node (node (lf 15235080355) (lf 8043600165833586163756) (lf 15235080355) (lf 15235080355)) (node (lf 14027399367) (lf 693635715602530312) (lf 14027399367) (lf 14027399367)) (node (lf 2089199) (lf 107764488405060) (lf 2089199) (lf 2089199)) (lf 3473785))) (node (node (node (lf 79791760605869320014209030) (lf 102263641604154) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 846773498580074636) (lf 9372062984415078187066) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399313) (lf 8191210127429340741640) (lf 14027399313) (lf 14027399313)) (lf 2089087)) (node (node (lf 14026940553) (lf 1117015862219309152) (lf 14026940553) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 1103464381204840456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034767) (lf 891803995617148966) (lf 53332690034767) (lf 53332690034767)) (lf 3522845)) (node (node (lf 85232590957989897410068490) (lf 94562295316520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 1103473179177041956) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 909835987118014534) (lf 61029942616135) (lf 61029942616135)) (lf 3178833)) (node (node (lf 125355399856260) (lf 8412697176895033917484) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698520779) (lf 7674521149379438624776) (lf 14698520779) (lf 14698520779)) (node (lf 17181819056) (lf 999907975907491910) (lf 17181819056) (lf 17181819056)) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 819738704125280280) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 9150620983040286703660) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 6051225685288554807304) (lf 44535388921925) (lf 44535388921925)) (lf 974931)) (node (node (lf 900803498022609030) (lf 918836583665713163) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7449485359) (lf 1035937872303685696) (lf 7449485359) (lf 7449485359)) (node (lf 1794259) (lf 891787499989942280) (lf 1794259) (lf 1794259)) (lf 141304358887615)) (node (node (lf 1204243) (lf 1144039659006836836) (lf 1204243) (lf 1204243)) (node (lf 16644513974) (lf 134702523547656) (lf 16644513974) (lf 16644513974)) (node (lf 69825364451407) (lf 122058139926622) (lf 69825364451407) (lf 69825364451407)) (lf 3227943)) (node (node (lf 981871590588432522) (lf 1144008871808172072) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235342531) (lf 1103490771363348516) (lf 15235342531) (lf 15235342531)) (node (lf 108203214782563847118798886) (lf 6494001601647080685604) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424597))) (node (node (node (lf 1335431) (lf 102263641554984) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 8412616117599299239990) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301381) (lf 936836692550746120) (lf 121510062301381) (lf 121510062301381)) (lf 1859795)) (node (node (lf 112711552868493) (lf 119856096297024) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1144050653250650176) (lf 16040583343) (lf 16040583343)) (node (lf 2023623) (lf 909808497985142796) (lf 2023623) (lf 2023623)) (lf 3195139)) (node (node (lf 10000416900) (lf 1116976278524985368) (lf 10000416900) (lf 10000416900)) (node (lf 105015911276715) (lf 1103475376589717516) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 6493992586751244533782) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 12819112095) (lf 125351036977192) (lf 12819112095) (lf 12819112095)) (node (lf 8412634141899923931268) (lf 134703731900490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755017) (lf 7674728330355460833316) (lf 66527500755017) (lf 66527500755017)) (lf 3440993))) (node (node (node (lf 10000343173) (lf 136348770959400) (lf 10000343173) (lf 10000343173)) (node (lf 12550758563) (lf 9372062982216054931510) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 828753600028393480) (lf 6375989319) (lf 6375989319)) (lf 16712130743)) (node (node (lf 1187975) (lf 1026930675263766600) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 8486529204579442917448) (lf 12282388643) (lf 12282388643)) (node (lf 16711950489) (lf 792710507210866700) (lf 16711950489) (lf 16711950489)) (lf 3244301)) (node (node (lf 6715326495144419672198) (lf 8412553050711841521688) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 69823350956063) (lf 90169886597156) (lf 69823350956063) (lf 69823350956063)) (node (lf 141302345375905) (lf 7453367393773962166294) (lf 141302345375905) (lf 141302345375905)) (lf 3211583)) (node (node (lf 1335331) (lf 1117012562409111592) (lf 1335331) (lf 1335331)) (node (lf 57729259987013) (lf 134703462809670) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973564586) (lf 891813892698193962) (lf 15973564586) (lf 15973564586)) (lf 3244399))) (node (node (node (lf 1237127) (lf 918834384642424843) (lf 1237127) (lf 1237127)) (node (lf 103915728511147) (lf 8265123232001670463546) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396576851988690042896) (lf 792708308187611144) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1007707)) (node (node (lf 3288473613) (lf 1008926169741606923) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 9372063002007264231514) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 104464343269438) (lf 120410684874907) (lf 120410684874907)) (lf 3522841)) (node (node (lf 101715094446217) (lf 9150503878454858579992) (lf 101715094446217) (lf 101715094446217)) (node (lf 1144019320927797406) (lf 1103503964563554326) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 13134568226422340206660) (lf 855785094605422618) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3260743)) (node (node (lf 55528357437477) (lf 900814488306450476) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399305) (lf 882786899952435208) (lf 14027399305) (lf 14027399305)) (node (lf 17114718415) (lf 114361558171728) (lf 17114718415) (lf 17114718415)) (lf 3391869)))) (node (node (node (node (lf 548875) (lf 83567178874891) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 8043618185729653817398) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 828747002958528520) (lf 42336231399437) (lf 42336231399437)) (lf 1007667)) (node (node (lf 352267) (lf 1026922976333217803) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 1008918473160097856) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 999873891047030792) (lf 14698569875) (lf 14698569875)) (lf 1153061708850118878)) (node (node (lf 12013707411) (lf 1144040757645852683) (lf 12013707411) (lf 12013707411)) (node (lf 16644513944) (lf 1103496267042521096) (lf 16644513944) (lf 16644513944)) (node (lf 123710025195727) (lf 107762072485956) (lf 123710025195727) (lf 123710025195727)) (lf 3408169)) (node (node (lf 19059130380) (lf 1026920777309929512) (lf 19059130380) (lf 19059130380)) (node (lf 5167980613) (lf 134701181108260) (lf 5167980613) (lf 5167980613)) (node (lf 135805726941383) (lf 6494019616045590200356) (lf 135805726941383) (lf 135805726941383)) (lf 3359067))) (node (node (node (lf 1597579) (lf 9328656424) (lf 1597579) (lf 1597579)) (node (lf 57727649128457) (lf 8043699250522946633782) (lf 57727649128457) (lf 57727649128457)) (node (lf 936861435992506508) (lf 6272631650169745866760) (lf 936861435992506508) (lf 936861435992506508)) (lf 2040053)) (node (node (lf 7527046280383705464964) (lf 125353654517824) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 8486421118188385828936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14966907031) (lf 1071938084570775564) (lf 14966907031) (lf 14966907031)) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 8043555118842196099096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855787295844221082) (lf 855760903269236748) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 193520556818512) (lf 738672809240461334) (lf 193520556818512) (lf 193520556818512)) (lf 3424565)) (node (node (lf 14966579355) (lf 918844280247222312) (lf 14966579355) (lf 14966579355)) (node (lf 56629748359235) (lf 1103490773108179006) (lf 56629748359235) (lf 56629748359235)) (node (lf 66527500738601) (lf 936838889426518052) (lf 66527500738601) (lf 66527500738601)) (lf 3391845))) (node (node (node (lf 11074117765) (lf 94562295316491) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1116994970222854202) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 7453232278088559411208) (lf 14027448519) (lf 14027448519)) (lf 2023655)) (node (node (lf 1302667) (lf 1035937874786959432) (lf 1302667) (lf 1302667)) (node (lf 20669939748) (lf 9371981927318366765128) (lf 20669939748) (lf 20669939748)) (node (lf 52232909840411) (lf 7674701295563557027852) (lf 52232909840411) (lf 52232909840411)) (lf 3260687)) (node (node (lf 88520954929301) (lf 900803493190172696) (lf 88520954929301) (lf 88520954929301)) (node (lf 96114251522628260181950494) (lf 134703328952388) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504023779) (lf 8191246163922941165590) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 3422904355) (lf 1144037459110920232) (lf 3422904355) (lf 3422904355)) (node (lf 57729259986953) (lf 5534653800828964536328) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693613) (lf 101166881767472) (lf 7315693613) (lf 7315693613)) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 1008906378532012043) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915728511141) (lf 8412724206189379584058) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448521) (lf 909828288926007304) (lf 14027448521) (lf 14027448521)) (lf 2105589)) (node (node (lf 5436219409) (lf 1117012563684425818) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 9150621013826612281444) (lf 105015642841255) (lf 105015642841255)) (node (lf 990912328639266970) (lf 114359947919440) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293467)) (node (node (lf 12416458905) (lf 9371927857734559154200) (lf 12416458905) (lf 12416458905)) (node (lf 175926223028272) (lf 134701986873392) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134568226422339960868) (lf 936839992696242214) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3195211)) (node (node (lf 6778298373) (lf 8043681230626878980140) (lf 6778298373) (lf 6778298373)) (node (lf 12175202411205714526218) (lf 999880490264281096) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718383) (lf 7674737355146901635140) (lf 17114718383) (lf 17114718383)) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035911484024225803) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035927981061849222) (lf 9371783759039157452854) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124497688531386436) (lf 7674539163777948139528) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 13651140118577370775602)) (node (node (lf 1400971) (lf 1116994971498381370) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1035947767908483136) (lf 11879702695) (lf 11879702695)) (node (lf 22817685572) (lf 738671712144752652) (lf 22817685572) (lf 22817685572)) (lf 1148553160883421374)) (node (node (lf 14161207443) (lf 1144050654123114616) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 134700107661324) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202833862863) (lf 936859783100235850) (lf 140202833862863) (lf 140202833862863)) (lf 3244331)) (node (node (lf 2080595991) (lf 981886979388424232) (lf 2080595991) (lf 2080595991)) (node (lf 97926681079912863791333380) (lf 1103489672254357546) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1108016365720846534) (lf 7305703376888051138596) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 119856096297000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 9150566945342316298294) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 7231862342004387381256) (lf 1695823) (lf 1695823)) (lf 8121147495)) (node (node (lf 253969) (lf 136348502523968) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 8412697192288196706376) (lf 97318457409680) (lf 97318457409680)) (node (lf 1843401) (lf 6125057699778824273932) (lf 1843401) (lf 1843401)) (lf 3178761)) (node (node (lf 87421443301523) (lf 7379517368183718068248) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685107373) (lf 1103496267310956556) (lf 12685107373) (lf 12685107373)) (node (lf 15101321377) (lf 7674611229068567592982) (lf 15101321377) (lf 15101321377)) (lf 3359031)) (node (node (lf 8191210140627843104918) (lf 1035937872303685672) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12027736546106405347334) (lf 909834885123358788) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13282128667113555558440) (lf 101166210678822) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539301))) (node (node (node (lf 13221798021) (lf 1116987273641295883) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416805) (lf 8265042167208377647162) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972619) (lf 8781397851398063046664) (lf 14966972619) (lf 14966972619)) (lf 206716307161192)) (node (node (lf 1433735) (lf 1144024265575612488) (lf 1433735) (lf 1433735)) (node (lf 1499191) (lf 8486529206778466173004) (lf 1499191) (lf 1499191)) (node (lf 12765696388194831515674) (lf 936831195797913622) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3211543)) (node (node (lf 101715631349911) (lf 7527172385566955733016) (lf 101715631349911) (lf 101715631349911)) (node (lf 140200551866543) (lf 134705073782878) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 909809595080851478) (lf 1892579) (lf 1892579)) (lf 3506497)) (node (node (lf 15235063971) (lf 1117019159478976552) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874249) (lf 7010393326728413020168) (lf 57729796874249) (lf 57729796874249)) (node (lf 1648386740299874350) (lf 104465953521726) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3408249))) (node (node (node (lf 79791760533807327459983364) (lf 1116992772206690358) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792728653582860428) (lf 9150611983537613340730) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085556881) (lf 7231979435594699227144) (lf 123709085556881) (lf 123709085556881)) (lf 2007229)) (node (node (lf 14026940557) (lf 1035951066443415563) (lf 14026940557) (lf 14026940557)) (node (lf 7010591510958326464662) (lf 134703328747588) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 90169886441508) (lf 15101305037) (lf 15101305037)) (lf 3440925)) (node (node (lf 3959676955) (lf 9372062965723380514840) (lf 3959676955) (lf 3959676955)) (node (lf 5033730115) (lf 134704134357072) (lf 5033730115) (lf 5033730115)) (node (lf 1099004218327990436) (lf 909831589071503422) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342667)) (node (node (lf 94569074278532) (lf 9150485875051465343020) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893214411) (lf 6272568599774962565128) (lf 13893214411) (lf 13893214411)) (node (lf 16040730801) (lf 8191264204709729747014) (lf 16040730801) (lf 16040730801)) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 94560953106443) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 1116992771199598646) (lf 22542605918217) (lf 22542605918217)) (node (lf 121510062301387) (lf 792721504474628104) (lf 121510062301387) (lf 121510062301387)) (lf 2007219)) (node (node (lf 5167751181) (lf 109955995140107) (lf 5167751181) (lf 5167751181)) (node (lf 12819226795) (lf 1035953265466703936) (lf 12819226795) (lf 12819226795)) (node (lf 1728663) (lf 101165003014156) (lf 1728663) (lf 1728663)) (lf 2105593)) (node (node (lf 83572884127876) (lf 83567179005976) (lf 83572884127876) (lf 83572884127876)) (node (lf 105016045559963) (lf 134700912967692) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070879) (lf 130851816718440) (lf 14967070879) (lf 14967070879)) (lf 3457325)) (node (node (lf 6375596055) (lf 1144016568389681192) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 134701986414640) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 891813892295540772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 125353654517800) (lf 4630585349) (lf 4630585349)) (node (lf 11745468587) (lf 9150611981338590085174) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 8191093033839028895752) (lf 7449747535) (lf 7449747535)) (lf 7986798647)) (node (node (lf 647199) (lf 918844284475113544) (lf 647199) (lf 647199)) (node (lf 417827) (lf 8412724213885960978504) (lf 417827) (lf 417827)) (node (lf 1646745) (lf 7453223273088327909388) (lf 1646745) (lf 1646745)) (lf 3293449)) (node (node (lf 12282175639) (lf 7379535382582227583000) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244527) (lf 134700510380058) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101304993) (lf 936849887629803542) (lf 15101304993) (lf 15101304993)) (lf 3391803)) (node (node (lf 123156108132504) (lf 1144026463994478632) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503843527) (lf 134703328591940) (lf 15503843527) (lf 15503843527)) (node (lf 16040681643) (lf 936839988938145830) (lf 16040681643) (lf 16040681643)) (lf 3457383))) (node (node (node (lf 188423) (lf 100064886784054) (lf 188423) (lf 188423)) (node (lf 11068532859376786292772) (lf 9371846811632964010042) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040845519) (lf 7674611221371986198536) (lf 16040845519) (lf 16040845519)) (lf 16712130745)) (node (node (lf 1695919) (lf 1117004865827602443) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 8486511200076538052698) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 91270203736102) (lf 122610379350171) (lf 122610379350171)) (lf 3326231)) (node (node (lf 12416393367) (lf 8486403077401597247512) (lf 12416393367) (lf 12416393367)) (node (lf 860289795624386718) (lf 1103486372377247766) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 59930430971973) (lf 1071939182069088278) (lf 59930430971973) (lf 59930430971973)) (lf 3195205)) (node (node (lf 12013887651) (lf 8412535047308448284716) (lf 12013887651) (lf 12013887651)) (node (lf 13490512009) (lf 87970863448072) (lf 13490512009) (lf 13490512009)) (node (lf 1958095) (lf 909835988728627270) (lf 1958095) (lf 1958095)) (lf 3539321))) (node (node (node (lf 684626317392527492) (lf 102258876825611) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1433647) (lf 918844280247222336) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 7453367386077380771848) (lf 15101206673) (lf 15101206673)) (lf 69826438225983)) (node (node (lf 11879587985) (lf 1144037459715145824) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651826838) (lf 134700912934920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 91269398069286) (lf 69825498701915) (lf 69825498701915)) (lf 3195173)) (node (node (lf 120407194820755) (lf 900814488306286632) (lf 120407194820755) (lf 120407194820755)) (node (lf 13624713411) (lf 134702523777060) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 936857584882286662) (lf 61029942616103) (lf 61029942616103)) (lf 3244369)) (node (node (lf 1026915284114751620) (lf 9150566939844758159404) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698537163) (lf 8191029983444245594120) (lf 14698537163) (lf 14698537163)) (node (lf 15973613744) (lf 8781650087062056714310) (lf 15973613744) (lf 15973613744)) (lf 109960223064075))))) (node (node (node (node (node (lf 548869) (lf 837753102634795032) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 9372062976718496792620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162635) (lf 6125012661583527231496) (lf 59928820162635) (lf 59928820162635)) (lf 974899)) (node (node (lf 1138699) (lf 981886979388424203) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 1117002666804314176) (lf 3154468903) (lf 3154468903)) (node (lf 1728707) (lf 7674755336560062316552) (lf 1728707) (lf 1728707)) (lf 140204310388959)) (node (node (lf 1812127763) (lf 1117019160485757030) (lf 1812127763) (lf 1812127763)) (node (lf 136351858475160) (lf 1103486371437723656) (lf 136351858475160) (lf 136351858475160)) (node (lf 12913288357932668928030) (lf 12349243496) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3260711)) (node (node (lf 981886983751221386) (lf 837769590141796392) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235375299) (lf 1103492970386636836) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526599) (lf 828753601907441700) (lf 131407143526599) (lf 131407143526599)) (lf 3473749))) (node (node (node (lf 1597575) (lf 102263909990440) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 8486403093894271664182) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 999887087334047752) (lf 114912724033677) (lf 114912724033677)) (lf 1859763)) (node (node (lf 112711552835717) (lf 123154362794048) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 8043699260418551283784) (lf 1450033) (lf 1450033)) (node (lf 1630359) (lf 936830095749414924) (lf 1630359) (lf 1630359)) (lf 3252619)) (node (node (lf 10201768068) (lf 1143997876691861528) (lf 10201768068) (lf 10201768068)) (node (lf 105015911211163) (lf 1103478675124649996) (lf 105015911211163) (lf 105015911211163)) (node (lf 193520556818512) (lf 7305649325995941199894) (lf 193520556818512) (lf 193520556818512)) (lf 3309873)) (node (node (lf 14966595743) (lf 126450682822696) (lf 14966595743) (lf 14966595743)) (node (lf 1026930679425286276) (lf 134704134553680) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500754985) (lf 7453376408669798318116) (lf 66527500754985) (lf 66527500754985)) (lf 3490145))) (node (node (node (lf 11074084997) (lf 139647305891880) (lf 11074084997) (lf 11074084997)) (node (lf 6862972516324592599178) (lf 900822184887844922) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 7010510420318724866056) (lf 7449731143) (lf 7449731143)) (lf 17114783975)) (node (node (lf 1302673) (lf 1026930675532202056) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 9150611991234194735176) (lf 12282388627) (lf 12282388627)) (node (lf 16711753881) (lf 891813890684928012) (lf 16711753881) (lf 16711753881)) (lf 3162383)) (node (node (lf 1253401) (lf 8486340027006813945880) (lf 1253401) (lf 1253401)) (node (lf 69823216705591) (lf 134701315686438) (lf 69823216705591) (lf 69823216705591)) (node (lf 9445746397716005126304) (lf 8781532967083465801750) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244351)) (node (node (lf 2617548835) (lf 1144034160575987752) (lf 2617548835) (lf 2617548835)) (node (lf 40136939708425) (lf 134703731245130) (lf 40136939708425) (lf 40136939708425)) (node (lf 15168258218) (lf 7453376411968333201450) (lf 15168258218) (lf 15168258218)) (lf 3285391))) (node (node (node (lf 1368199) (lf 981884780365135883) (lf 1368199) (lf 1368199)) (node (lf 97318390292621) (lf 8412697184591615311930) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396644407632502259728) (lf 855785093397463048) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1007675)) (node (node (lf 5435957261) (lf 1026940568519524363) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091735) (lf 9150612004428334268512) (lf 105015777091735) (lf 105015777091735)) (node (lf 999920078253867210) (lf 107762878152772) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195163)) (node (node (lf 12416393365) (lf 8412697165899917639704) (lf 12416393365) (lf 12416393365)) (node (lf 9371806279240076607646) (lf 134700241584150) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13134568226422340206628) (lf 8191210137324945391642) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3293511)) (node (node (lf 2751766533) (lf 981879282807078956) (lf 2751766533) (lf 2751766533)) (node (lf 936859236700815496) (lf 891794099207192584) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718383) (lf 130854232637544) (lf 17114718383) (lf 17114718383)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 900803497686532120) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 8264979114614571089974) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 7010456377123196321800) (lf 44535388872717) (lf 44535388872717)) (lf 811091)) (node (node (lf 614411) (lf 1026922978950807610) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 1117004865827602496) (lf 7449468967) (lf 7449468967)) (node (lf 22817685572) (lf 675621317361451020) (lf 22817685572) (lf 22817685572)) (lf 1153061708850118846)) (node (node (lf 14161191059) (lf 1144040758518464614) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1103503963624030216) (lf 1531963) (lf 1531963)) (node (lf 140202833862875) (lf 936857584076980294) (lf 140202833862875) (lf 140202833862875)) (lf 3457321)) (node (node (lf 19059130380) (lf 1144014369366392872) (lf 19059130380) (lf 19059130380)) (node (lf 55530505183301) (lf 1103512761596231716) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 765702103586127908) (lf 135805726941351) (lf 135805726941351)) (lf 3391835))) (node (node (node (lf 1335443) (lf 109960223064104) (lf 1335443) (lf 1335443)) (node (lf 10920940892388331929636) (lf 8412634131997808754742) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 990906280989769868) (lf 6493992579054663139336) (lf 990906280989769868) (lf 990906280989769868)) (lf 2007269)) (node (node (lf 918828891648401546) (lf 126452897726528) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11215908654132681310224) (lf 9150503904843137646664) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16577716375) (lf 7305586270103599759372) (lf 16577716375) (lf 16577716375)) (lf 3449251)) (node (node (lf 10256524826167014998022) (lf 8412490000317058220056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295844155546) (lf 1103489670241091596) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 23623114832) (lf 8781397859094644441110) (lf 23623114832) (lf 23623114832)) (lf 3473717)) (node (node (lf 12819095703) (lf 981894675969933352) (lf 12819095703) (lf 12819095703)) (node (lf 12027628456416746422278) (lf 134702925938750) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 57731139051561) (lf 828759099599880230) (lf 57731139051561) (lf 57731139051561)) (lf 3424613))) (node (node (node (lf 13221601413) (lf 900814492802809900) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 1144016568389730362) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 7674593206973476683784) (lf 14966989007) (lf 14966989007)) (lf 16577781943)) (node (node (lf 1433739) (lf 1117002667811340360) (lf 1433739) (lf 1433739)) (node (lf 2523186) (lf 9372062992111659581512) (lf 2523186) (lf 2523186)) (node (lf 12765696389844703002698) (lf 7453376395475658784780) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3293455)) (node (node (lf 101715094462613) (lf 981868287690801176) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015911309487) (lf 107762072641604) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876195) (lf 8781541974282720559126) (lf 1876195) (lf 1876195)) (lf 3375425)) (node (node (lf 11208532131) (lf 1035953265466703912) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874309) (lf 5682227753418909384712) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315497005) (lf 7453376415266868084784) (lf 7315497005) (lf 7315497005)) (lf 3359091))) (node (node (node (lf 40133852274697) (lf 1026920777309929483) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390243469) (lf 8486511182484352008250) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101206735) (lf 936849886690279432) (lf 15101206735) (lf 15101206735)) (lf 2105565)) (node (node (lf 9731940489) (lf 1144034160575987723) (lf 9731940489) (lf 9731940489)) (node (lf 100617327796375) (lf 9371981942711529554020) (lf 100617327796375) (lf 100617327796375)) (node (lf 999919527894007962) (lf 122056529313886) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326235)) (node (node (lf 12416393353) (lf 8412724187497681911832) (lf 12416393353) (lf 12416393353)) (node (lf 175926223028272) (lf 16443179168) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 91270203375654) (lf 125909316706469) (lf 125909316706469)) (lf 3244363)) (node (node (lf 88255274378863047984037892) (lf 8265042159511796252716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175256455500821782538) (lf 81372988112904) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 140203773452495) (lf 891820485338775620) (lf 140203773452495) (lf 140203773452495)) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 1116976279532273688) (lf 1106053) (lf 1106053)) (node (lf 1035927981531652230) (lf 900819985864589366) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124496039062568972) (lf 8191047997842755108872) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2023669)) (node (node (lf 1663115) (lf 1144016568389681163) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1117012562409111616) (lf 12819243183) (lf 12819243183)) (node (lf 2785348) (lf 747678911399510028) (lf 2785348) (lf 2785348)) (lf 17249067257)) (node (node (lf 12013756563) (lf 774702701744554008) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 81373256704012) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202833862815) (lf 111060607369290) (lf 140202833862815) (lf 140202833862815)) (lf 3309867)) (node (node (lf 4228112411) (lf 1008908577555300392) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 1103490771766001706) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 7453277329477995986980) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211615))) (node (node (node (lf 1089541) (lf 123154362794024) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 8412724203990356328502) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 7305649318299359805448) (lf 5436465227) (lf 5436465227)) (lf 8121147447)) (node (node (lf 385041) (lf 136348770959424) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 8486484168583169130568) (lf 1466419) (lf 1466419)) (node (lf 2040033) (lf 6272631652368769122316) (lf 2040033) (lf 2040033)) (lf 3211529)) (node (node (lf 100615582834835) (lf 8043600154838469885976) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685099180) (lf 1103503963892465676) (lf 12685099180) (lf 12685099180)) (node (lf 141302345490641) (lf 7305703369191469744150) (lf 141302345490641) (lf 141302345490641)) (lf 3408183)) (node (node (lf 123705863954585) (lf 1117002666804314152) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736546106338197510) (lf 1103496271069052996) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757367775272) (lf 7305766428382346068006) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3359079))) (node (node (node (lf 7231862348606289805445) (lf 837769595577647158) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416781) (lf 8412616119798322495546) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714443) (lf 7010528434717234380808) (lf 16040714443) (lf 16040714443)) (lf 206716307161192)) (node (node (lf 1695879) (lf 1144024264971190283) (lf 1695879) (lf 1695879)) (node (lf 34638307581975) (lf 9150611993433217990732) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825607806998102042) (lf 82473305047062) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3227927)) (node (node (lf 10805780631) (lf 8043681219631762702360) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866527) (lf 16442884200) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859779) (lf 8781559988681230073878) (lf 1859779) (lf 1859779)) (lf 3522881)) (node (node (lf 11476983971) (lf 1144050653250650152) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 7453115184498247565320) (lf 114912455614661) (lf 114912455614661)) (node (lf 13503584176538181550126) (lf 891820490707484740) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3424633))) (node (node (node (lf 79791760605864921497911300) (lf 1116992772475125814) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 846773498580123788) (lf 9150620990736868098106) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027432081) (lf 7453340364479616499720) (lf 14027432081) (lf 14027432081)) (lf 1810621)) (node (node (lf 10805715081) (lf 1117015861950873696) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651925158) (lf 1103458883646619656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123160135155916) (lf 792724803814817830) (lf 123160135155916) (lf 123160135155916)) (lf 3473693)) (node (node (lf 6107160603) (lf 819749693805658152) (lf 6107160603) (lf 6107160603)) (node (lf 5033746499) (lf 134705073881182) (lf 5033746499) (lf 5033746499)) (node (lf 134155788124324) (lf 891820489096872004) (lf 134155788124324) (lf 134155788124324)) (lf 3457357)) (node (node (lf 125355869642914) (lf 9371846803936382615596) (lf 125355869642914) (lf 125355869642914)) (node (lf 120410282221763) (lf 7231799291609604079624) (lf 120410282221763) (lf 120410282221763)) (node (lf 17248690353) (lf 936857581124190278) (lf 17248690353) (lf 17248690353)) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 94567328481320) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 7527172402059630149686) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082829) (lf 855771899257929736) (lf 114912724082829) (lf 114912724082829)) (lf 2023651)) (node (node (lf 81000834017446539126980612) (lf 109960491499584) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452267) (lf 1117018059967332416) (lf 16040452267) (lf 16040452267)) (node (lf 1827015) (lf 855765302456598540) (lf 1827015) (lf 1827015)) (lf 17249018081)) (node (node (lf 83572884127876) (lf 900803493189976088) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399648939) (lf 1103472078054785036) (lf 103916399648939) (lf 103916399648939)) (node (lf 17114587343) (lf 7010456384819777716246) (lf 17114587343) (lf 17114587343)) (lf 3506477)) (node (node (lf 6375858207) (lf 109955995140136) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 134702926594110) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755045) (lf 909828290805055524) (lf 66527500755045) (lf 66527500755045)) (lf 3342687))) (node (node (node (lf 4630618117) (lf 126452897726504) (lf 4630618117) (lf 4630618117)) (node (lf 11611234467) (lf 9371972910223507357750) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 738665112659066888) (lf 5302214727) (lf 5302214727)) (lf 17114800375)) (node (node (lf 647215) (lf 981894678989979720) (lf 647215) (lf 647215)) (node (lf 417811) (lf 8486511190180933402696) (lf 417811) (lf 417811)) (node (lf 2039961) (lf 738667311682322444) (lf 2039961) (lf 2039961)) (lf 3326217)) (node (node (lf 10671546515) (lf 7527109335172172431384) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956091) (lf 16442982548) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709890896033) (lf 101165136936982) (lf 123709890896033) (lf 123709890896033)) (lf 3440955)) (node (node (lf 123156108132496) (lf 1008926169741606952) (lf 123156108132496) (lf 123156108132496)) (node (lf 8486430125394151096454) (lf 1103512763743715396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15235375275) (lf 999890383721447462) (lf 15235375275) (lf 15235375275)) (lf 3309929))) (node (node (node (lf 319495) (lf 900819985864507399) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 8265060181606887161914) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8781650092566125297862) (lf 8191120055436793167880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17249018041)) (node (node (lf 7600842271574581133446) (lf 1117004867103031372) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 9150593986731289870426) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733439179) (lf 93469226991658) (lf 121510733439179) (lf 121510733439179)) (lf 3408153)) (node (node (lf 88520954912905) (lf 9150485864056349065240) (lf 88520954912905) (lf 88520954912905)) (node (lf 1144019321196298414) (lf 1103489670912180246) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 59930430971941) (lf 101165808435226) (lf 59930430971941) (lf 59930430971941)) (lf 3162439)) (node (node (lf 15235113123) (lf 9150404810258172526636) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 747678911131074568) (lf 14027399365) (lf 14027399365)) (node (lf 1958063) (lf 936857586492899398) (lf 1958063) (lf 1958063)) (lf 3187075))) (node (node (node (lf 7379382255801213173892) (lf 102263910039610) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719403) (lf 981894675969933376) (lf 3288719403) (lf 3288719403)) (node (lf 8265082710607389065360) (lf 7674728314962298044424) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 14093884496544902529118)) (node (node (lf 14027071633) (lf 1035953267949748324) (lf 14027071633) (lf 14027071633)) (node (lf 9076653868811560468630) (lf 1103472077786349576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034719) (lf 96766956208176) (lf 53332690034719) (lf 53332690034719)) (lf 3309861)) (node (node (lf 120409073901723) (lf 981879282806915112) (lf 120409073901723) (lf 120409073901723)) (node (lf 14161584323) (lf 101166076616740) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 108862389420102) (lf 57731273252903) (lf 57731273252903)) (lf 3342673)) (node (node (lf 125355869642884) (lf 9150593961442522431532) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698504387) (lf 675614717875765256) (lf 14698504387) (lf 14698504387)) (node (lf 140753461969072) (lf 8191291228506517274698) (lf 140753461969072) (lf 140753461969072)) (lf 83571943735320))))))
set_option maxRecDepth 524288 in
private def p26555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c143e887468eeb1d343ba4e47808e391a775c451085d1c2600a8eeb0e113d6e04981ad1ea13d6603381a305d205127abc1a301bd3d5601983a89d9f0f2476747138e2608ea366c063008e0202060c6cd0181389e0238e269ea7040422680de9ea304047a7c44f01bd1c06380809e9e9b0c4442b8899068221fa03ec145003601f27a5c45b09653d260468ebc9e3b1d7c35a46c781823c743634f478dce1d827a2c05302453d0e1bb83f09d773aec0604f41850e3a5a79fc7610edb1f843b64f3d812a0a4c06f4f3b81fa06e279cc05b01821b1c3ef86b500ee00140ff4f378566037a79ac0fd03753cce033829501bd3cc623086009e5f11cc3004f2b832e022c7954f2d85ae3a7a795c1071e530b5c75e4f278072027a367c0c10d9e1e743e485d69e4b1ae438a4f0f81d210fc7874f21886e016c1bb8f209e47016c790c3cb07613c7e07484450afe3c3a365c6cb01813c763ef877b08c93c6e07986009e33016c1e583b49e2f11dc06f46cb8d961ae403b46d18da2030278ac67d0a113c4e33e834c9e23031c06c82b49e1f08b41e686a780b61a9a786c6c7018107fe0ff8208930f0cfc4c34f0b82ce0472784c05b043a00ec03947258d721c92763c67d0bad3a7e02d8ec70f3a1c24103800f000a3a7a763c05b0d7a1b6c7634ebb9d7608323a4c7c70e913c1e36b86e88e2f1e7438b4e3380a238ca782c1d104ed1da63a687688e031c040604f0383a207d2364c6c901813c0614c85f89dff3bb41b84eb7839e3ada77ec16106193bee35c86c49df3041c0964237862208da747c0671d1d3bde0d58ea89deb023411b4ef385560dc2778c33f06d11cf63f3873c9ddf03cc13782b49d430244079826f1d413bb63eb87529dd71e743544ee98cd61f543f387e48e1f1cbc3e6870e9dcf055c2594e8f852a3a3a32bc6330cad1e3e3f3878e9ce717442fd473b9ce61cea3ebc7d90fad3b9636780c09dc7196424187d51dc312443c1c7e70f053b7e15d82ce9cef0da473b873a9dbb0aec1664edb87be1802740c2c1068e0c523f8c7f30fe23a0203ec0f702a601f276cc45101bd3b5e22e85228d5b03bc3564ed380ca06bc17381449d570aec769471381823aac38947118fbe1c4276ac7d10e091ae63e886b8825f01740974ebd80ba3af2769c2cd1cce0c52768c7f30e753b2e07f8e7f8a860702391c2cd1cfe195a361c7130e460ab2359c7e10d851a0e35986829d831f843894ebb9d821c1275cc05f1d951c0636387df0d811ab60488eb88d571da406086ad0da11a8e38087090d461aac35a87671d751d8e36580c08d4f030436386cb0d461a9c35a87631d773aec03b4ecf81820ec43658ecd8fa21d8a765c1cb04113b261bb83b69d8f01cc001812c8e471f843914ec5812e3b0e22580de9d7f3afc06046d78fa21b5a760c7d10d953afe3668e3b02593af606086cb0d4e1b5c09947278d561c9a75dc00707611b4e3ef86d29d73010c0544ea580ba3a92749c07301823a4c35a4eb78542019c17282108dd71f1c3754eb5853a0d8a74dce9b0e013ace0ca812c9d631f7c3804eaf80c601f2373c7e10dcd1d7e3ef875e9d5b03043738eab8fc21b22754c29706c53a9e0d283629d4b041c751c0c10d961a9c36b812e9d43013405441098212051236cc6d90f8e1c1a74fc12d00e63a763698e9b8fbe1ad274cc6ab0e1107fe38480c10d561b3a0fbc1f7003a07fa74bc1cb040d3a5606087211d271f7c3634e9180ce0a84747c1cf0421020e03180829d1b031c06483629d1718cc3408e0d9c1a1952744c01f006607d21f0c04907c11f8e34086b38fe21acc1b0c7e30cd50626049818886bf0d8406c835e9d0f1a642f0868e9ccf399c39d4e8583b2076c3154e8382f2062a740c6331cd539fe3ea872b8fce1caa357c7d70d5e1d4c1b44e7d854e0da273dc0ff037d39e671a80349cef1acc3a74e758c761a0a739c6b30e9e0daa16ec36b05ba39c63a787358fe61cd2737c5271cdb1e0c3f387a29cd7198c341472d8e5a0dac35787529cd31fc4733c7f30e5139961678e378cd638dc3964e6389e619e2730c2b904060b6a72fc6f50f0b1f643c2478d8f1a1fcc3784e5d8c7e1a3a371c14b0d631ac43714e5b8f261ea43a04e598f02395e3f9878c9cab03f415a4e538d5e1ce416e4e518dea393e3ec872c9c9b13cc1fd842a9c971a5c3304e498c760d0416d426983a209a412344ab895a12ac08d4e4780c603e403e453f870614fa722c11d005e07ea721c3350661390606580db037538fe034864d077d38f63b28e3b8f8e1b6206bc0d101ae00d271cc66b0f5e38de3ec87e89c6b074c0ea862a9c67058408e4e3182da1322717c5f90c020a64716c45d01bd38ae27a842e9c5313f42954e2781ee018c0b4807c9c4b03dc031816b07c601fa711c1630991070e27a8432837b070c06381bc9c4327ac19a8a4c8a8b018c07c80808a7f025c22984008a6f151429f86788a6314dc29886789c37025c1be8e1a9c3f113403483d706f60efa1f0c06301f60f840404e1d834e14e422785229c37106c22584009c3319ac1b487e50fce1d4270bc1d7048d385632b85670faa1eb63f387ac9c2719ac38e87cd0fd5384627a867889af199428284d7088619fa707c5911c0538363e98e0b8fe61fc2704c1190309381e31b86589c0b199c160833b0625380e0eb829b0431) (q (ReplayFast.packedGroup 6 0x139a804c6710bf1401e27e84d2a00b1e44801c785092124363098318916322c448690018c661962458c69911613ff67fe82ce9fff154c2a880349ffb181c32c4ffb890a13a279bc2b11e6d3fe62ed8f6e9fef0cd433c4ff58bce037a776ceed06d53fce045808f1fb922c64588fe10df21d547f9833906d53fce3248fe49fe33b443784fef8c32170a7f6c2410b851e4e3c984d29fd70d8415d8ed106313fa6120832a9fcf176c2fc4fe58bb61a3a7f1c2bb06313ba677486589fc3022c044818c9fbf113c23e80de9fbb120c26a4fdb80be1d9c7668e990ec6002c1044fd9811e110c3d44d67812203c406f4d43803607d2690c4f309d90d36188834c9a3f347c0ca8d429a3f348468f819d1acd34860cd8197033e34827d4c0ff1f51350e0cc81971a853f5e1bb83cd1fab0ec47e9cf1d00ed3d3e0d380ff1e9d38f602e87e91c7a04ca360c6d30d813f4631781fa9f9f00f4074822d07a601da7e6c5550b813f2e072840d007e1c027e4c03d078e0ec478e80749f8f010c0554fc58a32121427341a9835204440c14dff890a13c428584e69beb039c01f840f013d1b0e12586c29be70f94042471d8ab21c722c6c58d087611146f9458d9bfe10e46fa45878b0e16343154f7781fa3dda7e1c0d903713f06325868c9f7f1da41d74713811a0a2418887129f7b13d42154fbb879a15fc03c8e9b9d36082277cc2d71df21b641034fb986fe0e8a7dbc44d077d3ed614b82b49f67192434d85110d213ec62f5868c9da70564769801b1d5d3ebe2a785709f5b176c2e24f81808a3e027bfc2870396023402f8f7e9f5705647234f5780ca3d5a2fbc5f70cf13ea629c81be9f4f06cc1ae4fa586ca0b0c1984fa3852e06cc7a84e2d836638b27d0c5550b8d3e7e1b983ae9ebf177406f41af835e01947af4f9d86fe0e9a7cdc2810afa174a716c2a51c593e662a785c69bbb129c6ee4f9785760c4a7cac3e301053e4e166872b1f231d441b44f8f889a11fa7c6c37b07453e2e3d486d10d6a1da403b8f89800e0eba7c3c6710c013e167ac823a9f071a2c1b24f7f9dca3a6438b8f7e9f0305947574f759eea0d7238ac715032a041c17e4f7f840e08ec16a8f589efb38d40fe4f7b8c2a1ca27bcc0471d5d3dde0a381b89eeb0a943464f738afe3dc61b983b09edf19243464f6d832a041c0974f6b88f218027b4c45b01bd3d9e23886008d0b0a9434283629ecb1a2c15283649ec738e42b54f59861e0d727a9c0f5084e02b27a1c37b074d3cae16a83028d8709fc0e486c304713c9e3358f238eae0daa1bfc38106fe18aa78fc69b0c9214443464f1585b63c3e39a87289e1b03fc23f4ec9882a1de43f24ec78e0e38ec0994ebb81ea02a2755c65105fd1d16760874485fb1b5c09942f585ea188c17e4e8b820e04ca282c19f0a093a062248ec68e03022438041ff80be07fa73ac05f1d751a0e33186829c8b023c78747f385023c7a351c0610d451c1602f8704846f023411b47ef811e3d0a3f6c4491e291fae1468f2a8fd3110476447e780a239123f0c0691ea51f7e21c8f228fb3022479347cf8cce3aaa3e6c6671d011f2e3318e8a8f93198c73a407780b601da039c05b00e501e602d807880eb016c03a407b80b601ea269c66509a5133e33284ce840f017c103409f8112027a11cc08d047105ee045817a876701841d943b180c20ec21f6c08f07d90ebe03083ae876f01841db43b580c20ed2105c05f0415083e02f820e8413017c104420d80be0832099c05d026504c602e8130825b017409643eb811e0faa1f7c08f07dd08ee046823a87e3023c1f8467f8cc619fa189c6670625135633284d489a3199426843198cce0c6218bc667062d0c5633383148d03198c34047c782aa3d623ddc7d90f751ce63ec87388dc31f6437047af8fb21eba3e1c7e70f9d1bce3f386f28f531f7c786476b8fbe1f0a3acc7df0ed51d5e3ac87568e871d643a147338eb21cca37dc7590df51b963ac86e48f4f1ea43d347938f521e4a3c4c7a90f111de63d487788df31ea437c47bd8f9a1ef23bbc7cd0eed1ec63e687b08c2b1fcc30a43798fe60de23dbc7f30f6d1d363a687ca8f831d343e0479f8e9a1e7a3bfc74d0efd1e763ce87c88f7f1e743df46ff8f3a1bfa3cdc7c70f351a963f086a48ebb1f843ae46fd8fc21bf2335c7ef0cd51f963f6866a8f9f1f94335475b8fd619aa354c7e90cd518563e7861486f31d6c1bc40158d520052352c6a500290d2e188819705120d2a7a0c05f1e813ace083805d1d65392e3168e4a84d302541344401812e1002058c091016102b604880ac8ae718bc2b94e0f80ce383a108c067042108660338218842b019c10a421380ce084a10bc067042d091e04a82469c2f025470b43bf80d20efa0a2c065028901fe031807e810b018c04240ab812202aa054c091015102be04880ae8ae318bc2b845778c5e15da2bac62f0ae9020603180808cc318b43304e09812638220c2c0930309060e0498182830f024c0c34545808e1512712c0491c49380e0338e029ec31a6c33c4f5f854a3b620a6c065034605540a24109834601940a681088e3b155c01a41538f9a1c7203ec0650346054c03e4ef9832e017c16b8ef88a0b3af409985050db61d2c1a647478dae1d1a7aec5231d2f121427647d18bb61a4e34c86928e971e743a54705851a065c1888e97069a) (ReplayFast.packedGroup 6 0xdbe06980c5038218fc034806700c630741b7889b101601c46118c1b185215fc2d788af21be22a260ecc1d10210dbe6b6852d0f561d5c1b74c1d80d2019c03188c300e2308c60d8c290afe16bc47990df11e10dbe34b806700c630746148d6f21da08841b74c1d8d2e019c03190f11836088c1b78c1ca1e31a5c1168d6906df0dbc2fa83391cb9209641b852d0f461cac31f83031b7a3b7c41250ef9836088c60e50ed80ce018c87650eb80ce018c87590ed9ae230a2875c06700c635a460d821f183135a6112822d1ad143a613182b4a1cf019c031886897c333fc5f0822519ed439616e8ede9b7b019c03283531b5b0b0c17f4d6d80ce018c6128d6d044a360a6c4c06700c636b46de8d89044a30ea6dec06700c6087c1158c4e9b5b019c0318c8b1b7a08746d64e4b8c7e392a871c221043a3642870c013076d437e034806721bb15342cc485d8cea217286dc28103fd1a8e3518208a1b30b0c86bc335065943560e390d3851e0822868c04301de01fa7cac0491f29035e06b83bea19f116c1df4d719ae208846b74fb18d323ec2866c5550b29432e21190c986fa1002863c64b0d1d4316266817a9e27067c1488f129d17065474550c380ba067477250c1890e0e1c31550bf850e083a7e2c19b02650fce27983f31f8942f607780808e3308e438c90bb8e9a174a843d0870ba542e63ea87ad0ac91e363c6818ca16f1784323868ca16b18d432a44938ca218aa1d5c3910756124c30786130ad6422c16743ab8f0e1e2c3d88733075542ce30286070e8542c624284e7206212ca857c1a5209540ce2a78f9920661702856c3fb086140ae2a68570882b16842a585cb0aca10543bcc7790f6510662b9857100aa40aa1cec75b0eee10621cbc397073a00d2855c34106d542a602780b09f43025c04a8fa0a14f080c6da4e9b9d3601da852c4f90a55428e3218660a1430ce4743c6471d0d427e067909d8056084284dd04d0a5122ee27a88baa13307ac16850978ba21a0284ac5d90bf5424e19c8fb2a1230b3c39987dd0cb1423e0488019012a00ac0fd8278a11b024404a8276a1171ec4397508985720b3a367c4430d9d421e3ce8ee4a05f40bc41e859f108140be2d385ad11fd37fe817866a9aeb38dc76e48a5914a1f526b2c31119c9237e0f181eb107922ee04b809108e610ba43cc09519bd21c6241849090d333745ee822519e11d0e2488407859e0b76399878a829f00e4039410990d20b740848029019a0514067835d10f2053c25f82c10cce03340618097012622ec3a1831502f223b42428dff1a4221c427781bf11f6237c3fa87f909f21f0c3d3852b080e35d245dc0930ff621c447681791ac921c604b8093090a21c4277891509f21f2243cc029019a051425f8876829f05540a78ce490d30b740848029019a051425f8877067622da42ecfd104f10b7616e810910d222ec43c833f10b922ee19d8347117521a643482dd067219bc32484a30d213f5e21f8fd6a10b15343154e5384f235ce00c802b03f521c604b8093090a146c277484b812e02547d642dd90d2042416e885d0cce3c9c33b8091012a21c4425827704f20a9c0f083691abf1d44452c72b1db90b7606680cf06ba042401481450186025c45282dd1bfe06fc672814f1ae5229631b82c10252394a434c109005203340a2815d10d2055c6af4869a0fe0b76084886902520b744524d5f82f2357a729c179062a394c39f4871812e02542e68870a1070aec732508189fa134283fc09701263a5a83ec03900ea3bec3ec48719f3221c216ec63705820cec16e410982a20422801d0030d5141ee814848e90af176c2ff4151805203340ae8144821300a4066814502a221fc42b80cd019e0d740618109037e3ecc44c83411a0105460a88ce29abf024c6af50798536075c1094e9d9d3a04b283bc29520e1077e39587c304b20b4a0eec1dd03be18aa83ac7a30a5141ce046827f1dc941c60e78212a0df10fc1bb83b71e7e0fc2836c44306ee16041db506b8b020ed2834c28d033e1d8a665c405081e332a833c1ab064e060a832c6390d01418e07e81a501bd418607e81a701bd417e149826303a2091a7bcc0f71ef11fc63f887d2a0bb01547ce505ba096037c0498330a0b310242028ca0a0af0c2c0d284b70381415607f80f1194d3f4e7e983b4a0a70b540b68302a0a30144091504f852e0d72826c7a70fc9412e04a829d01bd41260838c90a08f1d441b54ea380ba3a8a822c0550069410e0e4824f1de9410634d868ca07f111c2bd83b0a063114c818503d83560c9c14e835c8f4b149c3d187a50f061f5c24b8491078a181432a503b896a0e8a81cce4f0ea52426705867e91eb152c2b348cb8f4e1fe2458c645024f1a743304121824e006c09048159162242440a84b711e920560458089031e1bec3d586f50f0a1b8445889090a5e12fc25d88151196125c1e8814aa06f1bcc3d15035853a0d92819c29f04d140c61c183bea05f1bec0c743ab85a218442b543a18742007c1d5502d8d3a19e2056c0f5015940ae1be83a2a0531e243f2502789fa14a2812c7830f5a1594811c60f091d40861c98416916322c43ea86f31fc10c5e19f8316a03f174433f501d827a406e32884b2a033194417c501787f637fa80ac73f1c9e3b7a809c6a10cf140461208e42a01f1e1439f500d8a9e1702805c4f307f6))) (q (ReplayFast.packedGroup 6 0xe444d64fc78db204c27e0c1c7051a081a077c0ef1f8d07e60e881f89f2725d403889d69c1b18cc706867e872b01041e7856107293c2e1b18fc106b93c1e22a84e30a4537de2ab83f90b8137be32685949bdb09041394de3852a084a68ecf0702f5346e02780a88acb172c2b24d198b02434a68bc483091d344e3c18d0d8f4614ba685c1c71a35340e826852e99ff138c0c24cd78c36185c2594cc98d321a3263fc2d520792f6e5ed85d698d71a6433c4c698f4e1d52606c6210c520bfa37fc6ff03dd2fae0ce812e97cf2f9c1e883d31bed2f9e6f683d51bdd2f961e98bb08a8313cc217453b8a7615025f1c069002e00947e88b8497b719ec1b243ed81a603140dc402787da018c5f183ed00d2018c0138fc917cd15062a08678902301a4033864d0b311e961e48c7e804f009c1f687a500c60f147c98be48f4b018c7e48bee87db1e941e983ed004e01a487a80691f92344a405c64d09651e96034802707da375c7e48d0a87db009c03490f5004e0f1c1e683ed02ce34321f6c027078e0f344088d0c804f0f0401380170746303401180171e1631a463583ed0f4a0f342398d188f4b018c2398bea87db31ac3d28c6917b60f345ed8403088a019c03280591a3233f466b841b033a345c047837707da41b468e85f519fe436c0a3880b19e10fb63b0876d07d92f6e0318403088a034c033805900462fac5ef841b17d20ddc5f7857f0fd21d843b683eb099613340c28bda98d731a403183cb07922fba634c06918d631a47e48c0c98d730346358fc900d2150c6744c6b981a3f24664880b18d53326034816d19d130360348c0d1a0531be39982d2981b31bc1e087a51992018c01380170746106c636840318e60ddc0318067188a11140698059004615fc3f487610eda0fac26584cd030a3032664c7a5088a31bc1e08027002e0e8c213841b00ce019402c83cd21ee378c69f8db51992023c0ce80e321fe373486d8147102143fe0338db500ca34fc01380170746106c6f180590bea379c408828f20da051c8824c6f80c643fc8838c6f079a3792883d0ff00c60f2c5f1cf9317c543fe0348d039f26340a86fc6290c4612ca86dc0e904420a043d48ea30d6a000c0394ec7839607fa75cc2871d7136fe11a8e049b7b0b541b247f18fe2195a6d6c40d07d5346e10d90da9a23009c00b862f074d343e3258dbc9a0f184c16747a59f261e92445c33f10d6222c3288dac99f71cac8444c699a1e01a40318cfb17cd1e96634806900c62f9c3d28d0f19f70f546894c6b80d233a23d2c7a518d201a46888d130a660dbc47b85a518d531a663483cb079a34646838d1b0a6643fa634cc69096e0dba634c06300ce2f7c5f687a518d212e447b8bef0afe31ae2d588f311e343b44784c6980c631ac2998ec717d51e962928dbf19f631a4031806717be2fb40348be70a4a0dbc1e08027002e12845f783c50afe2f941d390df0f4944163b28ecd1c761d8c004812e98d70f042644c698a4a33ec034806318d23f246354c7f878a31fa881cecd076d31a64088cfb00c6059c63983c100c633ec6df8067188a0dbc0138017078a15fc63483a721da1e963d28906a20315342b94c2f985e314a87cc16706193f260b388109e5b0a347964cfb99f643e41e0836f1f9133ee87c8cfb079a43fe87d8cf0a1fb1cac1694cfb87820dbc0348067004e005c67d8d1307a6089468590fd107e43b41d350fd8b4a210a87dc16d101543e60348f931a0643de1e68d06a1eb43d41e983c71bc143d66eb83cd1bb53e4e0118017024936fe03480631f2636fc63583d51bc143ce6e2824d1b9543c631786789b7f36fc7c990f107aa01a40b68d7ea1e30f041b784c8a1db193486f50eb8c6619fa2cec64d0aaa1672873c3fb0b813f563d385289f270f2c1e4806318e60f2c6dfc0d3018a3e4c6df4fc982ce1322412c64710493e4e0b681c09d4b06547524f2b8faa3c2639582cc9bfb07a476e4c1d81a603140a38c1c8fff1cb476f436f86de1ffc25d8dfc9d8f01a40318f089bfb034c062814703823b1c6fe8dbe9e132fbc1e48be69d8f008c0a380170246034c06281c121ce20ba403ce4b100d380600980051fa937f603483d51b830f2c6bf4dbf80d2018c61483c918451ffe25f80d3018a07043ff8dbb8046005c09190e69b131a748514d6f8ace18243544c1d8376338a102cf090d6a08143d4490985723e4a40dc3731f911c9639282ac8b6f0ce417f436f86de12ec0a3880b1022206c329806900ce33a466e90e719e20f34461852d0f461eac44d857f0b6e1e0c3ab87c1092e0dc435f8fce9037051c408880b00c62f72409cec7041d204601180170245202e06980c5038120164028dbf1b7615ec6e04805900a37ec2be8dfc900b15fc2c08e0086df12fc1b7459b92121e821b7c36f0b36201c402881106de206c4058341183a1f22403c0d501a6019c03282f50c8a0bec16183628b3720441b7881b002e009432e859b1e56201440581fb100e437c40986391cd630763fc87a70a4d166e1b7865d0ffe362460e880b054e206c03480670bea166c40986391ade20144038d6d1cd5201e0338065100d35be1a087c91adb0da4632c7570ff530be10d8c64983b1ffc06980c5038243aa403c339067e0bfc161880698371cac167482580d2019c2f0859a86df392c25f84bb06de2092454c223185d) (q (ReplayFast.packedGroup 6 0x496e1a08347132149661518212a1b7017c86d46058c0a123a92bca4d068e287292ac22704363112929cc731b9b37341108db4a03b194424482c70c553aae87a852303623aaa6d7d01d099131866d790e318c149261a0833f1425043e086810f0c55484e9098660890f49246d7822518c10e2624383889ccf3b7419f8e66a4a30aec15c8a0ea49f20dc2d388f2a49b22d4452c8290b4e22ba32bc8a50cad39a67349166a49723dc41b886b214e23ca724c2031c911c4e0e58712a493088c1168c44a48f1a2431552458c9a165a70ac1eb1c29416e06480c706c911f60f58a0488df11bc23e905aa4870a5c1b2523b872648ea920c3030cc148fe6328680a47b1fd4340523b87222aba23ac39308e90d561aa85e70d1d11d61c88aa688d311d423480de8b6f04a42db523986ca0a94150859ca46f1a642f090b70bf63e8c2fc52358d321a3a919c699218d48c616e849489a313443944aa987260e44554498583d6261212ec1eb05560972917c69d0c8248b618086608b37166c2944e699cd246aa38dc1eb0e36097a915c3911a2d48a62e88e5ca44f40e4167522585a6488e39586dea443080c2c24f6980d23da290fc1e3136548760258122a4370ae420352198ae201540fa521781b611fa90ac4870c55134672b84d09cdf0e342318e6f1a2d484e2638302880f101c4385211872e15c2907c2e5065540d61989035065948362f2846d0bf1482e15c8e64a41315342ba520789f21a42902c48309a1480e09e8eaaa10b18bc842508189064202900c2ab06d1290e8fd832a8c6f18cc31b8635148547fe196832f012a47ea8fec093012a0cba8fdc2c9059600d2635c62f18d547e673482cea3ef18cc8484d079a0e13426b6cd6d0d0145360f182cc8e37453438d51f585860d4c19651f383c646aa8e5c665239547c63e191ef8ea20dc2897c3391c313c2612982d28ef31a5c3bc4603a25e180c30690909c2b195c70a87d50c223c22357c3390d5d47b637a86fb1c9e19ac30682cea3d7422c47a51e983d607a44c151e780e2052a8bcc0dd22f147962318526a3c7193c1b251e18c4e0caa8efc09d031944be77486a90c0e44ba8eec55303e215ca8edc2c3069e0caa8abc2b922ad476631682c30c8a18aa357c6af0ca9475e15385fea3ab0b0c1994909868224224bdc1eb03d225ea8e9c79d0ecd47463d78752a39f01541d351cd8c7219fa8e5c48320f5472604e8190a38f10742fc51c58c1e12428e1c6230c4e16527d2c1851f4a0cba8e0c407092d26160f48984a37f0ae431e8614a37b0ce473e4f019e0218028ddc5a919e1421632890849e573cac70351b98cc619aa8dbc2d322521cc41c586f9086646d604c8190a36711cc2a351b188e217e28d7c4730bf11de631f868c882f105c3bc856aa35b0a9c2fe51ab85720b328d4cc6f0cd5469e04e8416a34b1a742fc51a382020ad28d0c2a71e61467e02680aaa3371ecc3da87330f12466c168519d8b3e42d2891c66b0fca1ccc3c49122a2ab0d048aa436d8df61d5c19a8e43065605cc19c818d06da02641538276a337184c24a5199871a118c689cd13092d465e19c8368a32b112c22b85fea32712340c084e8a32307a447a518f813209ea8c6c7310e661e24335860b0929462e1a9864b0d2146266838494a05340a424b515fa166457a8c3c3250c553e960c28fa4a30b0b0c1a8832aa307390c8c0c32b035606128bfce390acd3cae15c8f2aa2fb0a942ff517b814e09da4e7c5b10b4a273a8bcc0db06c945de324862aa2eb042c08e51258d2e44928b9c027119d226e013889aa2e306ac1b14c6998d20dc28b7c0fb010145b6316869f0cf145ae1538370a2d30c345be51678c760d0434051659e6e17fa733ce671f2d458e3339082a2c31e243d94387870e0df42b84f7b85723dec844515f8cb245763ea915b8e561e0c891515983c20e2c2ba51579e56196a8aac72d2111454e25f8120a2a31e24248514f8c8216528a6ce4f05a5452e39482cca1af0ce486b5149806a0b2c8a3c4890c55451631284b2a287122408d514180aa07ea89fd08920720dc289ec0ed0d8d44ee72b87a08f23393c3c8502d8c5a40b289cc01f03f544de3508546a26b3f8c7338edca2670cfc53a4f239e461e2a684c39f03e615d2682cd011a1219f468251318e7e44be72782cea25b2d545a5867d16b144ae72790888f9f0cfc3e75129892e0b7416951278a5e40dc0c551258c7e1a42891cd0709213fae3338fea9f7706840df4d71844a3eea389c1970e2535a66b48d70a14f169c8534415871e1052890c0ed055d41a602f90689c7b067471e434d85120d3277cc28d1df1447e07e81be8f4b0f343d250c583324312856c4f3215941ae223906aa0c70a5c8314f6b8d423daa11bc289046d447622183f0a23710fc3f747ed833e1fb23f4c0610fd144260ec91089e0f06b47834cff835a33fa88cc3410f9142f60d98f649f53069c7d447d981c61f6285bc699216d010e02190bc9cbb1a5c72e4e178536385a88bc5810d454456045808d1fc5444e22e829f01bd4446331866511dd443e0e78210a21b168c0f285cd11e9442e017801b03f5442617082149c03073c10a420b9c02082a883c6270b3144162a78572a1ff03a435150f78c520bea351ce010d4543d622e81b30d16148a85fc1cb217d434e28d8ffaa09b01440924fc98726) (ReplayFast.packedGroup 6 0x433604a80931812317c7a3c7e91e8e4312625cfa11895178632385e121994c6606780cd05ca0d92625d319263a312c2d185a1097620c2625c0cf003200ac625883ca63b240c2d1884487cf00b400c847911760ea41f3531b890a13ba98cc841019e00640158c4b8426312c10f81fb186d4c5e018848b1a4244842735315866a099c14b83310356037a989c035030247fa988c54f006209041658fed1f32390c22b818108014c3e04a80971f314c3612083351bda09e407980aaa617146c7b7523f867e48fc9355307857e0b3a982c33f11e249aa97fcb11260a2f2277dcefb0fb13b9e1e983d5079a2edc97f8bc29023069430c861710224c2c06f83bd260e3b9a985c6190c2e0a841528596a61319cc7ae809301bd3b9e30b861b1dcd4c1e7168594a60b0f2c5e25303860a2ea2980c61105991516317804703f607440fb86750086151413b52ff80aa3d0a97ec0a504f53ec60e892ba8a3f147c7d84f438c5e3d0a97dc0db0cda113c71752f98c5a0c1c5d041098c3a19d492d8108a5ef49fc2fc4e9581da3a5297ac5550b85488631e9220a5df176c69fc697234a4bbc2fd470f9b6a34fc16b8dd4845f1c3c11747b7857218f4101914d0b0a1edc39452f386764bc63338e18a5530bb4108529fa53e00d293fc45d255136c632485210d21314e0d6927e985f314c6178c3e98a7314c110821d1b31314e6c582271b61086e114821b18a5385631985cd1c294bbe3bc8fa31cb94bb62788184a5d719dc13b52e9868e0b041894cff84820cbc1958627022e33fc2e352838aaa4a0a7dec4731f794b9e2ec8fcc9feb025414f8ff4a5cb37442bf8db2a5c70a341065117888e445a970c0e300ed222e31e8203111515961c7856498cb319485552df83d2078c4ee509da13a037a96ec22d00f54b6e01d8074a3df08848f752d9842e084c1758e84848f077412352d78996061296ac2250afe1a8a969c03900e94b461608314a24306b40c14e95850a3a548904df381f637ca967c1d70536084286ac04502451f062be90d50e161f042da52cd9fb60ec40ffc00d002607fa965c57b076e474e8e985d2a5930fec69052c789e2143c27452c58546085a961c43708c94b0602a81fc9e1f3c3c8d551a18f161e0c3ab87a306e2468429752bf88aa100295ec5550b2d46568ca85dd0b814aee02a92709b9b01ac2438dcca57316042be8de0a1ff0a0487f4ec38342024c07f8ec28d97016c36552b7812a024413a881e872b10141ca52b5812a0a6c06f52b3887e0ddc1d7524f834605540dd524b833a04ca903c54f0b8547de2ed85fa91e323c43a851978bb6170a771c339240d33ee074807699a315547f6491199f61fd2483c2bb23ed21d68af86430ca219343248875120d23f632188b491ef0cec47148f381da0dc2478c73d11c70aec18a48c39c72159243ac8751222034c062806900ce0194011801722e612f409181bb21121ca46688ce919ba382c2c082d720c9229e03380650c4e187c17d48378cce0aec30a47f1906e1fc447b80270976230a445c2c106760b6a435c5db20191fc63f885db10d6493c47986350ca619543ee8757114e1a6403385fb054e222c182924a9117465c86347f190d623cc31a924f00ce019447e86550fa6382c47184f90fe20ce445391191115238e43588f30c6a009c461865300ce12f4471830b2495238e03280692036121477188e290d721ac2d688f090d701a4033859d104a174447e87cb06724acc4358341114d4ace034806700ca193c94692b18c4e0bfa7f4c3351fd14abe7f6824123c13f062c892588e13071c3848fc0a2430a14890434d832e0d322c6c4f90b190d5634c83549ecf1a747b34ded866a37b2943c4f1250d081602f82048a0b01742824e8185223a02367c08f0d9d3afe02e8ebea55b0f4401e8074a3df1c1c35d8073000a0822752c08b1d493c2678481df8cd2095c0ef91ee9e131f0c35487511c9e3c241b852aba46e3a1a7fac0ff1db139467288ede9ddb3bb432a45e58bca3fd2741c5151f61397e24184911cbe3a0a954c29920c14a9e913926aa54b012404152a38122025c21852a18126025c276529fa4be451a94ec13705f5222618884cd11114a6e310862302354a662bb85730aa20e8a94bc6270c3e0be294ac58f0c554a4e0d98362a52306b406f528f889611fa946c64f0b3149b69368aa4a517154c2b952158ca24852944c5df24ee17fa943c50b1ff54a1615d927ca50717642e1525b81260254198484f867e496a401c803103e01c44275271812e49c2940c5231e0e49fe0d9832ca4fb0cfc18a50018186033c15a42f785ee480c1864eff9dfe400293dd25f0927121424952799eba13aa93bc2930532170a93ac54f2202176482f85c2a4e70a4c1235217818e485a931c54f0ae6498c90cc0550ae1074e31381d32431350e0178d42a4e30df401a526f840626e22c6c4410b191cb639682cca4db29ec19d8a44a4d70cfc1b5525b9abe4802630c02718c220ba92bc5d92019492627e89c4a1c7492492b4a0b867e282a4c4c98f133a0cec4d54987a4b6261c4c44c6198c230c48718d86845f078c11752698932128471a51478ca2451a933c5c724cb177c12352638a9e171c78185728c6f18dc774525f858a497a7a9c04f1ea54986171862aa4ab12a424e862a98c34954630525f858e00d292ec44f08fd)))) (q (q (ReplayFast.packedGroup 6 0x8b41158d848c8f026c422822b045a089406780c30032025401580930f2e225432391d50ee20ad40fa8d8505ca3642323c09b108a08941158797112a034406780cd0042030c00c802b213a0c146e68d87056a07ec3b78647263d1e5e422809b045608b445b8d5f06e1054604a930f02a2240a04dd30f01351dce161925a8ee3025404982c31c851dbe048809510ee242c42283050c7a080c3b782b9263e0cd419c827905b60784787476f819e03341ae802b043221dc45b889512160cec9724745a1e6331a323c0cf019a4374323836487d7188c88343e78122025464c8c950496326a0fecc950ac2328204dc09b03fa030c00c8081098e3aba0fec903012a21140a8c5a32506242a073c0950126039a04dc095012605440fe809b01cf0d4c8ea409b83fa054404d8c4b07ce4c742bd857f0cf60b5406780910032025401580931c96084c0fd8c2b1882301c5e88c550392093c0738c47069a1d1411b40e78cf60b9c3458bf301ce31421f3c0cf00320254015809311fe22444598213108207ec0f48edd180a30b4615872b0622088c7c841fd8136033c06681fd07ce243c448836311660cfc06780190056084c42081fb188e087c61943e783fa026c625857f07ce168c06780cd00560d8c1098847104e307c62343e7819e03340158905111e0d8c456833f0426311a0fec1510136312c0678019012a00ac04982c31c8607f41f3857f07d6214446f821318550fae625857f003200ac0fe809b0b46033c0158213103e07ac61543e7803200ac04a80930586390c0fe80cf018623fc42981eb0426210415a82f1915230aa0a8c09b1896212c178857f1216054448788730c76033c066809501261744072862706ca0ccc459923f11210bc6067802b0432033404a80931882301c072862706ca311c1998f4c82a315fc04b802d0032025425d88cd074e0f1462c8c7d19060a1c21f83772595039e0498c07032a025c6268377087e00b400c84cd0a121e643cb8ecd0eda0ebc1f583c1078a100c1d28c4881cb025c04a85c68137033c06685e10136478c0a880e701ca04a48a285990136178498c81270bc205440738903122a23b442285af11a20f9c47d84fd18e1054604b80932636178404d815101a2033c06680210186025c0498f5d261219dc26c864d019e0334178862724b60d8a178c0cf00561664954862a82a3025c04984f109da1884312859926320f9c3508661120621142d788d081cb15e462580e50946039c265809717f20ddc21f8091179a00b400c8093090a0edc690876107521db46d68bf681cf178462580d1019a00b400c85230fce12d429983a70f4a2342072c09b0bc2025c04a809301ca302462d8bf518be13340a840e581ca178404d80cd01ce48e404b82e718d9039e2f0809b1896039c0a8c0cd2472025c049864f05ce0bc4946862509de049c47640e786ee10fc2bc80cf019a024c1db87671d320d9416a82f1217e301c2668c5081cb312c5fe809717f20ddc0498bf1088a13342bc83f1088a440c3b7409b8bc215e46258061012e0244043802d003202540499321107a22640a88bd51106347c0728bf1179a2fd45fe8bf9099a0a24222837701ce2fec04d83eb080610345fb83df0749026e14483110ee61dc43ba87170dd61b44862809b001e08da073c06101ce3b3a441cbd501a200b406680c3012e024400c809501261f9c4418bcf17a6316c5eb8f5d09e612ec23f83a918ae31725ebc095012e316c0488bd3005a006426083a70a662f6462c4bcf812e0244016801901260c445e78c1317ae13041d3853318222f6621687a525e12f5e04980cd018612fc0dd8c0291071f9c068802d019a008406180970032024c5eb8f5d0cee13cc25d91ff08fe0ea43d2888297af025c0168019012a024c26084f1074e13b429986290f4a0ccc44147e781a2033425b852281cb20f444c8bd50af202440148095012603945ec8c1718be0c4414487e70ec23b048218c3d184e38cc5f647e7812e32241bb843f076d03962bc8097005a006404a8093088a03946098c5b06220a243f383b7076a0dcc1e083a718f91f9e04980971826041c04a8c5b01222f5c3b087651d8238ec8218beb18722fa40a387e681cb15e404880930fd21d843738c0b01ca2f3c18881072189302e3f487650f3638ec222819b012a024c6048107099a3a2c86683470a1103962bc87e91d9a11140cd8061010e024c1448c190ec603940738c0b182a427c2fa859c97ab15e404b809318ee303c5ea8c1918f52f5604b8c7701222f54016801918c613041d385330f4a31d421692f1881a22f2631c09718ee02445ea80d1005a0334061801901263d7429184f3097611fc1d48c7918af1e9420488bc9833133483748998c82049a41ec641024e024c04a91d5019a030c00c802b060207ec41e8899183e223c41385af03d2220c26081c11831307e00c802b03f60254049833f115a307c4164899803200ac0fd80950126241444c8847183f07a4991483d803200ac0fd8093012a47540488bd518ae30cc1278c1f107a209a60fcc33019a08a46318f3b183d20f641e882d256e157c15392f0a6434c84049809523aa2254481801900564c92990c3050bc224544818019012a00ac049932123aa2254992c84503f607a46199323980a0c44616532190ee22dc1a08c66a63f02540498335065d) (q (ReplayFast.packedGroup 6 0x37ca40fc4bf06050f9e5f083e717de088467e47a58d3a17ec8a980210a66113c08f811d0932207c78687a4905b045c0c1481f8bbe113c23b881f01264a4240fd2c91c3a1e965f08cf107cf0f9c1118bde8edf059c09042f1985e1e943b782f08ff30d0450547f192f626923d2cc2f045208ac10f8c428c8f49dc2ef85fa82a3198c3338a5c804312dc010409b8c8a48b2010c64709f2008408e809b15862aec2948e6d10e1026e34e85f90bb2174404d8abf156618e4241867f1dc21fd204dc69d0bf217642e88601054e026c33f86390fe22a1204dcfd50ff1008604d8faf0c8e1a742fc85d90ba213e408e86531c9a054401088cd11b2231c45e86390726172c33f90250fe90546323809b1c9a147434e86010c86198440184a3093212fc7d785f90bb217741538f0109f2047c08e862d01be3cdc07992d90f4a0c0c0fb80570cee3a5c2dc91d902a227944cf8a7d1506078c1c9912882a305443f889b1157a078c55491288fe331a4294415193ee021c4f040578d3a18b433c84db0242054402b86270aae156408d80348f4b3c1c26e902d058a1e6618184d9a5620542162c31d1d190546316862b23b20b14933409b8d3a17e42ee8f010c02047c08e881f013606b406f8f3701e612dc78385230a821fc204dc4b70d3a17e478086010716191c2ec85d1054e13e408e84d90c863b5c87a81b102a2026c3d287990cfd026e04d87a595862aec68b878320e9026e31c863b156e289c68b82ff05861e2c542809b14b11e663fa8783092d136634e85f90f32207c34e85f90bba180408f862d09e613641d086430a3a44142a7862b1e6e074a323c69d0c021e94416869d0bf23c0430085d9093e191c3d2883d10820f341e48835036606b463c8c1502a2313c2bf828d05ae3a2c36d86dd1d321da485f820f18ba004c2de83b7087e321a41ac69d0bf2176424f864710820f241e686010f4a207c2ee8f01023e047431680df1e6e05440798c4f0afe12dc41a852300aa132c882906f07420fec643483d8946127c323883d079a0f245fd483d8946127c323883d07962ffa420c11f0d3a17e42ee8f010c02127c32387a5103e418441e83cb185120f608f869d0bf2177478086010f4a207c8308d828f4b127c323883d0f4a21046f883c7191521061e583c3190120f634e8601093e191c401883d1bca0f0c6ed483d878a0f246ec480381f205bc04246478c8e047c34e85f90bba3c043008803190a2f9c40f90611afd20d641a910524d207d241ac3a1074e0df471585410a45207e00c802d261e0e9a401c6470d3a180407c808502de3782323c69d0c02191c40f8803105b03e4413c0490101200e0b78802903f03e404248039bae0f3c6ef4647823e1a742fc85dd1e02180403f90610c8e308a3f8d26307411e6674b83fb0b721e5e20c83a08c8f047c34e85f90bba3c04300807f20c20f546be4407874e00cc9604151a0ee44140a88219003a00cc1d341518c5a19143308213221200747ce411f896e047443a836f09f21fc40348065004e235427e84b3090a22fa08ec69d1096176c97787790bf213e4299836e819b05e43e7409b8eae3bc203fd30f012a4a0c81780208057319488c4021804201fc015811f11d900ae015809b019a030c0dd802102a200a400c8093023a33620a8c0cd018606ec0a880290032133408e849f19dd054604b80290032047467540d78c72407a015c021005a00a400c802b01ca155425e80d6824f03440668097012649e208fc49f012e024c98d407f804200b40148019005601fc25d80d680ff12fc320812701360064014811f0c8e030c06681bf0042033c04b8093060601fc15a87710936127c85b84ef06c605420bac2891d7d054604b809319ca33bc66c888919d501fe181809b003200a408f864702ea030c03f80cd037e008404b8091012a00ac049815103ea07ec9758e970936421415b82e1080e2f741f3c225045a33da0a8c019018601fc048809504ea2f74401815107cd191e06680c3037e21e2203c407106905d61dd802082a3093c1268cf2813712dc04d40e78422165a04dc1511089021e15d92a68043026c06680910052006404a802b0c8e008432280e7044a08ac0ba8087211a1a7413c866103f60c0479d811d19ba033c01582130ee740ac355c38b2251021e07380210186033c15a822b045a016c04b8091010e006404a802b012607d43cb8d911b2e35846ca8cb91b1a084c17482e5087e0ddc1e680e30af234946c983b1032a0a24355417581ce008432286710cc20c04115822d019a030c014801902ea04740dc8ce104da336a0bac0cf00561e5c7d0821281cf008406680c3012200a400c882d0f321dcc1808175104e039c3b8811d0372211c40f86631e12324a0bac0210f321dcc18082e505aa033406180970122021c0148019012604740dc8ce910f233646498ceb19ba10fc0ba80e30afe0a1c73a48238a7618023b9c645019e0334725866106c619c43b94799804219140938093012a4754413802900320c0408e80cd0186025404981b919b2359466f4021819e03346c48021105a208c181879910820d944238341107921066c480210f320c0c31f8697242605b441883cd19d120f60b68ce48f33059c1814021844a362401080cd01a2030c067909d0606059c0b68cdc8f2f033c061801900560ad40fa876f844a) (ReplayFast.packedGroup 6 0x10a0f7c62f03de006c01883a715fa0acc0a18163008507be57e84610566006c0a1815b026e2bec02e82d50c5e442c57f8147020a008c014802f0cda09245848041162217e42b0927f161e067409686d50d661bf46fa8af704ce2c0c04681c90d4a07bc1b9821f16163f04580415b8c5a0c1458241439d5e21e209ec62f221604f401d8b42827b03ac317910b02861afc3bf813d16ed050e0738b78827b10ec018801b0c5e119420180ab07522c742078b7081cf18b403a8077028e08ac8b44045804600a430e866d0c3638bc0d881ad0235010e30e861b0086068c0d0811a808706e426181be807f0acc1e08799007e01140218bc9176e2f0c1e688271619010e3cc803f008a039c1e086190c2e187433a85f50b2a04f45de8bb1079a2c244018df30086056c0a182fa827b186402286170bea16543cc803f01ce0f0431786750c5a0acc68883a107c211ac2138473027a0c340a181b7012a3cf409d83c10c2e1874316861b05fe3e8c6d741b78c5e19d413c885d239d050e83c907704f104f65d18ba9079a2c12073c62d060a21d45d18ba1174e0f341f08b04808b00fc1e086190c2e18b415880450bea04f41828ba11e86387c00e80e6808b21dc022803f0f320f04339862f0cea19b42fc8b0d176e3b9c1d08845107904f643b807f007e0f0415887e110e60ac443b807f0fc217d4022803f0782186430b8675056609240a18b0910f23d0c70f813d00aa06dc2cb4143856221dc03f87e110ee064c16a803f0f320f040a1885110a61f9c0984877807e1e641e0862f0c322ef45e483a10bea106c2e0403f8c5a00fc1e98877061a05b45bc4877807e15161e98ba8807f00fc0228b10807f18b401f8305008a2c1201fc3c50f320f0430c86170c3a19d401f8bc3161637cc2fa88350a8a010c0ad859505f641e413c403f85aa01fc3cc82b1008a2c342fa87e110ee21e409d803e90f318b41868b0490ef186413385c290eb18b498148738f32064c422804316122ef4253885110a61f9c09882d5169a4be40b18b7090bb00cc00f885c90a72d7c7a18053167521463168147061a2dbc5d3854309911f9e36d879d0daa1bf402287990782092442887e704ce09bc4228b9517062edc01d81c9045617d424f81ef177e2ee42d08e8116e206945d548519c761aec071803900e608ac89447e78c5e186430b86750c5a0acc1248b2f166a387c1d08f430bea165c2398055099206de3f38278807f051c0c98045036e04c401f8b3907a62bda0dbcafb07a62d9a01fc03f071601143cc83c10566092436a86b310a20e343ec8b0d15fa06dc7c748518db61e7436a86b30ce6092420184330862027c3ec85f5206202dc05c8b130af2174a3f3d2cf05aa064c0a384b91f1e100c4288f4300a62be458a87e7167521465978b0916be1f9e3ec86c1026101161e082b3010201144018b488f330f043cc83cf07a22c444018ba88f330f043cc80430fce21145de83d5161121160278f428fcf118497f83c907aa2c2a3ccc66d08c217e41e086730c5e19d43f383a10f3220f621785bd04f11f9e1e08bbd07aa2c244018ba08f3319cc31783a100aa10bc1be83a68a630c345b7452d85161752243c6410bb24af210ec4871b4236d410e8c72890f121c112821f1861121e6c3822b18890ad672181ab0655015e243925280431a7401086430cc23ea43f385fb108a015c41a811f9ad243bc61440578c5a1a7408e8021056a14c43218679097e20f43f385fb108a17642e884a30cc2118427c805704ee090429640578c861a7425f84a30fce17ec42280570932177c08f924105fe13660e981f6823f04740d9836506c647642a781f680af008434e862d056a19e4298883d023a190c3f385fb0bbe12fc2518499089e047c882827b09b2030c063847701f6148c1d084dd0f32015c1b24799804218b415a85310d3a047432186610fce17ec4228679097e136422780c70a46136c41e827b094612643cc44d9804218b415a853124ba008431682b50a621a7433c84f30c861f9c2fd8845097e126425190f5107a09ec20e84d9248120f607a842924b91f9e08e8021056a1a7431685310c8619e425f84a309321984227811f0bea040492e84f3083a1f9c29192e70b823e8c06c884110a11e9631583250b8d1e862419005099d0b1619f8341141d0ad634e8643094612fc41e85d90ba20ad43d28661004214cc33b846109f2047431682c51fee14b6181852d1346265c04389cc8a5b14b43d08e0b10a626ac8e689a690a71eac3ab87a30e560dac19c82ff056e0b3a162c643093220f42ef862d058a16ec123831f0c550b1634e8643093212fc41e85df004219842998677089e047c08e885308fe485c291887306ca3a3416291d90b723a5a439c69d0c86198415a84bf0606128c17f82c3066d214e2ef8677089e11dc42381b3035a0c0c8ea833690a3189c17f8302908f148c09380de907b0ad4010869d0c8614cc330844f023e047441e85fa856b1a7432186610042211415a85fa908b1a7433085df0bb21264420c62d25b11e96010869d0c86198431687a5056a17ec2ef85d910810ad63168101052a0ad413292831083126496c47a580421a743218661106a14cc227811f023a1e942fa883d8202497425f84a3107a3c442918f3d07f6171241ec2650b8617141818627012e3e8c17f483582de))) (q (q (ReplayFast.packedGroup 6 0x15ec656857f192e0a8c03387690d7e3b3403f843900c203b47e78883179603dc06f8193034a1d8c1418c9e915b3894650816b1c8e325402085b306e6223c21c80611e7606840d18c91191e022c08383af0ec21d743528395039222a665285bd193116ce7128ca106e605ac4478cad08de15ec81f8c9b0ece391c3df81fd0b66194c1868c9c912b05a464e489181da119a447c3cb07862f2c444ce251941220e0478ca5011a326423785bd195921e61748c9c8e3301e4112822b192e443c64a428b85161c6243bc2e51939214e0468ec68d9b03ec42983c10d9921d67138c9c90a70a3c223858110e6214c3e285d290e7088c655485d88de32aa429c581088e3b3476a83b100263462428c16f19392116076828f04420f2c88b483d834e32a2413c07f1955204620d8ca08fcf15f41118eb90e161d347cd87d9888e11246518799893e32a238ac57d04460a0437e800b041242ec38546fd8502017c84341358afa1acc09a46c5991e1ade2568ca88d6700040058e9a886f023c21b8f388a63102464e446f850a15ec1e4843923a60ed2232c15d19391026649814d02aa04446488199032e32a464f905720b614440de44059956087c64a8fab193905660ac8c9c87c316041b98447076d0f5e80a88e2868f480481c914c856b457c578426fa2662a7a133c341067e28420b8c4a502e108e6871926c836f28641a38a4a82eb1c5411b4171893618aa0b1c4bb02bf12f4186415b866a0ad20a1c0391e2104de258862a824b497c80c40818d3236c2021c0431a2a10346534043881e101465240398072010c43c8afd02da00e4582804381022d2402182b31f0243540af8b6e81cf17642fc40818c5a05bc1864045803e0efa01cc0450c5a00e41868167167d0116316803902da0c3201fc08d02e900e6021803902e22d2201cc039165206dc0b68b1c80730114075803f00720204230867503c209e4124907d081204dc040803f049201140758039007601d435b86b31bea010c31680e7024a3bf40298b7081cf020401f8249008a03ac83e84090072118433a81e104f219b40738b50826f19b45d280e78b7a17e2022c0450103051c0404045808a02060908080808b00e4021804502c604940298b7116f218bc316822b0ac2457c4e84045807e19d401c81e104f2016c02186170c3a19b415982b116a62c542fa808901c64b4c5ab8b590d6a08ac59f8fa90d1a2d542248045167a06643d48291051e2d2c5a381a51d4e019c23781be808b19b430b8fa90d1a419c7dd912d08f226e201cc03f007203ac0ad804504c621743178d73026e0ac40a181b7028e08e40738b2f255a1afc3bf8465086a10ec21c8b3717c64182073c0390286118433685f902b60114317805503f6073c590803908c219cc131885d075210bc01281b7028e03ac6b9813705660ac422b8b391eae039c83182251632064c7968b2a847318bc201823900aa0ea211cc147164a2cbc01e8fef097a2ce49419077219e2c8459981cb050e35c20a1c03902b60114131885d008609240a18239081e41345a6423981d641f40a390510101050e075862f00aa0ea4201907d028e3d140404039807e056c02282630c3200e40a18b34836f18b41868b288073011401c82630c32092494185c320ee17d45c98bc91732072c143822504723c94970404582b604dc02d867505660ac41248279163e025404480e3007200fc0db814700ea41f435a8267171217d40228fa9171e2e0c5c5840d08922e1c2258f5716b606743d48291051e2e045bd81a500ce412a133c15b163e00fc07181b7028e092483e84030c5e10242078b8717060df41d48053168506de316916882b709bc02181b6828717d42e14137856204dc0718b6b1dde2c7209bc03f026e056c5b58b7104c62174317862d049201541d48403163a050c83e41ef80a604920adc26f16d504de09b82b10492056a0dbcb4302e3012c0924161880a4b0a0adc03d0c5a2dac5ba8eef07a22c746fa86c50d7201d40a1c1470a6104de30c85f5026e2daa09ec67d156104de13185c2808b00fc2fa862f0c32185c158804507420f5c2ca8137042645045c68b8f170a2dec1478225222d04de317801d1ea904d614782251e71039e317867505663cdc79e80911ca5011601f8249080611c421381b704c62e3458f80390fb21b1435c80e6808718b402190f900862dbc0b1812080870204317910b0c3a186c0228135023606845b582b1005e011430e861b026a046c0d586170c5a010c03581a102e20c1417f82130af20b540d68147020a00ec09b85f5007e04f435a807904562de209ec1930da61dac0968b6916ba3a045b24137805e011430e861b026a046c0d586170c5a010c03581a102e20c1417f82d5035a064c0a381050ce619b40a18547027a36bc1e0813700ea3a745b1413d9f8217e209bc0450c3a186c09a811b008606840d682b3078204f2022c1390c360ac401180291e6e04dc30b866d056601147a585f8828703ac5ba816d174d04de01180290c2e186c3f08f51027212ca040c62d061a2d22021c2b30036050c021801b097a0202021c2b3056207bc586803f15fa17d45898b1102b618bc8858aff0036050c01880230052185c336862d1e9e2c3c3468043074e2c242b08ac9158e26cc33e85a7160e20445624043826e008c01486170c3a11b483182f902c2) (ReplayFast.packedGroup 6 0x1f120ecc3c107c632ac7b98ca080e7324c01b8ca7087203dc64b8049034206945e58c91193e03ac3f54037855e32ac07b8c97044a324c0d181a1034a323c6488c9f05ae00dc0fe8ef90db638ec0028e990d7601cc2bc92e2806f00dc0748c9b03b617d46564037806e03dc64b822503260764651857f079a4b34106c28d1111076607b8c97044a1f7c654803703260834652808f03b2327c8348ed5107a22562538c8e907b0a3416b8207001e3af2106c3db041904d6112828f026908361c180f7192e089406d90311c7e15e41068ca1007a0f4c03b86b51d623ae464c87978aaa16f42cb420da062106c2aa8796806f03dc64b82250fb232b43ef8ca9088a11046518ca5006e0f040d8c5d9206100de3ec8cad01721f7c6548445194606c435a8441194a0e0c03b8037007a0f6c650841b2076485a0d8ceb1017e03dc64b883d0af23ae41068c990362323c16b888983b2327a0d8c1b11952110443ac5bd194920f641e88518fbe32a241ec441194a1f9e1ed90308f8303a4157cc9300822f2a128c285055d01ce039807901d60f4c1e68ca71942387c65141fd834606846478eb3192107660d28c9281ef1f0407b41a78bea329a07bc16901ed04ee43b8c9e81ef04ec6568c8f1796076c07b413b991e036409d821105aa05a45e58c930342069c0d28c91209232a464f8251249504ee063801d03fa2f2c649883d039e325401d81d7193202340ec813b0326324c0d081a519220ccc64f831105121f9c2fa8cab194e0f54075843b0d951f9e64c8c95193609d4125897884a31b5436e8ec10ed209440e281cf03ae325464c82370492092c72a8c9a84a3084c7e08579194632ac22283cd076903de64981a5193e069c65481a1192204ec06c82510426084407b857905aa32b475986db0f3a3a02128cc93034a327c0d08c9102762c5c0ec81cf03ae325464c8333062226440c886fb0df219ac3aa825112f245ac13a415982b23aba09dc169027507f64288eae827732ac5e580d9045608b464a8c9b20e2324c72a8263250503de06c821319563f04651821105aa15e40c980c7027607f45e583cd0fbe32a42228879191e03dc1da47df834e324a0feccab1d5e3e54023920903fa248a09dc0d9042204ec6478cab05aa084c2bc819302621b7471d87690d7621445e583cd00f2001c1d945b5992a08ac655434d8f361d920edccab193a174406c85b5192e0d3464782e90422085c0ed84a71bdd16d62be82250b6a1f1664787c18346324a2ebc4a7194516d61478c93034e06946548c9f05ae0834385874d1d010d3664981a5193e069c654867d089232742e8805d069a03ac0378ca719561a4c2da87c10f8a3b341da806d13720f6c651434d834a327c14881a7195219f422481a11922022c0c980d901821b443a4874d0bae15e410b907905aa0d3464c47c1834a327c14881a7195219f422485d70b6b036458a85790af6084c8848ca303b605c2281c00d19320edc2bc907888cf4b3c0468c98843f0b54108417580d201fc06f904b05420a5c64c8c970fce326a030c28f044a10d422c844d08a6175c6548ca7194a0f5407584370a06119a01fca0b1935004616a806b00c210e407580110d6a1ae43af8eb1007e0574647820b192e0b9483c8c9f02ea3262105c3cd044a15fc1054011879603ac0a392dd00f64b6c64d8225192a325c0e78e8f05d20044647403f88722f2c2bc8f18802303ac14a83c900fe019c0a3843905aa0b9417582e10426327c2bc819b1036328401f8c9525b61ad43af86d30fbe0044096403f83362c543b0805503ea0414131803f193105d60cd888282d3010464940f78eca38ec098407d81fa3d5a020c041193a01f46518cab1c4e32542da8835194d01f607b8c9d02d20f740424049992e32ac07b807d195a05d464d88951c8e02147578c950782012410f81fd0f8101f664b807d193605d66558223008332ac07b816b1be602147bc8ca707ba32540208ca280fb325c03e82d500c632ac03f829901ee39542fa8249194e22b4651845b10ea418c07c8f571932327c0d08c8f039605d203ec063195601fc14c807d191e39542fa8249194e22b4651845b10ea418c07c8c99193e06840e582d702eb05d4648404180822222466c3c107a60efc1bd8ca090eb116c07b8063012a42bc14f8c9f01be3d5c14681a1191e324416b8e8b0db63a6443a81c7119a081a43ac87519292afe656843d01da15e413e84a7191e01740cd820f192e0a6c64c90730f3a175c33e8798841f066c02e82d710261d8c75e8ed5001e083a409c0090016204a554cfa91925286613e8295052e325c64f81cb05ae083c36c8e8a94231f6465642ad84fe092c1564a0b81fa324a4f2c145191d278613f824b1eb23bd24d1c75f10ee383c7018ca30af224561da890f879a32aa482c3db194d23fe64e8eb7192923ee2be8caa825f0044009812f0db2082246fc7650ece38ec74c812f001e0822466c21f195503e603180f901bd22de1e58533194d220e04682890ec51efe0aa8c9c8ec30dfc822475d8786328402483c110a2020a2d9c57f1955158607b90551796223c113803b11650e560d28f3a80830dcc4478439075e158402083730ec21d741ca85b3194916d61158229179622b464d45b38ed21afc3b387bf111e22cc5e585b3115a115c64d88830b6922ce07580769107)) (q (ReplayFast.packedGroup 6 0x326c1ec86a78222328211bc02f006e0bf414a823689630f745e584051c761aec36d8e9907820a1c29884b1193602e417e44b187820a1c0fe84b100ed14c611086c709630014103440580da323c20284af833a1e62202c06d191e041409942fd80da323c02e8287020a00c42028295052e0a4c64b8c9f1932066c04682fd0ec604d465383db077e15e47e284ab8db242fa202c023005200dc1baca0b01bd0d2e5058f32846f1f1465685910425088e017821e82b311642298ca9099a32920aac287020a00bc75e814185aa085209cc2c7228504de5e581119f9e32aa03ec6ed0e961c5c3748ed503960b5c11b820705560d2a036c287020a2c540888113022a3244045807d027201b46568299054a0a7c1518c9b193e326464b87c10622017c0a08ca3095a32a409b8ca5218a1104756414180fa01b465682a3192e050414f8c9903960a1c00d80c90532326c0aa85b30411055611081591795050603e806d195a0a8c64b811119220a9464f829f19320c440e58287095d01b603e814119360a4c14a8c99192e088c381806d0af23ae420281fd179501b6111870300fa050464d8295192e017c0888c91052e327c1498c990622072c08983330272022c14388510d920dd465185811a32101464e8bcb00da324c0aa894686eb01f40a08c9b052a325c0888c91052e327c1498c990622044c19985d109561a4c6548cab0cfa15f453c42238222324403e814119360a5c64f829319320c4414a8c9703960a1c1114141822a044c0178b1506ea325c2588ca30b26050410a44b186ea325c3e084b11796174c64e81111922044c08a8287005e0ba429882148ba708b465544b180fa032400d815886eb21cc3e084a3195211241ba44098f8216046858c9510ba1b3465343758272017c0888c9101160a1c3b18ecd1dca3a642538ca30b02438468c4139822232440cc858680fb04446488409194601f40cc86b680fb00a4011803706ea037c6499055027232b403e8c9b087a03843538c970222324404586fd027232b435388fb192d102609c8cad081200a4011803706ea037c3538c97050e324c070804120aa223c88b8bca827300dc09c8c9f096205041b244b18052008c01b837501be038409c8c9f0d4e325c02f81111922022c08a8113050e2c5433d86890d1618ac65481990b72329422084cd01821e6c284440980520dd43538c9707df03e4655437586ea032c09c8c9f0d4e325c0888115026a0d34653844f089613bc1f78c91026a329c2258ca5089e32a4266844d195a167464b8135194e1134651858113850fbe0fe8bcb1da632721bac139193e0dd464e82e708110dd621a86a7192e017c0888c9101160a1c77286d10f3a1dd42588cad06ea114c1f74375822232440458287086a1a9c64b805f0da21dd425883748b0f128c6544375994a32b421a808b050e017c36887751dca1e748068375099a32a422c83ef994616042e94375886a00c400d83f107de0ddc1ba8403194632841ec83a4896310d422d845d08ae328c6548ca5099a1fba257c70304473b0411d40f9806e088c1128c9b01f22f2a09cc13909620d340888c910d4e325c08981151112017c58a84af0c5616ec38944b182720d340888c9101160a1c0cb86a7192e017c089811511121b443ba85870dd6041458a8ca91152329426690c5062232642dd862b07e20ddc2588ca29153324402f85bd0e271c4c64c4889962a222465484450882328c65281378b7204da444cb15095a328c444843f194922262dc84af0c55161e09c834d022232440cb86a7192e017c045811502260a1c01880c10b0e32a44448439095a328a444c139022232440cb808b050e1a9c64b805f069a03040148023006e10d443cc29101bd161e58a843b088a328c2c38905219d0d360118029006e038409a80df08a2329a09cc11119221a9c64b8023005200dc656813901c204d406f8ca7089a113c2258ca319523294266906d069a1fb209cccad022232440cb86a7192e017c045828710a21d8c7668139094e328c1f0906b19420f04952890f1795214608981110892111c65484ab19451a9e43c88508b27162c2c9862a8a632c542c48cad088e15e40458cab079a14c43534291a0aa324a144c02f04250a1e143888902760b1c58a8291051232b464c85bb228d2226143827d10a300bc108483da18a32923aec3cb0eba2f2a377ce3d191d16262c49294850f325c1468c9f0502326c01482870046418c6494287992e0a3464f827d006e20f41b1828f195a115c652845b19460ddc22e8ca9050e32641468c9f017e041418783271922133486286ef0eea0fc241ec28f0bd632b23efc68d0c3e17023e3c19f08120b9c64f40618afa0a3c11282090e161dfc3a680608f8b10f42238443194e328c65280970fc11b1e1108cfa8383051c0e042af85323b620abc1571d9508363e38c9c83270b5c7e392e280933a6485f4037855e012401b8ca701ef0f546554049806e329c024843b10a101ce24f8ca28093324c01b8ca7026a01cc07b8c97032601240d081a51796324464f808b051a3ce40fec225195504d607582ae80e70abc2bc8073194600dc65380f7192e017c0c980db03fa04d41df903106f6329404790590d8d07f607b820d192d04d60398ca301ee325c0c983d9195632841128135007a32b436581db811a023c454407380e6) (ReplayFast.packedGroup 6 0x1240068ca9004601f4648806d19363d6c653805d192e0a1c11b8ca30b02223c8e9906a80db08dc651805d192e00346548049004600a464980411e9e2f2c4228ca68093017464b8237194601b464782870166012409c8cad0b02083c64f8297053a326c64c887310ba3ae4653870b0ed241b41f08ca51c363282024c0dd00ba325c0068ca9046e328c0368c8f020a02d409a87c1194e326c1ee8299052604cc6568c990db61604024413980ba325c0368c8f050e0414152829f193e32640cd82d71e9102ce02e8c97001a32a403e8c9100da323c143810509c6329404780b3027232b41528c9f03363ca209cc07d1922003465484e3194a132c02e8c97046e328c2c0906e816703740068ca900da323c08280b5026a1f046538c9b07ba04cc36a876d027501766498041179604e42bc806d191e0174059829519361f04143829b193202341508c9f03361d8c7668237122a328a09dc07d192208dc65184cb09c6446c652413981660a5464d87c100da323c1508c9f03360a6c64c808d02a902ce0598237194601b46478105005e05a45e583cb051215e41da87651c76084416a8fc5027502ce0068ca9004600a46538f4f1925003601780b3192e0504150821f0166325c0a082a100da323c0ce8237194601f46488119022e0a1c082802f162a492c36e876902723af4046808f001a326465283b70af208642df82f30c5504e60178138828302cc64b802f0282076c3e08c9b052a04e609c81fd8af2084a0edcc9f03b608dc651810500da323c0a0924b0dba1da436b80b3192e067403e8c91022e0174143802f1d7a220c0068c99076e0a6c2bc90190431076e11b8ca3020a01b4647814124961b743b486d70166325c0ce805d050e076c75e88830a05076e03e8c9102322c543e08c9b052a4b642bc8138828302cc64b82d500da08dc27c807d19220464017880b042902ce6498141193608dc65181db195a1604188806d191e067403e8c91050e00dc0fe808d0166204c64c820f05aa327c193835c83fb050464d82371946076c6568581062201b4647803703fa088c09c82d505ae0d7464f431180da323c0828293052e326464f82d70956492a0fec1db195a050464d806d191e041418781fd052e327c16b8f130e8e492a0fec0411796050464d80fd046e328c0ed8cad0b0201b4647819d00fa32441438023006e088c09a8ca71d8632940fe87e90372051c46f42238282326c0368c8f033a0a1c08280371eee3a8a0edc141193601b4647819d050e041401b8299069a076c75181ff828e076679d8c92828301b4647819d046e328c02e8287020a006c3e08141179607fc65681db1d461b440a3876903b2020a0ffc7c100da323c0ce823719460a1c060c58110e603020a0c7c100da323c0ce823719460a1c110811b8b6603067ed81ff076d01f603e8141195a008c014803705320d341ba8141195a01b46478195011608dc651805d050e10d422b84510da23294653876906ee1d741d7407d99361f040368c8f032a0a1c045805d04461b2476080c1192e046c16b8c9f05aa01f41888c990182325c0e58287006e3e12188c06d191e00dc0a08cad193601f408d82d50182325c16b8c9f1eca32a43e08195050e022c02e82230da21e7c36486e7020a0c4433d8509099a21d2188c03706ce16f4187883c844701b464780c1192e046c16b8c9f05aa326c03e8141195a08dc6518037088a3e0c654411b993601f411b8ca3004600a401b822319361f0408d407d8f82050465680c1192e01b46478195046e328c1438105006e0a9414f8c9f19320b5c188807d023605ec2228439099632a465385ed0a663b5a0a0c0c1192e01b46478195011608dc65182870b02111c0a084b119361f04204848917960b5c2028c9e8963050411b8ca30182325c2c0806d191e0a4c50c8c98828308dc65180c1192e16040368c8f020a008c0148037028212c407081350272037c65382d7089e112c64f8ca9194a3d647a344b180da323c0608c9709120b5c64f82371946111c0ca828701160174772879d0282160401b8bda891308dc2448ca2828308dc65184470182325c2c0806d191e06540458287020a0b5475e8139846e328c0368c8f020a008c014803701c204d406f8ca7089e112c6548e3d1949030601780c102721f046f18c9a827305cc0608139005e050408d4139846e328c036802f088e32b4151813904311226223811b80da323c0458195020a0a1c75e40c182e608dc651806d004600a401b811b05460304111c435087221e2060c06d046e05cc08d82a3069a323c0ca808b00ba0a1c0608e3b04463a2a08dd29b23861654312811a880b0a5c14e8c9b19321f04110885287bb01b46478023005200dc7d18101193e3ccc16b8c96846f08dc64e905319250bf61938c98846f01b46478287020a08dc21a845908a611346548ca5194e067404781351d7908de00d823707ba329c17e916f17950bf617e8c9b07ba329c018823709120efc0368c8f020a00dc24f8ca9033a04cc71d8405028e324c82a8e7e880b1f042bc806d191e0a1c58a91ef192e164c2c88117195a32442248ea485fb0f746538023005200dc17e8101055e28421eec799026a00c411b83bf0af212240368c8f050e041458a819d08763af404588131922325c08b8592846f101471d86bb07ba2f2c2588c97046e))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c97187071d6238ec35a8fc500061b1a036c0110026325c14087c100d901860088013192e0a043e08061195a01b622380c080c3012465380110026325c14081691796088465584510afe205472287f3194a32a464985390b7a326475c8eb10d6a3f3c65083df083611fa024c0110026325c1408169179608843e083cb087216cc351404380b63e2a009c061054600448d68061002205a45e580490ba609f41518cad053632641508c9f078203743e08169179600dc03680130d6a01ec0a38042802702343e081691796016c01b87110eb21dac3d485d5033e065c649867b069232a464885390a4608ec78384cb00264474652406d854632b42248aa919510126030829b193200443e08169179632ac11680490d863252024c01100c20a8c6568cab02d22f2c116829b00ce00340e78049257632841e99283206226d42bd8ca28093073c00881691796018414d82a304fa03740678067001a32940248fcf1942015401a83810b910186033803700c2329c7628ca500ea01b4651407580c2329c0338037089a01d2036c061194e019c01b806d1952113c03ac82701bd01b60308ca700ce32ac0088169179600dc03f80df08a232b42bd82851c8a017602e8c9c80c3019c00882a7006e32ac03f80df020a32ac0088461054e018465185910bf901862bc843502d22f2c1ea80110f8200dc2378cad08ae32947908ecd0ed21df435f889125ba14940e08c928023326c0088caa80bb1f1c0ce8c8e80830f2c459401182d22f2c03f80110af204cc0208c97017241dc0a08c9500760174651857b079a32b403b84570d6a01f4652405d852a03e2020c01100fe00dc2be857f195a328c14c8f68802305a45e5804100ce325c112883f00820174008803703b10046327806900ce0fac03282fb0b3a328c0b48bcb0022069a02ec04100ba01a4033859d01aa00dc85e90b706c901760b48bcb00ce325c1128069194601940598c8f006e327c146819b016a3cb421c8147194e010e7658c92808301fc0b48bcb001a00dc58a804100ba08941158133192e325464e8f331d1e073c17582e91d6e10d417080b30ec232841e98043194607fc40d40439942327c656845908a611341dc8ca90d2a10b4021813c80bb0104656807f02d200dc03a805d192e16740308f3d01be32640368297011a3ae464f8ed5093e1f648348ca880bb01d40208cad00fe05a45e5800d006e3ccc1de8ca323860f3409a8ca70896113c6528ca906ee01743b486bf02623a3c64a803b025e01e40598147028904c60b48bcb06ee01743b486bf079a01fc01b864f026207fc03c413582d22f2c1e6807f001a2c5409a812f192a3a3c0e7864f0ec2328408b803d0ed21afc459407580fe01d464b80b9052a41dc64a8141025e03e4651414182d22f2c00680b30277083464941399d0a084a097c16917960f3401d84351fa501d60208cad00fe05a45e58037051e018479e80df193201b475c8eb10d6a01d46518447016901d60b48bcb119a05a45e58077007a32841bd83d9077d0186147807f02d22f2c01b80dd086a01d405a8ca30fc211642298ca7195232941ea843700c206640cf81cb1922327c64c832720be071c64a40b5879a1a8a03ac169179602d4059404180fe05a45e5803700820a6465380df026a10d422d845708ba328c6528ca91e42023c3b38ecd1d3201d40998fd70076325483b8c970bd604ba099c169179608941158c9720ee325203ac03700fe010465381691796115c652845b19463c843b486bf0ece3a64766808f08ba32a421a83d5026a0a642f7812f192e163c09881ff00e904c60b48bcb001a2c54001803d0076328464a8e8f039e1d8416a82ef0ddd04be0b48bcb006e41a41058dbd193d04661bd8383194232941e78160822f10e41e18f70820b326c3e08213039e075c64a8c9904521b0a07ccb1509364b6464e40b9806e0d2a05bc15d028a12742549260816b324c09a8ca7006e055a059c105191e01fc3e08c9b026a329c01b806b00da1f8465183cd017202d405b80b319523d442278067192e03e42bf812f11be0ec2059c105191e01fc3e08c9b026a329c01b806b00da1f8465183cd017202d408b80b3076a019c2bf8c96822f0f343b287691c761afc0988beb05aa000c38c4105992604d46538037022d01b65e587c119360a6414a8293195a325c64c857d044a3ae4385876900da328c1e6906a80db2f2c3e08c9b052a325c1128299195a15f41498c991d721c1c3cd8749052e327c64981050f7e003401b8145095a0b54654867d1e261fb4382830f099601b2082cc93026a329c01b8c8f020a045e0a38eca820b1f0464d8295192e0a5c64f8225053232b42be80b5032502ce01b80e1026a329c03f87c119360abc65687e101be328c225805d06ee329203ec75f256501b60c48c9080bb0f3481f4049806e019c95a8c990d7a1c9c35a876b00b601fc06f8f3305460a8464d8cad193e1f0411684431fb209441a2852c80830404157400d962a08dc651807d1922045c08c800d088e111421f8439195a32a46528ca70b7218ac34385331e0d00360118029006e0034654804900da32b422e80df0522324c11b8ca300ba325c4478029004601b4656800d195249fc64d80b300822f2c2d990fe816701b4656805d192e003465480230052324c020927f1796088464d406d9926) (q (ReplayFast.packedGroup 6 0xec004801101c201dc64980f720a900160048011018a05a45e5800d1926415403d86b5016a3284002870b1d321da4009808d011e32647d88ca4802705a45e58011000e323c649905501c2430c654849f19460f2c7c48040800b002400881691796004c649905500f61ad405a8ca100aa00143bd80fd1936038410482070af201b402e8cab19461c5408c83d9219e32b2002c169179602d46508011018a030c00681c5000a00d4020837b194501ee00081691796001c647801300120044070805b001a3ac400587a900da06547a08079992201d68338c9880170234045800b1932324463f82068027012464d80090002001c6478011019205a45e58037001e004c0ca819d192232a46499055007e1ad475880731946211465690bd0d160b541b18f4105f901ce00384af191d00fe0088007191e324c82a819d195203840b48bcb00f6223c03940138092326c0038c8f02d2436c5e5400f800e323c00880e102d22f2c046808b017632646488c7f1d3d002600880cb0192030c1f74001802200fc000816917960024113822100ea32540e78c968013004407081691796016c0038c8f193e066c00487631daa1b5c0098c9705ae01e40078fc4802700040b48bcb002600ec64a807d839e00440648210802700040038c8f193e066c0b48bcb00b6004407080090f521ad40648c9320aa443c03e8c948013000464f8007191e004406480c5001a0234047800b193232940048c9503a24aec650807500261ad47588079221e325a03cc2d7040d01d600880c902d22f2c1108211192d004e0088169179602d414840098002001c6478c9f02d22f2c1138009192e0b5c410400988ce000664f80110026325c03a807919420a44006808d1932075c0478ca50022031495d8c950012000416a8007191e012464d807d0d6a1b4c7e2407d82d22f2c113801101c203dc03b4079802200fc03a8009000e323c0cd801105220a9c16a8007191e00440b48bcb08c20f4408180790da604b40a3807d0d7e1dfc4488525037901f60b4813680f305a45e586b5022101d60038c8f0336004407081691796016c3d486b500f2012403a86a7193501e6148801080eb001c647819b02d22f2c00880e1018a030c0068b150092326c64e82e105d6018464a803b044e03dc3654061839e1d82024ca0b0021004e0088007191e080464f80e1001a00dc32887eb05fe32441618182800f004450585d7000e1ad40248c970b66128c0098ca8800f003401b800708ca0512003cc9b0092325c16a8587050205a45e58221002211146499055111e010429880071f7e1c2a02ec01101c2046a024c00d0275004e222875f002205a45e583b507960a42008c04919460044009845900ba32a2009c013193e00440248ca300d200dc0308c8f032a06746488ca9012638b403c8cac8027004402480b31945004603e8ca700ea012465180690022004c64b828102d22f2c11087c1001a00dc05e8c990172328401e83d1016a1b2c35986b5011e002c2bc8eb1194a40c4103845305aa412c64f82d7191e12f40a240b9817a326404a807d194e01d40248ca300d200440098c97050205a45e587c100b600dc1bd80b90ec6023c65284532096037c64f829f195a2afc0098c9711f6205205cc0bd1932025403e8ca70092328c0348011006e02e406083bf2096037c64f829f157d030676a81691796016c00887c100ea004c64b82810092328c2298ca5011e1b24373822101ba02f464c80370182327c067867b06ca3ad416a830f064e081c648800f02b205ea067c0110026325c14087c102d22f2c02d80750092328c2298ca5011e1b443a6845b0baa32b2060c0110026325c14087c102d22f2c02d80750092328c2298ca5011e1b443cf84591952116c656867d0a0e3274649852502da390205ec07d194e01d40248ca30022004c64b828102d22f2c11087c100b600dc04681cb10a641cc3b185790e2e1e7435c80b519420dec05c90cf077e32b406e8e950476175419f8f7f193d02e60b48bcb0022004c64b822100fa329c35c80b5194201241ec8ca2816b00f41e888b280fb01d40248ca300d200440098c97050205a45e582210f82016c01b844d00fa32ac03f80df053e326404680b50ec6214c35c85791f9e387c65040b580fa01246518069089a00dc655807f01be0a9405a407d995601f4652808f195a0124651844d00ea00440098c97050205a45e582210f82016c01b857d02ea327c05a86cf1fb239d41a0872104a102d664f80b38336067c362407d8092328c3f38579002601246518011195a01f464f8075192e0a043e0820f112901f60248ca3089a00dc03cc175195501d60248ca300d200dc3ec8cad00ea32a421d8441194e32941ed8ec50bc640c203ac04900e501862eb804980c202f4024406d85aa003401b814702562792030c169179600443e08013192e0a0411085b3016a32aa024c06100ca01b421f8445194a0124654406d8022004c64b828102d22f2c11087c1023501260248ca7089e05a45e580371d8a01b41e083c7116e204423f406d8022004c64b828102d22f2c11087c1222e32b4655829f0afe326475c870b1d621da435a83b3000e1b1a030c049194e00440098c97050205a45e582210f82323c64e80610af201b46568cab00fe0f3405a84451952324c29c8075193e43ec71640758442) (ReplayFast.packedGroup 6 0x14a20afc677066a085495083fb01ee008c00d83a7215a09c413740bd9e6e17ea03cc677066a02f411280cf0cea01e4092848507f6153c80e80f6824b457c13040798cee0cd424281250062154410a807901ed049606c850b09f20dbc33b80bd090a4a8433a81250a9e49ea092c1f32209036611b84850cee139c05e83351ff606a480d838300d21944950815f024a0be417a801d105a036411183bb0425088e0af80bd0ca2121419a86771ff606a480d823705ea42c42c8867104464bd20afc237017a121419a86771ff606a480d865102be12ec858848705c20a1a0afc15f090a19dc27383fb066a3fec0d4901b0ca219c485885d925060a1c132882d0bfe0c3425c9216850f19d42c982fe846f0cd433b8ffb044a19c477b9171054a17ea112c4850cee19d4338851b261608dc2dc84e6817b0cd433b8671044a146c05e90d2844b0cd41248225050e0a3419d915f015e0a4e25f84b70513048414442918606338a146c249066a089415d8287244e0daa143c677050e3fec0b98249066a0894728818a850f0a1c090850b05130c0c147428784920cd411282bb097e457c5528a1d21c60a2427c82868513287415d86771ff605cc89892d0844b19dc11286710512293c504863b051a12fc8af8e20851b0ae4090893b212242247108731097612dc5238a4b037a0a44678428985120a4c25f915f14f64554146429ba2be29ea149c35f024206f4147830709760a4c50a8a7314ba252c8448cf105221cc2149c29322aa24ca149cce519e21fe416282910e620b3c30991a109210a4635887a702960f54297428f837a338a144c35f096e12e41838289051b457c509428982420ae46698d0105b20d048488a7a850f47e43e4427fa2561bd213ec59305f509be33886010bf611dc02440bd8c921a440d580bc84c32984547808715b5094620981908477078489440ef85ba0b42067c335019e100c077854f0ce215cc2b8826d1db508de242851b21a619243489177035620b2115c225216103be2a78573083240ca067c5cb019e12dc25a833522be29d41158ac6819f0cd433880cf01dd086e736849681df172c10c821f056a241c10d40cf890a12fc0de8121080612ec1d086430ce219840888ce70ce2198420186750826033c00080ef04e20f9c2fd82a310820b842c4422b871a004a112c4a303523fea111c2650bf5087e2ed930a843729d454f826f0ffd08668af8a7481ef03dc276421587ee4c5a108c33519fd083e113821a83fb07f4743415587b60552106c6991fc9055e0d181568417192428f420988aa4a02103c45d1d5508162e5841683ff173438d41fd904a48da0edc6992419076634e91b083af16ac4e74155889a05520e5d0310936164c922405180a239e20e4c04f06fa108c1d241c787b614fc9438f8e838b188487b41c18e720b6a0d3c32922f647ea0cec21320ee4a2a0ccd10d23a23bca0cbc54b2441064e2d0854b0b9638e42b241898d4213d48d94187827a380c195417b80aa101a0bac09d1c2609820b4c5e91f9905861cd857082b34bdc30041558a863c32029c053074d05163a88ef0828310f489e413d8542086209dce7105b504de0f4812e80830ce402041358a3604ce242900a82631eec910412f8eb619ac3d887332602159a096c4bf097624f2095c00d0c4a4b2208dc75724d504663fd8e6a822f1c742e34111903e0c12085d00f11c5041601391730f962352081c5f30cf103e62cf86350e4503de0c18187035a139a067cfc9019e26ea070c0c91f85033e7e4838d13650316207840d1bd503060278f9c817f181432c40bd9eea1a4205dc33504824c448c140b9a4463b7a05ac5db0167192491a40afa1c62912041c4fd0b3501f62e3827908ae432a01fc1e9007e0b4a03dc3fb1f5901e625d841880ef15640064047808e020a03ac797250501ce120833504f101b63508e1080c3441402a8fae80bb176466840498bbe3d7a020c235062500fe8458568800b00146628cbf0496330a01bd2590b85004e8728496802309141cb8fae801f09042e3400d87f6171a005c66f08563aec21840098242338a003c10b030900160028dc3049e3662002c253049a363a001c41f015d00066498001002203f464d8283193e09fc64c8285195a0a0464b80bf02d22f2c00189a30d69000e00880fd1936000c65180010506327c1408c970ac223fa001c0010506327c13f8c99050a32b41408c9710ee383a000c0110002000c6518c9320aa10ec3cc4003802210e414840018002001464b800310ee05a45e58e910b69000e0028c970002000c0a38c9d05ca0c0a001cc93000600fc35e87270d6a1d7c0038c8f032a32440008005192e012464d800d00120bb417980731946002c64a807500220384156400b8022415406480c50186003458a81cf00c232840fe811680130044001803f0d6a1c440038c8f032a32440008005192e012464d80c9001a00dc8338c9911fe07244f040038002001464b8009000e323c00880e102d22f2c02d8e93000600ec75f8c9505aa01f2004c00d011a022c03c400582d22f2c01b8005192a071c00880e10192000400480130d6a3ac410382d500161c440248c9b13c232641048007191e003c81e8205032a3242005c005192a071c00480130d6a3ac41038001002203840b48bcb00b601b400587a88027001464a81691796))) (q (q (ReplayFast.packedGroup 6 0x7840f4865104320c4c3c587830eae1e8c1b58339013d0c4e241828d892a0e2c2bb4237a2be01d4020833503161bd4727878510e2084e76f8a6a82bf18e427e8e6a813f14a481384f90d2229ea020c04100de0cd4124815f013e084a09dc13b06d5027e72f809f097e06f4090891b128e12ec8dd893c813f19940a381bd0242338c18182d5224621c43c587830dca1bec39987a3013e0b4a109c15f017a01d40378335008212fc3388643037a048425d821319e208dc1a1828d237629a211bc9690b522482109ca531dbe021c39582ed1575057e03a806f0ce20cd402080bd02be2b7453289bf1dbe1ca439a888b1462026c0de8121237612ec559415f9cbe29bc25f81bd0242265c25d91bb14a902f68af806f00ea0cd433b80bd14962a4454c817909763b7c24187290e62395c37c87891fba063c24a83e901320e2c218815e817b02f403a833522be0c4c54b40bd84920cd403a915f0ce208dc36f87a304260b541b3809b01790d9e33288710f161e2437d87330fca3b7c169809f1275084e72f821305bb0b74438434982f20d221b1c5db0ef10d3639f878510e108a62418667200501068af8041049208a47108075152e05e40378a99069a2a942ec92f51f9a08d41f48fe31cb6401a1a6d15f008209241148e2100ea2a5c0bc864d0ce23a1c19c88e30e8217a43468fcd09f20fa43c9422980de457c03a8041066a0d345388a6b06c61d443d1837104520a9c535867105363cc471443638906199439587830f860b4c24a838b0ac640ac53a434d9dbe1cc439586f90ea2062c0bc926b15ca3b7c3958751045342841b540418082397c020806f066a19c41a68361097e04840de88710f1633c43ab8733132e0dc411482d286c34684438434d949621ec43f92ab149e0d2e4388e6d204d0d2619d873b11ed010603a833500820c4e52480b9934212ec53f84bf051a253a020c4bb00de01d419a84bf037a010405c8a65156626fc146cedf00e21b8c39840b98ce212ec32680b9068607a416987310d62479c52988bf1182021c955828c81731934338831301720d0e4ca8edf010e1cac17689c6862712ec55a8311a20240ac183c1e10d5502e60388307029602e4533404180de01d425f81bd097624840208967220209b409080470249010619a8941057607a476e872d0e520cec19f8ed1126e01044b64307828e12ec8808121008e2f72075c39b1f5d027e0a581490316064429780eb00763a2c208809e85fb0ce4324869105f713e429442f9a40a44ec29442f3846a3e62177c6350b4e1952176c7a30ea20bb41b540418ce217a4863804125e90bb6771852885d708d41f48f9885b323c41b542b5867202d2157c5db09f23dba156c45708010a3672f8aba850f0d8c14b917c84df09bc2b8427d8b9604da13ac23d0b8909be7ff81f30aed09968ee9210844705e42688ede84274224504414f8ca60c12037c4b900dd042e071814e819f062c37a86f11c9e395c683406f8216033c25b84b500ea0cd4111808704260d141a19155010e457c859889314b629ac43887810f16382c372873302960524983806f0a0a3af433f84430f41084e109836b14d609863a882378f0621c2111d15f12d6252410dc871057605e43c08ed124f9042e06784b5096e01d419a867122be086c32485110d220ce4111896b129221c40bc810a8447457c03a833504462ae45358edf0e621ac4112c14b00e22712111cf2310e1086e53d8e5f15c9084e1b587510ea61cac3eb8ffc819f12dc03a824922be02f654b8e5f1c4101e68f6818a80eb01d403c860280eb033c33b833500ea12e425a92870352142c1128079090a086c05e8651203642c418681210352084c41681ab05ea164468240bd82420d7c18390e31a0102be3318f2680eb01d4328864d0c62033c19a80790492089405e8663044a19dc3e183610ea23b44111868309f23fec0b98637015d088e331863721c502f610d86370cce0a6a03ac0cf066a01e4242867700ea13a427c80bd044a088c8b18a728447098414d40bd80ea02f433b848509d20cd403c80cf09f2198c11b8663210502f631980790cc63ba203ac33500f2121433b92a100ea13e428c851d0306008c11182650cc61f0c3fa90eb0ba202f2132c335019e089414d833500ea13e411280790cce099484d8a9a84cb05cc03c86671aea07847f582350fca1be40c691f101320a9c13a4223866a01d427c80cf044a01e41118aeb14f60986333909a844705cc03c8222846f426c53842238cc61f9437c818a8437458c53d407580ea12f40de80cf061a002203ac3350cea12140d484b30cee42c42aa8171105a402c90b84e700ea1644804409f8d82027a109c67504f902be1098a13015e238a109c2130f9a23dc552421394f642ac71040bd8ce202f2067c335096e089419a8079019e19dc8b18485224647b4331860d14c629cc167818b0e6246340c881730f4e103c85284e882bf2a341c68a80819f12ec067412599e22f741168ce081b312fc92040cf896e190c242867725420cd433a900b25920fec27c851d105a060c1b7862b0036153c7ce90ad04d6029402485c480f301e425d80d9066a0894067812481b301e423886710c0209c41fd854080f3084c03c80d90a3a12140af4215a1a24a946f984328427457c03c80d90a1613e4067802115ae2b4c55783910436) (ReplayFast.packedGroup 6 0x16652b8a530726172c8e540258bc214fc0b4401d8c2a1f4c8ce40018cc61994012805911b22aec00e8001013b005c2a783fb0b8e091404e83b9073e3eba04ec01707f6153c2e38245259201a40588323073e0e64989400180b2198c3328abb090a01643318665157603f4558801d0a9e18bc012800109ba13847cc9257001e09141218329064e27dc0a78247013a2cb432186630cca016455d84f10cee00742a7862f004a05c46d784a91456061c58d82d71645000600e854f083201643318665157603f433b8ab1003a153c3178025001e13bc4fb809d029e054419682cb076e00020a8c4a10f4903f602c86630cca2aec242866300b20074558854f01fa106402c8663004a199455d8173003a18bc2a78f9909ce003c19184f913ee404c56191df206e14a207ec66300b200742a7866515761064276401d80b2198c3328abb090a198c02c86651576007456488d9004a402c964818100d2084405889b903ee07bc0f48b448163005c964817f20160fec2798fbd1c9a11dc1fb804904861712034c0172592060480583fb064e045c2e28e2d08ee028c2a0401d80b2198c564866515760e8400e80b1090a01a2058c0590cc62ac41c986651576009433b80fd09c202c409ec24123c2003a07ec0590cc619dc012860d0cd20cbc12089f7231a4262034c0590cc62ac41c9802500d20844058c9f7013a2cc4058804b169d01a63318059004a2bd43328abb09ce13a41f4817f00d22dcc0df80f101fa2cc41cd809d13ed01a63318059004a18243508ff713ee02740f58204803b016433186651576121400e802100d100761d080590cc62b2455883930cca2aec01281510cee058c1ff84e100d2071400e813d0c4e16fc198413d95ea00948ec813d250619048c3413d8cc601645158acd027a49bc5c841c5802e01643318ab111b200948fd901113ee02c404e8b3080d30e8402c866315922ac41c98af5004a2b3c0348acd0aaa4a0c326918682c7005c5dd866300b2199455d88d9004a4b9c2778bb503020c9c22081170b8a007c8678bb306ee0d0c1f841518cc601643328abb004a13a418e8327205a4a0c56780691599053e05890a9009a15da02cc05902471a6410f4105a4762b1a069c4f10a1e189430f84e70b720192034c6690c1246742cf90b880cf005c38e40658a1e4102031c4f307f6171418d867880b3005c33285db11820f84012403d8aae4afa013c51b224900963338a470c1a306c333802514aa05448af8a5b0d2e1d443d1802709f2149c23085db1cba0ce48eb8368804f199c0a8915f06c6296a012c66722be12dc52d402389e2404a00bc023002e034c0128f3b1b750096011806700c6047c00b83ec8047009c41780230976210a011c0230ca60c3400bc4bd0046048c180802722e620bc00b802703d223140f0816300ce0194031820f0ae64404313861f11920bfc2d386350d5d005e0118123060245cc013882f05aa005c012814f1192169c17786350faa1f6c3d6872b0f7a0b3476e8611056e0af415f88811a1e235401e910503ea01a42c180590b0901a62e882fc80b3009c68788c900ce16040828339240500f6013882f0b4e1ff4034806700ca018c02c8017004a23140fd809f1b5630fc6c58d2d007a0dcc10e86a50daa492a0a7c06900ce15549464123804e053c09184bf119d053e01184c70609048e0a7802281ab172c2a588c2804703540e28023024508762c0857f1c19048e25e915f102d008e0a381c50046005c09184b51839071606a917302c6009c10e81c510c10876033806505ea229c19c802700d2019c1b587530fae4a3432c86351191071670387dd0eae3cac1b881e1054e071206ac80701a90716033806318c1035625d80d501a6392c1b281631c9601a4033802710c223541a0869d081e198432092e51191058e0e288af02c6005c01290ed03f5058e0b1806700c6087441441c58af21034329924d02c60714034806706dd0716032816300ce071419c82f510b2104420641c58ba2058c034806700ca104c42c82f5038a105c211868b2035108e20687cb1171105e2bc88a50819104e206816300ce10468538828881f019c032870e881b22d434e816311fa1982204d0e70c4a402a0b1c1631135101e1228330848f18ac1948246880b10142038aed0b5e2b2a203c5a90b462b1a202c9b713a216844ea43f788d611dc42342cfa31a0b3c306861320f50fbe2e88e6887d7154c0e7857287cf0d6c04043e18c920d5434c80b30bf217ec34683571ea103be077849687bb0cd419543d9a42a4a7a1dec3bd1a9211046a643bd888a10fc6a943b9891a122c01a43b7a09a07bc2ba43b5801e115c7f643b3809a07ea1d8c6630cce29ea1d7c3d920610e962ac823f0b850e6e19a824104ed0e5e04a911287032ab41c88ad486eb03a411687251f9d027e2a581e9013d0dbe6f392b91b690d9e8c682ce86873cfc95943138d3247da137c26f23ba0e5a17ec241240d0b7631186270b2d08de2178d1b0855086610c8ad70b9e280210cc5cd0b9627e2109c1e91bfa168c8f540bd8b42152c2b2409f8b4615a203ac1e10e5901be27e8e6e808301bc8af807500820cd404f8a711cbe2b7a04fd15f00ea010405e83350ce2027c53582130e621cac3d38751010e0dac17e8ae4813f0b7405e8335046e05e48af8041133619c484482d31426)) (q (ReplayFast.packedGroup 6 0xe4c06a42d785ae38aa003c241000d133624291768017002c95184cc8a3b0a9c8c745078d32176c283820c8a33143c4a945118b8617142ab84008a1f252419d89388a134c3402580728a0f3e9c34642f988460be2282d171252613a2281c03507fe045a277c54b0b0912b625684aa895f3c2c34942c58b9619aa0dbc4af058a06da268c23502e604aa1b2c6630cca2b92003c331099e001a195c32b06ca133e19581ab066112b601780f6838b07144ad4381895a16941c044cda18200d2258c57d0af636da257ca7315360cec51c41c18c761a040e087f6895b0e341c88ad68957499c2e0448d8cca199c53540e581ca0f621fcc3f90b8d115622a85c489170f1c6d4440b894218aa1e1cdc11b050d5681890cf201908762ec821d25050a162fc82850b81019e2e185c5012e019a142c41d251d03ee61b8c3b078630d2042c0fb010909e61138284810301040408095012209e2040c0410c92082c040835504564bf406f42a183d246aa10bc2d3044e052a059c217258a0a8405942298d323fda070c0e10451101630f840a817f02fc20241c388e6070a09ec3350279034606580d08867007456444238d36108a190c551086501f603e85c2850b016c749405f80be1c220d3c321034d05061428140876f02441db4489879a4b520cec2950339004604a801086c7199c6ba425d8b9a0972068c0d106c50c768fe831c88eb1a847fb446f85724702236c5211edd11a625e81bc88cf05fc23284eb0c52314a232c17f09d90d5e34c8db105f202ca040c35701010d9e15c839306cd0e061c6838088bb0cd421ec43d04e5116e3508f2e88b30294217431b8ade0c6a1acc3590bce48ca229c3b909cd11462b783d888971a843178f2f09ea44141369012888f18bc2a7901c806f41e401b44438bba432221ed19f04ed074e31381d286ef01fc1bb4437808e4a942bb4377806a0ddc219c3990ae1074e0e9857288630a5496c442d88ee11ac06f44238c960d6c28b869081fb1a6403f80fc83af13c433c41b98c96083205fc1d7017e075c0dc89b2882f189427341a983524c6a209c0c70196148a208c35b06b211b423d80de869f0d3c1a880de881b19b430043bb8bb20eec2064205840a17e2207c4f30a82139c05183b8876709cc1d98276818310ac060842e881b15546f7440b8c4a162c25943f78d4246ba0bac5cf02e90b1e163929c87e33b7481c8ef0872f198c3f1431b859a0f6217dc335255d041652d80131cbe0e2c0828ab907f63ef210ed2cf2489056610e8158841f192c1a9820c82c719240b141b98b4e2b120b1c699041d034e3c684d480c7146c06940598196036c0dc4025a116027a00ec0590c7e18b4012889f15061a6400e800105f629f40fe8a85133e176c106806306a629fc50b848302c50bee000821f8b960e4c8144025804a01640b48699043e082c00e86990c7e0e5c17d85cd06aa1a642ed884b041a0d4c1ab80df08ee17fc15382b3227e276217dc0010d521f0c3c287a30636176c17d8778872f18fc55e8ab510e21e0c176431b90e22aca012c16900b2007431f862d0d32176c10f820d072e1de418d8024872f1a6410f84f70cf1005e00b83968773005c1dc43d9802e0f62028c01700a109be00b826e84cb005c1324159802e05620d3c017034d045e00b81168023005c0084049802e01221f6c0171d890f8600b92ba876f005c98a4377802e3ffa1b9c017108d0dbe00b914886c7005c97d4343802e34fa193c0171fe90c7600b8a4285f3005c2f242f5802e49c2177c01724f50b5e00b8468859b005c92f42c1802e47ea15ac01723fd0abe00b8f3c848f005c825422b802e3cda114c0171acd087600b8f4e8423005c7164205802e3e8a06fc01701bd00d600b803480b305a434c801d22be2b1c5608211040a17344fa833500b1081600086a91a06393c2309089040908465638001155e04142e59028841f176c12080250d19061e2e68186840b00043f286f9032202643c4909b205221c427c838b231610b41fd8a20838b0e4c4aa418783d646a2069c64904550076091801c80cb176c287806501a61f44310864b232e40f4963416383d2152c15c91bf2295007600e81631cbe2ad453f89af057607a415a872c82c718fc52b8a47132607a4169872b0ea20dac19c820c80b308140c38678803b01640b1801d0002083c55a8ab913da2acc2e687c30faa071484d420f84221a6411485cd041e27ba108c699157a083e0bc82af05f1007600e8699040a061c0208678840b005c42585db0d32185c30c8039041a1a348cb91950bfe06cc14e8f16838b13e48ce90b7156d061e2ed8699238e053a0b4c5db1e3d058e00e847302a31a647f34059a2be296a01ec0170d323a0c7ef9164803b047400e40259f5a00f48cb401d80b22a9c528802500022abc5558483155a007450f88bd0d3203f62ed831301fa17e200ec6350a960b0400e40bf8b5a167c4da40598002016455a8ab908ea172c35487d70f0a02fa02cc0590726176c2e58699000217e4230814f07d23b220a7c0170bb61a642fc831310961f7c2e08fa30c3e083202cc05915062b1c0a780251589053e0a781510b4e26ca0a8c5db09061a6485a87d50e7a1e0c3c78d170816133c27c868d0c3e192c8cb8dbf1449053e2ed88c70d320c4c2fc82a701fa4bcc51240fd802e192c8638fa30d19) (ReplayFast.packedGroup 6 0x54c3d88a050b9a0c3c551825d046a176c8cb85490c3e159c106868d01fa06cc827831281b728140628af305762a8c4ea914d0e52176c2918ed1046a3e5c702833924662902062c087154502ae55180ab067203140d58af30682036a0d5d093015503160558339154629dc19f8fb315e502ae055839d018902ae2ed8af3018a0cd405582a50d422a8c0d58aed0c5e38440eb8ae3039a0a9c1308368839b1a8419a862f03ae4c44120840f019506ae2e886632166060c91e40c5818a29da055c0ab1596031453b81ab173e1dbc5a541ab866a1a840eb806d15c62b64241838d0a4a036e2b78a40818b3b7c3948ed111c605cc0bc928715c502ae0558aed15461a847b582a7007201040eb8ae30cca38642e58e1115b102ae020890b04de006c7b582b3054e18bc23c80db0ba21a840eb8ae3090606ac27a8ad900ae02ac06281cd05f2149452041cd95462bcc6b6863b088e29020d5c6a10c5e075c5718249154631ac7fb8af3035629da06dc6a10bf60e7453b803901b62a8c57982a71de21d440e68ae30e7a05e494241cd8d4201040eb41ab9de21d3c70587510f1e1cf419f8179062e49f43098607039a35b426b828a81b70ac41ce8a770d422a8c48580db0456108c28b8a410d261a340d5862105e20d2457140db8d42036c28a84ae873b0cd43508aa3073a0a9c01c806d03ae2b6457183a30cca44bc17d439d8d4217fc230847908e62b641d1839d1e3e2bca1cec66315962b641c6839d01320e6a1d1c5cb05fa2bb21c3c1810a0502762a784f307f6121404e84ac86ff0b448cd87310ad60cce3c49022863b173c35442ef82e64202148c29105de0f341e48c2485df35f41ea8c2285db0dec7d741f99f5e07e2005c03506fe002a16bd1e913a2078c50042b58a820b5c20942999fe2063a140c183208d01f62a782410aee01f40068520845f080c8f982ab045d09b68ad82ec83071e0c39585570f85040e101822f23e503b619c856e81bb2b3c543833f14b5032e19a82411f49015e2c7838700ae10047d7910501ba032c22b844321d217f202bc58f020617f42dc85730bb215ec05a858f020617f41c385bd0c021a742dc85710bb215cc7c38055063a060c1d1830501da0f8c02b858681db37246d98dd31baa0ebc1f1828101da374463384390911060e04b858f020617f42dc85730ae201541c38530827f07cc0f880348207441409f84e10c5e060c13682630205060e882813f05323c446a181828533441409f84e109ca164405a8f070c5e464c82684d90a9e49dc31584191caa338c25e83030c8a0c32148c3c31851040e081920683df187c3138431252d04fe2a785730a9e04fc338867706663fea09fc2b50be6115c20c85910666025c0f78265045604fc23481b483df0ad41c38419053215c472a8d4300aa18bc0f78097097a0bbc14842b5870e153c7d785c300aa0ad482f433389c6136c882858f0bf243c42de826d066516462c786a10bf216e425a841886670cdc26c83328b1f3ebc1ef85888b03417c2fd434d92f61fc40f189e8818b03146658ccc8633433c7db85f885e716041e283d3184505f615d817902fa0d341f482f3063105f60bc8edd0f223f72012c0251bf9056e19a862f00d2153c17e82411a120fe418e82c1054a40440ad817d1c12491a1aec0410bee09ea064c0c9018e0d72004c0090b17457c4db4009897e00222c4c54f0831161e4c389888b0335dc1e68c2089d713ac6cd4175855605d207bc4f307f603da13ac2751cb221c22bfd01f2019124e31783b106ca0b0c2a784928af7073c01b43d98ae215cc02a83d8859b0e641cf82cc88b3275c2d18af2814b010405284588adf0b0c7f4453f87262b6a1d3cda31b4a0f2c07d4007866a001a1adc2c306a63fa2016c35b0859006600c802d074e4a8a1f9c6990bb6215c106868d036610b21dbce3500690cae019913883cb17340f2427582f24202135cde90b0236e209dc2b9068204ea0d6c2a708b5029e1fa85c480e70cd41208ded00e60fe404880a705820c748bc83b6834f069c19740a587f613cc093848507e63a5c80581ad04d610bc0528373009209d2135c5f104ea10b20bec2410655045e45d84730d4213d41fd84591c9a10bc02780a504e209ac2ff812b022e05f4024450d89e6049c034445989e60fec731861b0c32139c69090e7035a177c024842d08b101a61fd800f027a189403444958d32215a1dacded076a00e401143b5876a4c34313801f0a7d105e020833687fb0e4c24a43b580e64c348088fe91bda0edc00d81ab030a4bb41da850d07fa105a01ec6a10c96108c2ed884b0079159600e8ab08ac33fa48de8dec8aaf0b4c2b19188807b0d6401e868c8aa71cac150454786720bea1b3c5cb06cd11764b1838d12b507161c881c4813b4c3c04e41978b46065a1fcc55707f1103e063845c8187030c20741a78126069a1dbc0f3076d10c621882fe8a7f003c1da8400843b155410e44eb98620f1c6ce44538126025c27542f585ea114a221c54f0b8e110c90345398932151a298c62f05dd14b6859915d0ca9149691890888a47176c903407d866a090403e410b9df6042a290d30d009e01ca28fc1ad01bd13a683c920e85e313c42744005812a01fc048800505e24ada21ec15d096510a681890cf0b8909de06482b1053a10f413b84290bfd07960f2917e81ab)))) (q (q (ReplayFast.packedGroup 6 0xbce2ad801d12c218cc70a865722ae24ac49e89350ade0ce477642db83d208ee16d811d0476248c493866305e6061c48b42f3924e198c48e823b1246060c8aa80870ea2246448d82b581da0daa11dc0a905b61a7425d8437001208ec81585710aa20c6415a423b8716153c11d857285b7457c49242b5837a049e179812682ff4c3c0bf40e18342038207ac5cf234d000e07a8002821b043482642af887a1322142c66f050909e601d827884ef0f041c0426988a60bd2130c2e109d1088e241817904463b8c1eb409d85161e2a004c00904ee26c4294915b0f450026157898b133e09dc4d882691372162c3168831000213f44d784bf037a002432f8121010e448c1308cf1132602742af8ff702be13cc0bf42af933e09a48aa89b884ef12dc2c5409d84d225f42e785cd135a02740af42698b1620c42ed834284c30b4c39587510e621be4000899f031606441b5926b235205cc0ef8339132643644be423785860c3c05d423392562534130891e83af0784145415f9506057c4f889b305560dc43a8872b02be27c490f82d282bf2a0c11b8a5702be28944d9843306820ae402e8ac51c921ce40eb87531cf9075e12083351bda0ecc0f083ef0749057e541823304d22b1411b8a5705860cd4316869d02be2af417781d7076a0904808918504e3442c0c2415f846e295c19a902d058609047f490110672057c1b687fa82bf10cc832815f0ba22ad427085c484d308dc02e8a56846f10cc0438a828467457c563407780ee4412118c54f261e003c1f0815b2621070e1a7856e836f193c97385d90aaa18b4243869d229e076433082e10395062610580410d32176c106846d04ee08ac1f9411f8bb2155434e80e7023e17ea0bfc30f00f9047e93b91a281f303e48af84bb14e103e60bf8a7114aa03e453785a50a5903e608f877301f105fe07c818914de05fc880418994aa062425f811f132e250c07c8a5500e210dc0bf8c3e831316a44cb411f83c2441407cca6d01f229c452a85ab0cb6070c3ea40f9831229b452a80f90c8a06dc4a189970b5e07a4038869d0cc2070c386823304620a9c1008601106a06f408f41c394da265c0f490fc836f29b40c480f9245e2954536899714de16842a58391007d062652a8a6d14be0e3c2e589970b5e07a42b68c6f0f6903e64cb8a0f03d2457c538821d14de03e47b3811d054e29cc4848a4a82ff078425d84bf14aa011c894838b2056265c4a1807114de16a40908bee81f329542d48a0f0c7a080c92881e901f229c42a987370f720b6c2778339245206da095cbc5078e2ef2093cd7f1af20f1c61440fd95c207a44e240f383d2249206fc4f51fed030e08d866a816348642b940a98162116c09580a90162153c350847325123952054c1270a9e1a84058862f09ea19e406182711d4203cc2ba839f0151030e058818908e61a842a7928909ea4c3c07e80c30a26037a095c44b0161030e05881c3024e0acc0588399073e153c31784f50d4219e4239930f01860b0419b412788b602c2062c179018902c62a780b10b22003c93140c38d4244dc29c840a8163153c2b8854f0ae612d42a780b10a16121419e40b18d42153c323862f0886417c134882280ef16049034069a4ea425200bc65105ed002e00580170d4213cc34c8127090a02c2005c00b009e13cc00b86a10d32049c33883fb00ee119c21782430859002e03480170d4213cc34c81270cda01dc061824507724b240c083290942002a061c4f3002e1a8434c81270ce20fec03b840908ce09142f880c30091005e00b807681474b7c4bb81eb131901ee4c289d303c6280a03bc4f307f641fc095807700f6171c2e2838702fe18942ef8049085a139c05182b4802f0fec27980170cf20c8c74b401789e6186c23284e7046e005c2a042378c3613cc2738465046e005e2358477055e005c2fd423780d213cc78d823680d313cc19a834921e2423c03443498d421a64286433d89e2139c8058418862723cc297425782f214a40c68fdd09f613fc1b58371067a095c7e5430f8a9e003c0f881f326220ffc01a42f987163eba025c04b22e900b61ac86990bfe00b486342f184060ac2177c4f522d9036634e864101b10bae9728dd4856333e415884b902410ac615884bd02410ac68a98e231ad5091e36f814a81930324123426183c6213a12ec35901bd09560f0910481fb0fd4775900c818b3b7c3948e571da23f741758fe28157120c7bd40999546031453b80fd015647b403c819102e6026412a8a41227e0a9c1cd425585864042055c25515d202ac07e80c514ee090403e852303c207c40f98af304c20972145c7570df60dc428e8190815703f40558aed15d20a2c57982b104c22b62158c28b15e6198c10f428b81fa2a8c0628a7706b62904844913f0e620a9c37c91b5073509be0b990d884c303f40628a771546242c120806915c613f40158a4105860db4808879505dd097656c80fd018a29dc551890b0746174412093111cd2140c52082c30175095605580fc841305b40de40fd940a2a8c07e81cd9e1206e60c886f50df247b40d5ce4f0eaa0b4c12a837081fb182c306874281b743d410485c4818b2a8c0628a4106761ffa062c0fd06720314579864b01b62a8c05586990bb62ba434684f906d63f543aa40fd818a06e457940db93aa0314579869901b62bb423e8edd0e5e) (q (ReplayFast.packedGroup 6 0x198c10f89708113249419f82bb068e24c40448965061a045c0454089861a02242e589710152022e090828e8113198c06140599fd2090419c836d0231012e3318174804f0204039400f82fe02ea001d15f000603d400784bb1139003e001808b0112003c406818f0dea1b848f3882a801f3f84001802710b6003c42681fb0de9009e07a8301116203d2001c003001e3f8437a86f91c9e1b843aa802710020dc410b881c804f003c00180f50d3a009c04d88488007022c044818d0dea393c025800321122082025c08b0112063437c87551de5000e00181e1220a000c0f581e31075000e00780f501a6047c00781f7011e02240468815000632dc65e9079196a16f4660857d197d000e00781f702a6022c04781c90006358c025805919b5000e00786ad000603ea0e4c4bb01e903ee044808d039240c407d81ff02bd054e07a800f011e0224180922f098e2dfc6cf8cbb2062072435684eb0247061c0af40d381a603d404582a705561a7405486011072118489340d381160224046825b03ca1c7a007c12301ea034c34b863f001e0874472826d1145034e007808b011e022406981f502a6003c10e88e482a702a400791110116023410e88a311ce054c19a8887062e1cfc7278dfd1065054e00780f505de054c46d41f5801e022c047808903ea034e477848301a507d6007808b011e08cc7f086f11cae401c37c875503ea455415a88668467003c045808f0112228c3c69006801f003c013c27f1fc1003e07a869d001e009c119889701ea18b47f086f51fee393c3c284f3231223841c684bb11ad009e11980f500ca08dc07c886d06a6009a11bc0f50d2e18fc119823704da21f211bc0f50d2e18b419a8ff709e608dc43291990976218a11bd1f509ba462a119cfe10de23b4488a400f801e022c0448233001e03d431680410d3a398c4508663011602240bf88ab0b9637fa007c66301ea022c0468fe10de21bec7058ed1062e08dc00782c504be0974446425f9fc21bd43c28e4f1f5e0e2c8c4425d8cc618b434e8ff700ba205431c823f0c4e0b0c7f685d10cd6459c2e5886e847f090411f400f8c5a2214120869d1fee017440a8639001e189c11fd0111fd2138419c90970b89003e7f6800f0ba2137c8b391d910c908de02080f509e640b2119c87d053244520f2c6f9031d054e2e5808f01121d6c3bb9020824712dc07ac08b011e079447c8fe10de2395c07a88eb200e134c48984f90d323fe207acfe10de23b4488a88930016048c48088dd0de23b4488a88930dee1ddc0a9808f011202340bf854f10aa173c12f915901e9048e7f086f11da24454449800b11ba1be42e587e50cc6048c48941e5843a23ac03289130cc602a4480808b011237fc0f285cd10a9087604580890f1a3fca0fdce4f23e620aa056c41f015906ce0d9837283eb022c0468ed103ea228c4778317110d07d67688e570116023c046900709aa243444b41e5811602240c78dff0de23b4488a8893001623742e5817f1201032634c85db0416048c05a846d0a22058c06441d99dbe019a015ca29150e00ac56741d59e0a09ea018c0330ab200c20dbc1fb03aa00c611f803081f70e9c07d83d1091500c62e182ad0b8d00a6018801b005200bc317831a815f26a405789d6835318bc166845082a305447d7820b0246432443541938aa20e220a8d30f06b20f9c2168150825b152c2d181e481c32d2433c40db83d2172c1c9837e817b0e44894406f85723c54844405980b20382033c1990c8608ec037894500ce08dc4a58663025a066413e893f036e0872037c1f500cf251c037893f00ce066411b894b0c72097407c8083128213cc20b902c80cf17440cc869d0bf61744037893f1bee06640ec819304663edc3d180db03522514033869d025a19840108dfb100632341e380bc84671eac3ab81990ba21a742ff82a706e224ea0c9c93f0ba2036c12e80f90a4e11840cc85d12349036e12e80f9046e252c27c84fd0812250205ec25d046e04b44048783204a345c2e68941014a24a2037c94704ba03e40cc80db0ba2064c03384630352251420a80bd07d21ecc119806e83531a7403b41938976066206dc25d01f206640c9846301b5064e12e80f9046e252c4a38639033212ec033819309f219fc46591e48327066425d80670806251c03783e9082a16244a2406f8332097407c8237129612ec033806f128212144a38663035212cc0c9894505da0d5212ec4b7033108de08e819884671e9c27c91e483eb066434e8068825b06640fa8945025a08ec2d48311128d07d611d81990b5e04b20f8c20b07ce09720ccd15f1291036e25d8066815707a4169803f06661cc2033c06722be257a033c94d0156057c08e8961220a07847d7869d0a9e18bc407806712560bd40f8893d1fee08c40078421046d019e4a6823b0156057c08e8961220a0784030854f0c5e09241558d4303ea3c0c08f84d90466242403383eb12ba24f449a85d10c7247646b6833924aa3032055c94d05e6257c055892b023e25740cc823a81570b6c179895f0d3a156c00e896100020bd449e805d12ba152c05589550b9645fc2d1823a8157258402e895d0c720cd4120800100160bbc090895712b206f405584fd126a33bc16180db0add0bd619f83f11dba399c1538729046a382c941895d1ce64192179c2f505b60bca17ac5ad0475) (ReplayFast.packedGroup 6 0x14401582c311a2003c2a7807d1a1247740d48fae811327d4543800903c63bcc87e8750805728a415c802b003a2b3c0af8a870682002403ac1e90e5900ae05a80a91582012c55c8acf09fa00aa031d1dd00fa08c47d7405194b6012c55c8051150e05e498280b5159d0146025801d159e04145608a5b04ea2ae2025c05113ea00040258a290572018c0058aaf0b9e3992031c04b145201444fa800100c62abc2e78e37057227d48a6858a80c7012c51480630e524222031ca5b009628a47688063159e4ba426887cc80c713cc46881fd00c5012e543805113ea01d40a8800903c62b3c155804b07e22abc0058a5a80eb01444fa8001024501460448a5b057603940289105150e037403a40e5811203945578a5b000200740af8acf058a046c543408981ca2abc0bf815f0b96017404c80010eb61ec4044858a81cb039407ac0b50039039646880a5a02e029206dc6490bb6212c07a40618592101a00ac6ff002900a630f86231fd21a247f6401f803e12ec010401f8a9e0184014869d0526026c32284bb086e007c80088b103a6039407f831901523c4479a862f24aa0bfc14b91a30522036c00440ff8c5e15340b8859881cb18bc174819d07d610141ec4061897600a434e86011b1219740308faf0836498a030c02903a618bc7d780611f71007e00f8e8906424a62014c54f052602a44588301037a15cc09085710162477401480e506ee33c2072c5710d3a02c48ee862f09763e34851830301ca008417190de81f7464c13440f58d3217ec34782050d1903ce987815a81cf0acc97e40db824221a2069c54f262209047cc82650831032e258826a81870c04163408d83d6023205bc55525ce4a0c2ec862d0d3a2264243914f01ce4b3c17083db039502d62ed85230a9e1a643178649016a0544346829d0a0e0c9424c9176816700043544003800609e2021c003008502b6001814080bf000c02f409780061b4204ac0030ec50056001801481230e4c0f485cb01b61844309856b22c20ff2046c5cd025d01de2d785a11385013e022915f009e007408e884b15c207f4046820f00ed023608e884b03fa02642ed8699091a082c05a846d011a12542088077816601da046c8ed045627f409689c4809f013c08e8ab8809f076c027814e80ef02644e2830505e228d2028c6990bb601da027c54f1f5e05848644045a2be2b9402284bb157501164e3804515ca16c42964045897e25b44e3915b0dbe479a019d15b1a19006e0288045009e17d42208445086a092400d84a70b7a00cc5cb8b9b011a092c0568b848067111421a84410036129c019809105c603d2048c445086a110400d84a700660574181408d96662e5c1268b9a806716f46e582491b8a1d1412580ad1b39006e6ee84a71b9e00cc00d8113022a12a45e082490c5616ec6e3824d1d76333a019c4a71b9e00cc2538dcf17821274254808d1b8e09341258ccf1b4e024402683b6811b129c0468d7a806700cc2538bc102ba092424e84a9012a371c2dd9265016e49541c480c7063e0f7c29d847f0992109432f8678812b007c5e08249049a092c6678da71ea6064c7be408d83460c9a027c449088a014402280f3094e01162228449008a353c2208d5700a20f6c24d8435070638fc0468b691a82092427c855503964a0c0ee8097018649cc70b8d3b1a5e088404a804f0011030e1218329064a0b0c18f83ed038e06d420e816d205a0c2a04bc0ff1a4501160288097049210d427c83bd088217d469c8d55045a011204bc051088a025c06985f51a6d025e02883db036101462208445087611240658d3d1aa235646a58cd502ce0e0c04b8b63094a126c2dc810f00a234ac90e8cb3049e030a065c4a7088a10ec2248ddf019637e207ac5b924a903ce0ab8d80812b11246a0816d1a4501160228cb11ea635141ed8d5507a60022022c3db16c20924129824d1a5234cc0e880950b764994022805501e501160fc85d9008903ce1bd8e3f06dd034e06985bd1a61034e124824d049632bc69380ad809a02b2065c58d1786127425485b90c5635f417181130299030e2de8d34810b113c28f404f809e35640428d47079e3572042c04f1ab20f049528c0107aa3572027c3c1010a30040618d471aba01fc24f849b1ab6013c6a0830922be00b40388d2301fe05542a181f1084a106c4e58f9309ce4922027c44d0936387c5b4837b1c7e013c69785931a820b84181404f896e2da4100859705ba153482e8f9d1a460e8402780ff084a1a742fd835d1e2206ea061c3c1010a30041e98d5c811b11042228d572062353a016c953005a02340cc40898b464642016c02d12ca02244b885cb01e60d8a044c54f011225ac0bc82550f9e44d44ba8235232d00b604680c312ea176c0658067057602244b58179005a0a9c73b831481970ce4919850e805b02244b5806702f22064016851905b1030e04680670112086c4b5408fa30a476c2b0910b01950236044896b243621c449c878b05861d5c39982d303c21584046893081170c340454089811225d403280c30332023c4b8854f01a60b0c185808a81a7023c4b8862f011213344ba40c38576023c4b882f92381023e04789650177172c1c982ce811f022409a8974811b078c492408981120664331800b12ca023449885cf0cd61d5c7798924811b02240cc800b02fe02240cc800b12ca))) (q (q (ReplayFast.packedGroup 6 0x64416985290626079c77982a9068a1404380400fa2be2b8400d8a6b004627f40c3860d001d008e00188ed004628d48aa8367008a2b4411480290311008e107856f06ca0ce4140401ba2be008c76e872b0ea20aec935872d008a0ce419d801b0419008e8af80fd010e02d4022401b8c9628d200cc00301bd005e00f8a66801f17340f582d10e66003c8dc804e801f0e448e0400d83c2158c145866a801315640178245059201840069180800b0e4c7b1400380720064001800502de457c0028003001e18bc33a862d008e434413d80170011006600183e500a1005e001816502410016001800f000a0f942064005800a18b4264800302d62dba002c62f0c5a014423c847300022ea41d08ba10bb209da001c0050006006c00786730cda18042fd80d11ed611ec0124005800a006430e862d002e008a002c61d008619d419686170032006c339800521a6128c17f802a800b003c0018f6b0cda17ec30e80430cea0cb400c801b000a081c01540058006003c336860108f6006431783571ae60012021c003096a010c00d80db1e0d010e02180930006006c007866d0c0217ec23d829f0109010e30c85c68073003c33685fa805718b400e4019801e19b42fd80190bb241e200cc01b0546174427c800f0c5e19d4336862d007209cc00c807f22be056416b8b6a80332e34317862d05ae036c00c40258d160a940d94023860a2e7a00cce0d00f5000e02c801b093e000c000862f07420092001c001004a100c00d800f0c5e18b40018b9b00a214cc21384c91666051c00c810b0492094c0bd8b848033003c5cd822700562e12001c00100360f2c00184730a6a2dd2001c0510c5a18bc339801900020f3426481470036128c007866d08ee106c213804b0bf62e745b38bc7042210fc5d782830336000c0158b8c8037006c02980510c5e185c316861b00460e8420d8473055e4b9c70f40238036000402a805100a6008c1e9804d16f1008e0268b708037014c02a805107b6006c66b815716ed006e007866d0bf60f7c1ed847908f60f0466b8129011201d402d80e9003611140218bbd175e3e7c0cf82830045010e222822d00862eac7cf8f1d1f9d010e22280e9033e0a0c021401b81d2016c5d88bc5175a3f3c0cf82830d720dd400d809481130b9c08481ae80eb493c5b6405396de01440ab805119ae0f6c00080550a8a014466b83db0ce618bc33a866d17420dec02980e080ab01540288cd707b60166007866d0bf61764588862f0c5a02fa02ac05102ae2bf2028c00f081900e6007862f0cea073c01c404d8c5a150c718404b801e03a40718b2680730ecc0fb402b80aa003c317867503ee0cac7e883a9084e0752012c06b025600945f28b0a804b0f141e68b0880471da404b401da2be08e2007c00f0072050c31683050c5e07dc5be834d0146036c921807b06822e7a007c6170c3a18b40078297052a0bda007c0391caa18bc0fb82a70c5a2dac16b834d01b63bfc03d400985ae2d0a000c0f5000202dc0074001803a00240008acd150a456c043875114b20dac77982c306723fa44f9401d801e03640008a27150a012c0af80f5159a002415c834100e9000602c80f500020074025815f1512008c01282c3005615840c187508057009402c8335004609048c291db003a03d4025815f0002002488585a31f4a04dc00585cb0ac90096004801d01ea2974544804b02be01640078025042637f42e587290e621cac34e8ab11cae1be43d387510082234c007862d1cc60bbc02782571585008e004801d01ea28ac31e8a890096057c02c82a10e5e1ca43de8735032e222c73085d10a8e297200ec00f003e057c011801d0d3a0164316802b1fee01342e58a7d001613d453f834b15010136007801f02be00242d1802303c223d43d780b28057003c00f815f004600740f08a47005629f42e583628057008c00e8a4703c2003c00f815f0a9618e48858edd0e5220dc24080f7090629fa011c0090046003c00f815f0d3a016407a862d00a207a40448a471fee00ac27a804c8113016401180f500a2227c0528e5f14fd0146007801f02be168c011800104fa29f2011c00f003e057c02c862d000200242d181e900a204dc02085cb05de008c1da8a51019a2a9a028c00f003e057c34e863900b2168c0f48041009a026c0288088809b06f40908cda8057003c34e802b00e50076004800f009a007416a85791c02080c40f82b0809b010402c401d8012003c00f815f0b461a7431c8089001e007c004815f0b46152c31c8059001e007c0af81e1000245fc2e5902d0656442c004808f003a06dc0268aa7001e007c0af800103061d441b88e5f054e0e6c528401d8002060c05580870fea0074161823e811f003c00f815f0d3a18b400082ef1cc6023c0c18751010e0dac0768a52811f0004241834b05a61ca430a8837056e03e4808856f06a20612044c00f0c5a000442f81370b96287c1778e63144628840c184fd0ea21e8c3fa852b019e0dc433f817701590166007801f02be00242d1800f03d207dc8a98cf480a318e4101813a8097007c007402b8136003a00ec39314a1003e8af8001001e02a40af801d030e27d200ec04b001e0144054801d02be00ac543800103061d4419a80a905860904047400f80562a1c02882c300962ae45608089001e007456784fd00ba016431c8098801f) (ReplayFast.packedGroup 6 0x1cbc3d8800f005a46a42e6855d00ae027c05283bb001900b606d86630cca00b404c809725cd014e029809709f215fa03ec07d08b9013e0568ce8805f025c00b84ab000e013c0179120811712f404540238ca2008a000c3ad000102ce1e5800081630f4400040af87aa0002056c3cd000101c60388000814f16a400040a58b5e0002051c3d30001001e2768006812f0fec003409187fe001a040c485000d012e0f9804a80fb156c0e240518a9a193c0114025810a073433180db00d1006e04d8df28017049c00040058672002c002807d001e020400d866900a1006e002807d001e0ce400d8663014a009200dc24125060034002807d066a09cc153800b0672006c00780a30b460352002c00b000a02061a980c880e7118c00040058016090419c8005261e034a002c1e1004a003c00280518b9600f61408084804b198c306872d00d90016941800d001e152c0f08005012e3d8a002d283001a003c2a581e1004a00140424025a506003431c866b072e17447f6862706d9006e70c80848017006c120833501d6423c00580e7010201cc1a880510385002e00d8241004a002c161810d00570c14671400b866a03ac00584cf04e20cc200dc01b001e0c84882930f0a9e03cc015813e80370004005800704824a0c00685a10a960e4400d81e10ad21ecc3c4922a80370cd40738081003601ca016c07b012201a2012c1a5004a00b4053911e805b00940d28ea9209e00f40d2911f004b069401680250c021a142fe4025804a06940df80f1073500b601281a51cf500960168041004900b60d280a70d420a1c29e80410059029e350853d005102960f4807a801f457c00740a3a2be02ba04ed15f05ad02668af8458812f457c29f4095a2be124a049d15f0761023e8af8218811b457c5264089a2be27e2042d15f151d01fe8af8a1c80f7457c4eb4079a2be27fa03bd15f13d501d68af8a0680db457c5524069a2be2b6a032d15f148901868af8a6080bb457c4f14059a2be277a02bd15f130501562d0800080470b0c01140358716123a004c55501624c3c81592e706fa440494181d1006a176405a82fd047a098c03485fd0836386c004805680a704cc003401b8ee2017412081c300360fe421483f50bba11ac22f40518092029a027c4e7000d000e3128002808709640c84031871a0002007ca9f00622804007804315e2198c8aa8f09147a064402880608063003c029800715e200c41a58ae68063003c029800715e2013c0188ad6808729d402a800f8d32192402c804300ca003c28d804109ee011a032c04315ae280410c91ed23910166021869b00ca001c02c8a750cca058c10c82d72351010e09a8a9f000e19940e68a0100da19244818189008501b60038e5f14e90166324822280a701640298af080c33c9c8f68339031606440b98f0921b22802029c061068228f416183390cc601b40298fe9140101b603c91a902e6436416b40618cc60dac3a886f30e561e0c793800b15ae09448c4405994ea01560438af080a7077c0dc40518dea1be40d5404f8996013c53a8335007100c6265804f14ea0cd420180510ea2014c1b482a7048200c41d940538996013c53a8339068215bc51e405188060cd439583b503c20b4a027c00704362a7a026c1e10139012e1cf85768007000c0f74047800619e2022c0030181010e00182288073000c036402d80063d82015c003203900a60018ff6804b000c29b4023800618aa00dc7710ade09040e1821108a9005e2798006801f176c664400da2be0262004d30f0a9e02c41dc86710cde3ebc28280fb03020b0462984472069001e00380a9001a457c00484c515c10026003800d22be002426289c4801307a4004800d000e130c1d58000801300340038009098a457c00389fd0b9a005a004c00322be001c004800f15c2172c568804100d900368af800d000e12dc016401187220002006d15f001a000400384c1000600340278007152e021c535801109ea11d40078ae1001a013c331818713f900460038011002f02a4570401195a200340278a97010e29ac8aa8a350cc60b142e586fb1e4e00440c5833904de27f2008d1c915a1003e0548006801b00248af915b0dbe0892004c4b7000f006c022800f00220024003801f001a259c11d81e90cc6021c8d482d300ce1734395892d0ea20ad2006c01b008a003c0088007002e008c000800d016e01da006c00f0022001c00d8045010e005c0118001004a2654331808d12fe0cd405e81e1001a0a2c3c58496804b07a491291e6804712ec0074017810e198c00f89c1002e0b0c01191e709760002011c6df0d621bcc3e18755031606440ef836b02e6435c4fd401b823a003a008c00f023a011400d8663001e008c51884bb0002061c0c191990ea20042011c04522aa001a00dc007001e007c8aa8a328023011400389db145a49ac1b58371141a0ce4153833504823fa41fc81a6800f001c004c4bf001d001e1448003001e02dc54a801f1526047402286630c8a26840f4812d0b46279c13e8a8b017229241618241066a001c808918523b600240c28e0902720ecc88580c31e76336a007c00f22be2a5a007c00f22be2b7a007c0030036457c535800f016a153c0229155146a194422382c30c56120401180010ae205840088442804723a48cc84910f161e0c3ab86fb0e661e8c4e2836b06e2)) (q (ReplayFast.packedGroup 6 0x2427a84730066002c02d80b10166470424b91290c22184c15b82bd057e1e0401d804507d20de400a8019044e006c497400b80060074497823b035a006a004c03d0002011c09080070006036c0de8cf100164684004849712e6028c00e400b92de00644e44009807a33c48d0834b092e005c051821517b9000600380010006036c004804d22aa2bba004c001009a28ea003c011004e00e401a8121059e003c67840038006001c0118011014a02aa003c001009a269a001c001009a2a72000c00d00160024003800121121cbc39887bd0f12036c55080030046080c31e80a7003d002e00380090002003450d80470016254200fd1c50b09001e0048001001a036c0038021028e011c51f82b90c7a080c844806f0e520cec39a82df21121cc437c818b2436007a010c00701b60034004800112e6002e00e802300e1001e8ad803d000618e4006800700021d443fa91670d020cfc005804704ce00a40118027146e00c40418017145d002e0048007004a048419c800b0ade019a005c01d06e201ac03882a7009600e40924009800e00042bc8053001a2694004898d0086011c11d800b066a0b0c028915b0dbe1d440a485b706d5002600689a5000624448b340078002001c00680db1302004c0238008800f000400680db000e280c4f48023014e00844ee8047125e0066038801c800f008c0098047000200340538007000600641558a1b23e61edc398860f22a100660538013008e003400080190206286a00cc0010026011c053802d000f036c0068aa1045e28fa000c0010046168c2a58011007d000606d801900b2008c00186390a96015400884970f0e1e043d887bd1c1615a42c1858503da00048e080070d01008600182030682459c0e087f70c2204c2005c9a5010e2662002c0a319e1000e027803d0af217442fd8005008241e402480030b85001601180210ba215e402b803d0bf617e4080804f000a010c02388050cfa032c01783951f6a002c01b84b30c4a0a12005c57900ae00341fb83a10015015e01e80570bf1016616a804e80af113481883bf070a170201cc209007101461308038809f044401c404985d200e2023c049007101061728038805f0b9c01c402b8072009c1044025860600e200dc169008e13d4014804b00ce0764012872b028a25ca009c027002604840de8b410399004e009801a804b00ac017401b8476008c0f182d30e621e24020800d12a1004e00981e305a61cc4358802300e2052a009c027037a04841248023007233c400e806b060602bc051804f004a006c894801309360dec7db834d00a22642020c011092d00e6020803d0071014e06d8018803700d40908032800b006c002404d816e0012010c0210009012e260800480930c0400240478d3e0012021c645000901063218004807b1a7400240398cc20012007c55f001d00ce00284b7097e06f4676402b800a1304052401f832a3db40838d1c8033001400f89d3003208ec34e84bb013600aa018c03100e6344a00cc019017626f200cc9ab003219bc27a801706c2273200cc147024200644e681bd168200cc891846119e2157c8db4019800a130400880050d3e004c894899d0032261201bc041008d00d625f8004805f0044055402b931e00442374027896e0012012cbdd0146339a011c4bb000900768ad8246801f15748944009934a26348aa89d2800f0afc02f4005801e00240038077000a458c0464007801e092406d806d0cc6002433587331dbe001c046400f81b6003c01181cd000e024a007c0db000a024c00486a90cd6393c169804103ad00260078007001e00242e7801c8013002400780250111003e0048005001e009c030400f8012036c334802b005e4414007402f8056002406d8669005e003e00785cb00d20cfc01e402f85763ebc1c581e101dd00ae0048085004f172c007800da20a0c1c7d74009804e003415d8009001e00448e040278012003c2e68027000e0172013c00d0012003c002808d002244a424b804100990036004800f0b9a0034011c007003b036c015400d808200e404540098152022c01391dd0642036c011804b261e153c0048faf220a00dc0068355035200741af830505d5009e0038027005e001c05480c501f213f43d0887107d21e04973900d1c16035c006402f800e036c03a829b004e05f40f1807a8057017403b808700e9009e2a78081005d00160028335048215bc1978027006a0684015403585f6177498f8049045600d41cd4027800a15bc7f4810d004e142201ac24107ba0b2c19a832f027a031c05092d701220b02011c0050ade018a003c023000e01fc02c80db00ca00b633181cc800f036c84487310e561be43a88043006a014c036802d2392062c040806902e6025c003405381b64224395875100861ca47058e4f0cc618ec905831d0b9a0094007921b00a5010e03a90ab00ed00d68448e4f01b600d40368663063a021490d8016806b422439886f9005a005c8e48024805b19940e64023805a153c02182d30e621e2401680230ae2120401a4043805a023c1c5802d01b602540548057092e1e2c37d854f004602040218075069601e2047c1e10aed015e3f28e6523521e2430981e1051900b6007809d05a61cbc72787b1005a35bc04e82d30e621e2400785cd011e015c055838b002211c44388017012e10aa016c09d05a6) (ReplayFast.packedGroup 1 0x46003401a81210002000c01a812100020e840158ce6800701f400e802b0009000600180070002010c02381210026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26555 : (runProg 6 (evenMask 217) (s26555,get4 s26555 0) p26555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6607 := (m.poolC false [33, 36] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h42 h64 h78 h84 h90 h96 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u42 (R u26 (R u14 Z459 14) 26) 42)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u42 (R u14 Z2367 14) 42) 62)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26555 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3983,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5301,Z917,Z917⟩,⟨Z1919,Z6763,Z1919,Z1919⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7852 u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z190 u84 84),Z4374,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1135 7),(R Z5591 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z6861 u116 116),Z2083,Z2083⟩,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4687,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1430,Z5978,Z1430,Z1430⟩,⟨Z2409,(R (R Z7128 u10 10) u28 28),Z2409,Z2409⟩,Z3498⟩,⟨⟨Z644,(R Z5067 u84 84),Z644,Z644⟩,⟨(R u65 Z1695 65),Z6366,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,(R Z7473 u16 16),Z2632,Z2632⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4131 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z976,Z5446,Z976,Z976⟩,⟨Z1955,(R Z6785 u16 16),Z1955,Z1955⟩,(R u121 Z2956 121)⟩,⟨⟨Z285,(R Z4427 u96 96),Z285,Z285⟩,⟨(R u71 Z1172 71),(R Z5642 u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6893 u10 10),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4760 u84 84),(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨Z1479,Z6050,Z1479,Z1479⟩,⟨(R u107 Z2446 107),Z7185,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3545⟩,⟨⟨(R u71 Z733 71),(R (R Z5119 u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1759 u106 106),(R Z6538 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2669,(R (R Z7529 u28 28) u116 116),Z2669,Z2669⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4172 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u117 Z1058 117),Z5501,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1992 7),Z6806,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z317 7),Z4484,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),Z5691,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2285 108),Z6958,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3372⟩,⟨⟨(R u107 Z535 107),Z4818,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1560,(R (R Z6111 u10 10) u16 16),Z1560,Z1560⟩,⟨(R u108 Z2497 108),(R Z7256 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3595⟩,⟨⟨(R Z809 u96 96),(R Z5166 u84 84),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1818,Z6630,Z1818,Z1818⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7631,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),Z5540,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,(R Z6829 u28 28),Z2030,Z2030⟩,(R Z3119 u116 116)⟩,⟨⟨Z334,Z4551,Z334,Z334⟩,⟨Z1369,Z5826,Z1369,Z1369⟩,⟨Z2330,(R (R Z7071 u10 10) u16 16),Z2330,Z2330⟩,Z3434⟩,⟨⟨Z584,Z4848,Z584,Z584⟩,⟨(R Z1602 u96 96),Z6210,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2576,Z7309,Z2576,Z2576⟩,Z3644⟩,⟨⟨Z864,Z5223,Z864,Z864⟩,⟨Z1857,(R Z6737 u10 10),Z1857,Z1857⟩,⟨(R u120 Z2856 120),(R (R Z7752 u28 28) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3996,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z940,(R Z5418 u96 96),Z940,Z940⟩,⟨Z1928,Z6767,Z1928,Z1928⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4392,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5597 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6871,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3255⟩,⟨⟨(R u65 Z415 65),Z4703,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5998,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2427 u43 43),(R (R Z7136 u10 10) u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3505⟩,⟨⟨Z651,(R (R Z5089 u84 84) u96 96),Z651,Z651⟩,⟨Z1706,Z6382,Z1706,Z1706⟩,⟨Z2652,Z7496,Z2652,Z2652⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4138 u84 84) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,Z5452,Z983,Z983⟩,⟨Z1965,(R (R Z6791 u16 16) u116 116),Z1965,Z1965⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z294 u78 78),(R Z4446 u96 96),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1187,Z5656,Z1187,Z1187⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6898 u10 10),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3325⟩,⟨⟨Z493,Z4770,Z493,Z493⟩,⟨Z1490,(R Z6062 u28 28),Z1490,Z1490⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z7209,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3563⟩,⟨⟨(R u71 Z742 71),(R (R Z5125 u84 84) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1763 u106 106),(R (R Z6562 u28 28) u116 116),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2676,Z7547,Z2676,Z2676⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4195,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z5513 u96 96),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6810,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 Z321 71),Z4494,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),Z5697,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u108 (R Z2294 u106 106) 108),(R (R Z6999 u28 28) u116 116),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,Z3384⟩,⟨⟨(R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44),Z4824,(R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z569 u10 10) u16 16) u28 28) u44 44)⟩,⟨Z1569,(R (R Z6130 u10 10) u28 28),Z1569,Z1569⟩,⟨Z2507,Z7272,Z2507,Z2507⟩,Z3610⟩,⟨⟨(R u1 Z817 1),(R Z5172 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,(R Z6682 u116 116),Z1824,Z1824⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7688 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4340,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1107,Z5561,Z1107,Z1107⟩,⟨Z2058,(R Z6840 u28 28),Z2058,Z2058⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z340 7),Z4641,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,Z5845,Z1375,Z1375⟩,⟨(R Z2344 u125 125),(R (R Z7075 u10 10) u16 16),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3445⟩,⟨⟨Z589,Z4878,Z589,Z589⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6230,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2584 u58 58),(R Z7412 u16 16),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3651⟩,⟨⟨(R u26 Z879 26),(R Z5241 u96 96),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1871,(R Z6742 u10 10),Z1871,Z1871⟩,⟨(R u117 Z2862 117),(R Z7780 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z964 u84 84),Z5425,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1940,Z6771,Z1940,Z1940⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4404,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5625 u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R (R u42 (R Z2159 u10 10) 42) u44 44) u46 46) u58 58),(R Z6885 u10 10),(R (R (R (R u42 (R Z2159 u10 10) 42) u44 44) u46 46) u58 58),(R (R (R (R u42 (R Z2159 u10 10) 42) u44 44) u46 46) u58 58)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u65 Z424 65),Z4730,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1461,(R Z6022 u116 116),Z1461,Z1461⟩,⟨(R u107 Z2433 107),(R Z7155 u10 10),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3517⟩,⟨⟨(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46),(R (R Z5102 u84 84) u96 96),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z678 u10 10) 14) u16 16) u30 30) u46 46)⟩,⟨(R u42 Z1726 42),Z6419,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2658,(R Z7512 u28 28),Z2658,Z2658⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4144 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z994 u28 28),Z5481,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1975 u118 118),(R Z6796 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3018⟩,⟨⟨(R Z298 u78 78),(R Z4451 u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1212 120),Z5662,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u107 Z2235 107),Z6911,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3337⟩,⟨⟨(R Z518 u43 43),Z4782,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1498 u125 125),Z6071,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2482,Z7231,Z2482,Z2482⟩,Z3569⟩,⟨⟨(R u71 Z749 71),(R Z5131 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1788,Z6602,Z1788,Z1788⟩,⟨Z2686,(R Z7586 u116 116),Z2686,Z2686⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4232,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1083,Z5521,Z1083,Z1083⟩,⟨(R u71 Z2013 71),Z6815,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 Z326 71),Z4508,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),Z5730,(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58)⟩,⟨(R Z2318 u46 46),(R (R Z7038 u10 10) u16 16),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3390⟩,⟨⟨(R u108 Z576 108),(R Z4832 u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1591,(R Z6146 u10 10),Z1591,Z1591⟩,⟨(R u121 Z2541 121),Z7278,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩,⟨⟨(R u65 Z843 65),(R Z5181 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1831,Z6718,Z1831,Z1831⟩,⟨Z2825,(R Z7734 u28 28),Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨Z161,Z4348,Z161,Z161⟩,⟨Z1116,Z5570,Z1116,Z1116⟩,⟨(R u120 Z2068 120),(R Z6845 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 Z362 71),Z4650,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1384,Z5862,Z1384,Z1384⟩,⟨(R u126 Z2377 126),(R (R (R Z7080 u10 10) u16 16) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3451⟩,⟨⟨Z593,Z4892,Z593,Z593⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6318 u16 16),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7442 u16 16) u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3666⟩,⟨⟨Z897,Z5252,Z897,Z897⟩,⟨(R Z1897 u53 53),Z6748,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2912 120),(R Z7810 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4044,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,(R Z5436 u96 96),Z969,Z969⟩,⟨(R Z1950 u46 46),(R Z6779 u16 16),(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u121 Z2951 121)⟩,⟨⟨Z247,Z4420,Z247,Z247⟩,⟨(R u71 Z1165 71),(R Z5636 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6889 u10 10),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u65 Z431 65),(R Z4753 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1472 u30 30),Z6034,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2438 107),(R (R Z7165 u10 10) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3525⟩,⟨⟨(R u7 Z720 7),(R Z5109 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1744,Z6474,Z1744,Z1744⟩,⟨(R Z2663 u116 116),(R Z7520 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4163 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u53 53),Z5493,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),Z6800,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z306 7),(R Z4466 u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5685,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6948,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3353⟩,⟨⟨(R u107 Z523 107),Z4811,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1553,(R Z6094 u116 116),Z1553,Z1553⟩,⟨Z2489,Z7242,Z2489,Z2489⟩,Z3575⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5137 u84 84),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1797,Z6618,Z1797,Z1797⟩,⟨(R u117 Z2757 117),(R Z7603 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3786⟩⟩,⟨⟨⟨Z88,(R Z4318 u96 96),Z88,Z88⟩,⟨Z1095,Z5527,Z1095,Z1095⟩,⟨(R u71 Z2021 71),Z6821,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4512,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1360,Z5745,Z1360,Z1360⟩,⟨Z2322,(R (R Z7053 u10 10) u16 16),Z2322,Z2322⟩,Z3427⟩,⟨⟨Z580,Z4842,Z580,Z580⟩,⟨Z1597,(R Z6166 u10 10),Z1597,Z1597⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7286,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩,⟨⟨(R u65 Z851 65),Z5210,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1846 108),Z6728,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7743 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z3861⟩⟩,⟨⟨⟨Z165,Z4368,Z165,Z165⟩,⟨(R Z1127 u118 118),Z5580,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2073 120),Z6851,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u71 Z366 71),Z4667,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1390,(R Z5958 u10 10),Z1390,Z1390⟩,⟨Z2401,(R (R Z7097 u10 10) u28 28),Z2401,Z2401⟩,Z3456⟩,⟨⟨(R u14 Z609 14),(R Z5059 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1680,(R (R Z6342 u16 16) u116 116),Z1680,Z1680⟩,⟨Z2613,(R (R Z7466 u16 16) u116 116),Z2613,Z2613⟩,Z3677⟩,⟨⟨(R Z913 u84 84),Z5266,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u117 Z1903 117),Z6758,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z7826,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3984,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5302,Z926,Z926⟩,⟨Z1924,(R Z6764 u16 16),Z1924,Z1924⟩,(R u57 Z2938 57)⟩,⟨⟨(R Z191 u84 84),Z4376,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1137 7),(R Z5592 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6862,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R Z3234 u64 64)⟩,⟨⟨Z386,Z4688,Z386,Z386⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5982,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2411,(R (R Z7130 u10 10) u28 28),Z2411,Z2411⟩,Z3500⟩,⟨⟨(R Z646 u78 78),(R Z5071 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u65 Z1698 65),Z6370,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R (R Z7481 u16 16) u116 116),Z2634,Z2634⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4132 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,Z5447,Z977,Z977⟩,⟨Z1957,(R Z6786 u16 16),Z1957,Z1957⟩,(R u121 Z2957 121)⟩,⟨⟨Z286,(R Z4439 u96 96),Z286,Z286⟩,⟨(R u71 Z1174 71),(R Z5645 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6894 u10 10),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3318⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4762 u84 84),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1481,Z6051,Z1481,Z1481⟩,⟨Z2451,(R Z7201 u16 16),Z2451,Z2451⟩,Z3546⟩,⟨⟨(R u71 Z736 71),(R (R Z5120 u84 84) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1760 u106 106),(R Z6542 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2670,Z7539,Z2670,Z2670⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4182 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1064 117),Z5502,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1993 7),Z6807,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z318 71),Z4486,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),Z5692,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2286 108),(R Z6980 u116 116),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3373⟩,⟨⟨(R u107 Z538 107),Z4819,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1562,(R Z6114 u10 10),Z1562,Z1562⟩,⟨(R u108 Z2498 108),Z7262,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3596⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5167 u84 84),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1819,Z6634,Z1819,Z1819⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7641 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5541,Z1103,Z1103⟩,⟨Z2041,Z6830,Z2041,Z2041⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z335 7),Z4622,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,Z5830,Z1370,Z1370⟩,⟨Z2336,(R (R (R Z7072 u10 10) u16 16) u28 28),Z2336,Z2336⟩,Z3437⟩,⟨⟨(R u108 Z585 108),Z4853,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1603 u96 96),Z6214,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2579,Z7314,Z2579,Z2579⟩,Z3645⟩,⟨⟨(R u26 Z875 26),Z5233,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u108 Z1859 108),(R (R Z6738 u10 10) u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2858 120),(R (R Z7757 u28 28) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3998 u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z941,Z5419,Z941,Z941⟩,⟨Z1930,Z6768,Z1930,Z1930⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4394,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5600 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),(R Z6876 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3257⟩,⟨⟨(R u65 Z418 65),Z4704,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1445 u84 84) u96 96),Z6002,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u107 Z2428 107),(R Z7145 u10 10),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3506⟩,⟨⟨(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46),(R Z5090 u84 84),(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46),(R (R (R (R u14 (R Z675 u10 10) 14) u16 16) u30 30) u46 46)⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨Z2655,(R Z7499 u116 116),Z2655,Z2655⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4139 u84 84) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,Z5453,Z986,Z986⟩,⟨(R Z1971 u118 118),Z6793,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z295 u78 78),(R Z4447 u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1193,Z5657,Z1193,Z1193⟩,⟨(R u107 Z2226 107),(R (R Z6899 u10 10) u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3326⟩,⟨⟨Z499,Z4772,Z499,Z499⟩,⟨(R Z1495 u125 125),Z6066,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7210,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3564⟩,⟨⟨(R u71 Z745 71),(R (R Z5126 u84 84) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u106 106),Z6570,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2680,(R Z7550 u116 116),Z2680,Z2680⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4196,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5514 u96 96),Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6811,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z322 71),Z4495,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),Z5700,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,Z7003,Z2295,Z2295⟩,Z3385⟩,⟨⟨(R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44),Z4825,(R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44),(R (R (R (R Z572 u10 10) u16 16) u28 28) u44 44)⟩,⟨Z1574,(R Z6134 u10 10),Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z7273,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3611⟩,⟨⟨(R u1 Z823 1),(R Z5176 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z6713 u10 10),Z1825,Z1825⟩,⟨(R u62 Z2789 62),(R Z7690 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3825⟩⟩,⟨⟨⟨Z141,Z4342,Z141,Z141⟩,⟨Z1110,Z5564,Z1110,Z1110⟩,⟨(R u120 Z2059 120),(R Z6841 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4643,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1376,Z5852,Z1376,Z1376⟩,⟨(R Z2345 u125 125),(R (R Z7076 u10 10) u16 16),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3446⟩,⟨⟨(R u108 Z590 108),Z4881,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6294 u16 16),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u58 58),(R (R Z7413 u16 16) u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3661⟩,⟨⟨(R u26 Z882 26),(R Z5245 u96 96),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1893,(R Z6743 u10 10),Z1893,Z1893⟩,⟨(R u117 Z2865 117),Z7782,(R u117 Z2865 117),(R u117 Z2865 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4030,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z966 u84 84),Z5429,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1943,Z6773,Z1943,Z1943⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4415,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5626 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R u42 (R Z2160 u10 10) 42) u44 44) u58 58),(R (R Z6886 u10 10) u16 16),(R (R (R u42 (R Z2160 u10 10) 42) u44 44) u58 58),(R (R (R u42 (R Z2160 u10 10) 42) u44 44) u58 58)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u65 Z427 65),Z4731,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1469 u30 30),Z6026,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2434 107),(R (R Z7156 u10 10) u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3519⟩,⟨⟨Z705,(R Z5103 u84 84),Z705,Z705⟩,⟨(R u42 Z1729 42),Z6430,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2659,Z7513,Z2659,Z2659⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4159 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z996 u28 28),Z5482,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1976 u118 118),Z6797,(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z302 7),(R Z4452 u96 96),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u120 Z1224 120),Z5680,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u107 Z2241 107),Z6912,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3341⟩,⟨⟨(R Z519 u43 43),Z4799,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1499 u125 125),Z6074,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 Z2485 108),Z7232,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3570⟩,⟨⟨(R u71 Z751 71),(R Z5132 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1789 u43 43),Z6603,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R Z2687 u56 56),(R Z7588 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4236,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1088,Z5524,Z1088,Z1088⟩,⟨(R u71 Z2016 71),(R Z6816 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3071⟩,⟨⟨(R u71 Z327 71),Z4509,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),Z5736,(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2319 u46 46),(R (R Z7043 u10 10) u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3422⟩,⟨⟨Z577,(R Z4836 u96 96),Z577,Z577⟩,⟨Z1592,(R Z6150 u10 10),Z1592,Z1592⟩,⟨(R u121 Z2542 121),Z7280,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨(R u65 Z845 65),(R Z5182 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1834,Z6719,Z1834,Z1834⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7736 u28 28),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3858⟩⟩,⟨⟨⟨Z162,Z4352,Z162,Z162⟩,⟨(R Z1124 u118 118),Z5571,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2070 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u71 Z363 71),Z4654,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1385,Z5868,Z1385,Z1385⟩,⟨(R u126 Z2382 126),(R Z7084 u10 10),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3452⟩,⟨⟨Z599,Z4893,Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z6319 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7444 u16 16) u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3668⟩,⟨⟨Z909,Z5253,Z909,Z909⟩,⟨Z1899,Z6751,Z1899,Z1899⟩,⟨(R u120 Z2913 120),Z7818,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4046,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z971,(R Z5437 u96 96),Z971,Z971⟩,⟨Z1951,(R Z6780 u16 16),Z1951,Z1951⟩,(R u121 Z2952 121)⟩,⟨⟨(R u14 Z261 14),(R Z4422 u96 96),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u71 Z1167 71),(R Z5637 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6890 u10 10),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,(R u126 Z3293 126)⟩,⟨⟨Z436,(R Z4754 u84 84),Z436,Z436⟩,⟨Z1475,Z6035,Z1475,Z1475⟩,⟨(R u107 Z2439 107),(R (R Z7170 u10 10) u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3530⟩,⟨⟨(R u7 Z722 7),(R Z5113 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1750,Z6506,Z1750,Z1750⟩,⟨(R Z2664 u116 116),(R Z7523 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4167 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1049 u53 53),Z5494,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1986 7),Z6801,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z308 7),(R Z4468 u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5686,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6949 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3355⟩,⟨⟨Z525,(R Z4813 u96 96),Z525,Z525⟩,⟨Z1554,(R Z6102 u10 10),Z1554,Z1554⟩,⟨(R u108 Z2491 108),Z7247,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3589⟩,⟨⟨(R Z806 u78 78),(R Z5142 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u107 Z1799 107),Z6619,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2758 117),Z7615,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4319 u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1097 u30 30),Z5530,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2022 71),Z6823,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4523,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z5752,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,(R (R Z7068 u10 10) u16 16),Z2323,Z2323⟩,Z3428⟩,⟨⟨(R u108 Z581 108),Z4843,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨Z1598,Z6178,Z1598,Z1598⟩,⟨Z2560,Z7291,Z2560,Z2560⟩,Z3621⟩,⟨⟨(R u65 Z853 65),Z5214,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1849 108),(R Z6732 u10 10),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z7746 u28 28) u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z3862⟩⟩,⟨⟨⟨Z166,(R Z4370 u96 96),Z166,Z166⟩,⟨(R Z1128 u118 118),Z5586,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2075 120),Z6853,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3211⟩,⟨⟨(R u71 Z367 71),Z4668,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1391,Z5962,Z1391,Z1391⟩,⟨Z2403,(R Z7100 u10 10),Z2403,Z2403⟩,Z3458⟩,⟨⟨Z625,(R (R Z5060 u84 84) u96 96),Z625,Z625⟩,⟨(R u65 Z1689 65),Z6350,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z7468 u16 16),Z2619,Z2619⟩,Z3689⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5286,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u117 Z1905 117),Z6759,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z7830 u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3990,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,Z5305,Z935,Z935⟩,⟨Z1925,Z6765,Z1925,Z1925⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z192 u84 84),Z4379,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1139 7),(R Z5593 u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6867 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3246⟩,⟨⟨Z387,Z4692,Z387,Z387⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5990 u28 28),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2415,(R (R Z7134 u10 10) u28 28),Z2415,Z2415⟩,Z3501⟩,⟨⟨(R Z647 u78 78),(R Z5072 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u65 Z1701 65),Z6374,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2635,Z7490,Z2635,Z2635⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4134 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z5448,Z980,Z980⟩,⟨Z1961,(R Z6788 u16 16),Z1961,Z1961⟩,(R u121 Z2961 121)⟩,⟨⟨Z289,(R Z4440 u96 96),Z289,Z289⟩,⟨(R u71 Z1175 71),(R Z5652 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6895 u10 10),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3319⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4766 u84 84),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1484,Z6054,Z1484,Z1484⟩,⟨Z2454,Z7204,Z2454,Z2454⟩,Z3547⟩,⟨⟨(R u71 Z739 71),(R (R Z5121 u84 84) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1761,(R Z6546 u28 28),Z1761,Z1761⟩,⟨Z2674,Z7541,Z2674,Z2674⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4184 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1067 117),Z5508,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1995 7),(R Z6808 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z319 71),Z4490,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),Z5693,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2287 108),(R Z6990 u116 116),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3375⟩,⟨⟨Z540,Z4820,Z540,Z540⟩,⟨Z1563,(R Z6115 u10 10),Z1563,Z1563⟩,⟨Z2500,Z7266,Z2500,Z2500⟩,Z3608⟩,⟨⟨Z811,(R Z5170 u84 84),Z811,Z811⟩,⟨Z1821,(R Z6646 u116 116),Z1821,Z1821⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7645 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4327,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1104,Z5559,Z1104,Z1104⟩,⟨(R Z2053 u56 56),(R Z6837 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z337 7),Z4623,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,Z5837,Z1372,Z1372⟩,⟨Z2339,(R (R Z7073 u10 10) u16 16),Z2339,Z2339⟩,Z3439⟩,⟨⟨Z586,Z4857,Z586,Z586⟩,⟨(R Z1604 u96 96),Z6222,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2581 u58 58),(R Z7353 u28 28),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3647⟩,⟨⟨Z877,(R Z5235 u96 96),Z877,Z877⟩,⟨(R u108 Z1862 108),(R Z6740 u10 10),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2859 120),(R (R Z7761 u28 28) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3999 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,Z5423,Z942,Z942⟩,⟨Z1931,(R Z6769 u28 28),Z1931,Z1931⟩,(R u57 Z2944 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4399,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5601 u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),(R Z6881 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u65 Z421 65),Z4707,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6010,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2429,(R (R Z7150 u10 10) u116 116),Z2429,Z2429⟩,Z3509⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R Z5096 u84 84),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨(R u42 Z1723 42),(R Z6394 u116 116),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2656,Z7501,Z2656,Z2656⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4140 u84 84) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z5456,Z989,Z989⟩,⟨(R Z1973 u118 118),Z6794,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z296,(R Z4448 u96 96),Z296,Z296⟩,⟨(R Z1205 u56 56),Z5658,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u107 Z2233 107),(R Z6900 u10 10),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3328⟩,⟨⟨Z514,Z4776,Z514,Z514⟩,⟨(R Z1496 u125 125),Z6067,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R Z7213 u116 116),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,Z3566⟩,⟨⟨(R u71 Z746 71),(R Z5127 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1768,Z6574,Z1768,Z1768⟩,⟨Z2681,(R Z7559 u116 116),Z2681,Z2681⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4203 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5519 u96 96),Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z6812,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 Z324 71),Z4496,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5701,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2310,Z7004,Z2310,Z2310⟩,Z3386⟩,⟨⟨Z573,(R Z4826 u96 96),Z573,Z573⟩,⟨Z1579,(R Z6138 u10 10),Z1579,Z1579⟩,⟨(R u121 Z2535 121),Z7275,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨(R u1 Z828 1),(R Z5177 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1828,Z6714,Z1828,Z1828⟩,⟨(R u62 Z2790 62),(R (R Z7695 u28 28) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3830⟩⟩,⟨⟨⟨Z158,Z4343,Z158,Z158⟩,⟨Z1113,Z5566,Z1113,Z1113⟩,⟨(R u120 Z2062 120),(R Z6842 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z344 7),Z4644,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,Z5855,Z1378,Z1378⟩,⟨(R Z2346 u125 125),(R (R Z7077 u10 10) u16 16),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3447⟩,⟨⟨(R u108 Z591 108),Z4882,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z6306 u16 16),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2586 u58 58),(R Z7418 u16 16),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3663⟩,⟨⟨(R u26 Z884 26),Z5250,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1894 u53 53),(R Z6745 u10 10),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2866 117),Z7798,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4031,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z967 u84 84),Z5430,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1945 u46 46),Z6774,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4416,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5627 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R Z6887 u10 10),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u10 10) 42) u46 46) u58 58)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u65 Z428 65),Z4732,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1470 u30 30),(R Z6030 u10 10),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2435,(R Z7158 u10 10),Z2435,Z2435⟩,Z3521⟩,⟨⟨(R u7 Z716 7),(R Z5107 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1735,Z6462,Z1735,Z1735⟩,⟨(R Z2660 u116 116),Z7515,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4160 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z5486,Z1023,Z1023⟩,⟨Z1977,Z6798,Z1977,Z1977⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z304 7),(R Z4462 u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5681,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6946,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3351⟩,⟨⟨Z520,Z4801,Z520,Z520⟩,⟨(R u126 Z1535 126),Z6082,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 Z2487 108),Z7233,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3572⟩,⟨⟨Z754,(R Z5133 u84 84),Z754,Z754⟩,⟨(R Z1790 u43 43),Z6607,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2689 u56 56),(R (R Z7595 u28 28) u116 116),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4247,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1089,Z5525,Z1089,Z1089⟩,⟨(R u71 Z2018 71),Z6817,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4510,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1341,Z5738,Z1341,Z1341⟩,⟨(R Z2320 u46 46),(R Z7048 u10 10),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3424⟩,⟨⟨Z578,Z4838,Z578,Z578⟩,⟨Z1594,(R Z6158 u10 10),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7281 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3618⟩,⟨⟨(R u65 Z847 65),(R Z5185 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1837,Z6722,Z1837,Z1837⟩,⟨(R (R Z2849 u53 53) u56 56),(R (R Z7739 u28 28) u116 116),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3859⟩⟩,⟨⟨⟨Z163,Z4362,Z163,Z163⟩,⟨(R Z1125 u118 118),Z5575,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2071,Z6848,Z2071,Z2071⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z364 71),Z4655,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1388,Z5923,Z1388,Z1388⟩,⟨(R u126 Z2388 126),(R (R Z7093 u10 10) u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3454⟩,⟨⟨(R u14 Z602 14),Z4903,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u1 Z1666 1),(R Z6330 u16 16),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2611 u118 118),(R Z7455 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3670⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5256,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1900 117),Z6752,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2914 120),Z7820,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4123 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,(R Z5441 u96 96),Z973,Z973⟩,⟨Z1952,(R Z6782 u16 16),Z1952,Z1952⟩,(R u121 Z2953 121)⟩,⟨⟨(R u14 Z267 14),(R Z4423 u96 96),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1169 71),(R Z5638 u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z6891 u10 10) u28 28),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4755 u84 84) u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1476,(R Z6042 u16 16),Z1476,Z1476⟩,⟨(R u107 Z2440 107),(R (R Z7172 u10 10) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3531⟩,⟨⟨(R u7 Z723 7),(R Z5114 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,(R Z6526 u116 116),Z1754,Z1754⟩,⟨Z2665,(R Z7524 u28 28),Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4168 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u117 Z1053 117),Z5497,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),Z6803,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z315 7),Z4472,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5687,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6953,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3357⟩,⟨⟨(R u107 Z529 107),Z4814,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1555,(R Z6106 u10 10),Z1555,Z1555⟩,⟨(R u108 Z2493 108),(R Z7252 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3591⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R Z5147 u84 84),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u107 Z1808 107),(R Z6622 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2761 117),(R Z7625 u116 116),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4320 u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1098 u30 30),Z5531,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2023 71),Z6824,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u71 Z332 71),Z4547,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),Z5818,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,(R (R Z7069 u10 10) u16 16),Z2325,Z2325⟩,Z3430⟩,⟨⟨(R u108 Z582 108),Z4844,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1600 u96 96),Z6198,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2572,(R Z7292 u116 116),Z2572,Z2572⟩,Z3633⟩,⟨⟨(R u65 Z854 65),Z5216,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u108 Z1853 108),(R (R Z6733 u10 10) u16 16),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7748 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z3864⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4371 u96 96),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1129,(R Z5587 u96 96),Z1129,Z1129⟩,⟨(R u120 Z2076 120),Z6857,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3231⟩,⟨⟨(R u71 Z368 71),Z4670,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1392,(R Z5970 u16 16),Z1392,Z1392⟩,⟨Z2404,(R (R Z7105 u10 10) u116 116),Z2404,Z2404⟩,Z3489⟩,⟨⟨Z638,(R Z5061 u84 84),Z638,Z638⟩,⟨(R u65 Z1692 65),(R Z6362 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z7469 u16 16),Z2620,Z2620⟩,Z3691⟩,⟨⟨(R Z915 u90 90),Z5290,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u117 Z1911 117),Z6761,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z7831,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3994,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,Z5312,Z938,Z938⟩,⟨Z1927,Z6766,Z1927,Z1927⟩,(R u57 Z2941 57)⟩,⟨⟨Z194,Z4391,Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5596 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6869,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3254⟩,⟨⟨(R u1 Z398 1),Z4702,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5994,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2426 u43 43),(R (R (R Z7135 u10 10) u28 28) u116 116),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3503⟩,⟨⟨(R Z650 u78 78),(R Z5088 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1704 65),Z6378,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2651,(R Z7491 u28 28),Z2651,Z2651⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4136 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z5449,Z982,Z982⟩,⟨Z1963,(R Z6790 u16 16),Z1963,Z1963⟩,(R u121 Z2962 121)⟩,⟨⟨Z292,(R Z4442 u96 96),Z292,Z292⟩,⟨Z1182,Z5655,Z1182,Z1182⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6896 u10 10),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3322⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4767 u84 84),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1487,Z6058,Z1487,Z1487⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7208,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R u71 Z740 71),(R (R Z5122 u84 84) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1762 u106 106),(R Z6550 u28 28),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2675,Z7546,Z2675,Z2675⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4188 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1070,(R Z5509 u96 96),Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z6809,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z320 71),Z4492,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),Z5696,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2288 108),(R Z6994 u28 28),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3382⟩,⟨⟨Z546,Z4821,Z546,Z546⟩,⟨Z1566,(R Z6118 u10 10),Z1566,Z1566⟩,⟨Z2504,Z7271,Z2504,Z2504⟩,Z3609⟩,⟨⟨(R u1 Z814 1),(R Z5171 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1822,(R Z6666 u116 116),Z1822,Z1822⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7667,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4339,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1105,Z5560,Z1105,Z1105⟩,⟨(R Z2055 u56 56),(R Z6839 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z338 7),Z4627,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1373,Z5841,Z1373,Z1373⟩,⟨(R Z2342 u125 125),(R (R Z7074 u10 10) u16 16),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3443⟩,⟨⟨(R u108 Z588 108),Z4877,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1605,(R Z6226 u116 116),Z1605,Z1605⟩,⟨(R Z2582 u58 58),Z7367,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3649⟩,⟨⟨(R u26 Z878 26),(R Z5239 u96 96),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1867 u116 116),(R Z6741 u10 10),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2860 120),(R (R Z7768 u28 28) u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4004,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z5424,Z943,Z943⟩,⟨Z1937,Z6770,Z1937,Z1937⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4400,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5606 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R Z6884 u10 10),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2157 42) u44 44) u46 46) u58 58)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u65 Z422 65),Z4708,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,Z6018,Z1447,Z1447⟩,⟨Z2430,(R Z7153 u10 10),Z2430,Z2430⟩,Z3512⟩,⟨⟨(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R Z5101 u84 84),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46),(R (R (R u14 (R Z677 u10 10) 14) u30 30) u46 46)⟩,⟨Z1724,Z6398,Z1724,Z1724⟩,⟨Z2657,(R Z7510 u116 116),Z2657,Z2657⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4142 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z992 u28 28),Z5458,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z1974 u118 118),Z6795,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z297 u78 78),(R Z4450 u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1207 u56 56),Z5661,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2234 107),Z6910,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3333⟩,⟨⟨(R Z515 u43 43),Z4778,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1497 u125 125),Z6070,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z7226,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3568⟩,⟨⟨(R u71 Z748 71),(R Z5130 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1787 u43 43),(R Z6594 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2682,(R Z7578 u28 28),Z2682,Z2682⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4208,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R Z5520 u96 96),Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6813,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z325 71),Z4506,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),Z5707,(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2316 u46 46),Z7016,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3388⟩,⟨⟨Z575,(R Z4830 u96 96),Z575,Z575⟩,⟨Z1590,(R Z6139 u10 10),Z1590,Z1590⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7277,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3614⟩,⟨⟨(R u65 Z840 65),(R Z5178 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1830,Z6715,Z1830,Z1830⟩,⟨(R u62 Z2792 62),Z7712,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3833⟩⟩,⟨⟨⟨Z159,Z4347,Z159,Z159⟩,⟨Z1114,Z5567,Z1114,Z1114⟩,⟨(R u120 Z2064 120),(R Z6843 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z361 71),Z4647,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1381,Z5856,Z1381,Z1381⟩,⟨(R Z2347 u125 125),(R (R Z7079 u10 10) u16 16),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3449⟩,⟨⟨(R u108 Z592 108),Z4883,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z6310 u16 16) u28 28),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2596,(R (R Z7421 u16 16) u116 116),Z2596,Z2596⟩,Z3665⟩,⟨⟨Z887,Z5251,Z887,Z887⟩,⟨(R Z1895 u53 53),(R (R Z6746 u10 10) u116 116),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2868,(R Z7801 u116 116),Z2868,Z2868⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z968 u84 84),(R Z5431 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1949 u46 46),Z6776,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4419,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),(R Z5630 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R u42 (R Z2162 u10 10) 42) u44 44) u46 46) u58 58),(R Z6888 u10 10),(R (R (R (R u42 (R Z2162 u10 10) 42) u44 44) u46 46) u58 58),(R (R (R (R u42 (R Z2162 u10 10) 42) u44 44) u46 46) u58 58)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u65 Z430 65),(R Z4751 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1471 u30 30),(R Z6031 u10 10),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2437,(R (R Z7161 u10 10) u116 116),Z2437,Z2437⟩,Z3524⟩,⟨⟨(R u7 Z719 7),(R Z5108 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,Z6466,Z1741,Z1741⟩,⟨(R Z2661 u116 116),Z7516,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3752⟩⟩,⟨⟨⟨Z35,(R Z4162 u84 84),Z35,Z35⟩,⟨Z1044,Z5488,Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6799,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z305 7),(R Z4464 u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,Z5682,Z1235,Z1235⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6947,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3352⟩,⟨⟨Z522,Z4805,Z522,Z522⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6090,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2488,Z7241,Z2488,Z2488⟩,Z3574⟩,⟨⟨Z791,(R Z5136 u84 84),Z791,Z791⟩,⟨(R Z1791 u43 43),Z6610,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2691 u56 56),Z7598,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3784⟩⟩,⟨⟨⟨Z87,Z4316,Z87,Z87⟩,⟨Z1092,Z5526,Z1092,Z1092⟩,⟨(R u71 Z2019 71),Z6820,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z329 71),Z4511,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1358,Z5741,Z1358,Z1358⟩,⟨Z2321,(R (R Z7051 u10 10) u116 116),Z2321,Z2321⟩,Z3425⟩,⟨⟨(R u108 Z579 108),Z4841,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1595,(R (R Z6162 u10 10) u116 116),Z1595,Z1595⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7282,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3619⟩,⟨⟨(R u65 Z849 65),(R Z5192 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,Z6725,Z1845,Z1845⟩,⟨(R Z2850 u56 56),(R Z7741 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3860⟩⟩,⟨⟨⟨Z164,Z4364,Z164,Z164⟩,⟨(R Z1126 u118 118),Z5579,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2072 120),Z6850,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z365 71),Z4666,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1389,Z5954,Z1389,Z1389⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7096 u10 10),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3455⟩,⟨⟨(R u14 Z603 14),(R Z5058 u84 84),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u1 Z1672 1),(R Z6338 u16 16),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7461 u16 16),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3675⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5257,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1902,Z6756,Z1902,Z1902⟩,⟨(R u120 Z2924 120),(R Z7825 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4124 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z5443,Z974,Z974⟩,⟨Z1954,(R Z6784 u16 16),Z1954,Z1954⟩,(R u121 Z2955 121)⟩,⟨⟨Z270,(R Z4424 u96 96),Z270,Z270⟩,⟨(R u71 Z1171 71),(R Z5641 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6892 u10 10),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4756 u84 84),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1478,Z6046,Z1478,Z1478⟩,⟨(R u107 Z2444 107),Z7179,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3533⟩,⟨⟨(R u7 Z725 7),(R (R Z5115 u84 84) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,(R Z6534 u28 28),Z1757,Z1757⟩,⟨Z2668,(R Z7525 u28 28),Z2668,Z2668⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4170 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u117 Z1056 117),Z5498,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),(R Z6804 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z316 7),Z4482,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5688,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6957 u116 116),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3359⟩,⟨⟨(R u107 Z532 107),Z4815,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1557,(R (R Z6110 u10 10) u16 16),Z1557,Z1557⟩,⟨Z2495,(R (R Z7255 u28 28) u116 116),Z2495,Z2495⟩,Z3593⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5165 u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1814,Z6626,Z1814,Z1814⟩,⟨(R u117 Z2764 117),(R Z7630 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),Z5535,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2024,Z6826,Z2024,Z2024⟩,(R u108 Z3116 108)⟩,⟨⟨(R u71 Z333 71),Z4548,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5821,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2326,(R (R Z7070 u10 10) u16 16),Z2326,Z2326⟩,Z3433⟩,⟨⟨Z583,Z4847,Z583,Z583⟩,⟨(R Z1601 u96 96),Z6202,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2573,(R (R Z7297 u16 16) u28 28),Z2573,Z2573⟩,Z3642⟩,⟨⟨(R u65 Z856 65),Z5220,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1855 108),(R Z6735 u10 10),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7749 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,Z3866⟩⟩,⟨⟨⟨Z189,(R Z4372 u96 96),Z189,Z189⟩,⟨(R u7 Z1132 7),(R Z5590 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2078,Z6858,Z2078,Z2078⟩,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4676,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,⟨Z2405,(R (R Z7126 u10 10) u116 116),Z2405,Z2405⟩,Z3495⟩,⟨⟨Z641,(R Z5065 u84 84),Z641,Z641⟩,⟨(R u65 Z1694 65),(R Z6363 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R (R Z7472 u16 16) u116 116),Z2623,Z2623⟩,Z3696⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5296,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R Z6762 u116 116),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7834,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R Z3978 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26555 ok26555)
