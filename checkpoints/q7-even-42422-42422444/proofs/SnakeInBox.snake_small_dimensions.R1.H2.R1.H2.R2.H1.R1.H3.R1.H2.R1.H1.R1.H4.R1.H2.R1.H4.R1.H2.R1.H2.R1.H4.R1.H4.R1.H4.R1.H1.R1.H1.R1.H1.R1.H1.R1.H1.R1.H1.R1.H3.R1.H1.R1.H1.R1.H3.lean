import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20358 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 828739306377019400) (lf 286739) (lf 286739)) (node (lf 20669939748) (lf 118753161936928) (lf 20669939748) (lf 20669939748)) (lf 15504007363) (lf 3539325)) (node (node (lf 9731940489) (lf 1044936277747367944) (lf 9731940489) (lf 9731940489)) (node (lf 55530505183301) (lf 909828290939273254) (lf 55530505183301) (lf 55530505183301)) (lf 892973) (lf 123156845821996)) (node (node (lf 86321998758028) (lf 7969849200743446724620) (lf 86321998758028) (lf 86321998758028)) (node (lf 5436465227) (lf 104458302816318) (lf 5436465227) (lf 5436465227)) (lf 140753864851644) (lf 1785946)) (node (node (lf 7046733833) (lf 8781623037976501747732) (lf 7046733833) (lf 7046733833)) (lf 123709622493385) (lf 3195205) (lf 1103509462121775126))) (node (node (node (lf 10000343173) (lf 828744803935240200) (lf 10000343173) (lf 10000343173)) (node (lf 16644571321) (lf 7969741127546529169444) (lf 16644571321) (lf 16644571321)) (lf 1099008066820260004) (lf 7822338307344378200092)) (node (node (lf 945840594210685075) (lf 8781587002582412951560) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 57729796874311) (lf 8560226090190170095654) (lf 57729796874311) (lf 57729796874311)) (lf 974931) (lf 8265060189303468556360)) (node (node (lf 14966579355) (lf 855765297221861396) (lf 14966579355) (lf 14966579355)) (node (lf 101553310987325458780586000) (lf 999913472794427460) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3514795) (lf 9150612004428334268512)) (node (node (lf 11068532859376786292772) (lf 855785094336987158) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 122610245066907) (lf 3342673) (lf 1103509463061299236))) (node (node (node (lf 9887797121270329483268) (lf 6125057697579801018376) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1581247) (lf 101166076166180) (lf 1581247) (lf 1581247)) (lf 1108016365787996386) (lf 8265123215508996046876)) (node (node (lf 10604437650) (lf 666609715228344332) (lf 10604437650) (lf 10604437650)) (node (lf 128107668971721) (lf 96761721421872) (lf 128107668971721) (lf 128107668971721)) (lf 2023543) (lf 8043735291414593568844)) (node (node (lf 15235063971) (lf 828753600833699860) (lf 15235063971) (lf 15235063971)) (lf 6107603027) (lf 3408153) (lf 134699301781512)) (node (node (lf 8707709976289488437388) (lf 738675003700281370) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6241755165) (lf 3440993) (lf 1103512762401538096))) (node (node (node (lf 1433745) (lf 8560036922513145774088) (lf 1433745) (lf 1433745)) (node (lf 141300197695665) (lf 972867685371658276) (lf 141300197695665) (lf 141300197695665)) (lf 136904835916005) (lf 8043699245025388494892)) (node (node (lf 10671595675) (lf 76970511826956) (lf 10671595675) (lf 10671595675)) (node (lf 119860593524939) (lf 118759604551748) (lf 119860593524939) (lf 119860593524939)) (lf 141303956185273) (lf 119860995244116)) (node (node (lf 125355869642884) (lf 972878684514615316) (lf 125355869642884) (lf 125355869642884)) (lf 12544200349672429731860) (lf 3457325) (lf 1103472078591655956)) (node (node (lf 11745452199) (lf 792724797103849504) (lf 11745452199) (lf 11745452199)) (lf 53332287299617) (lf 3252619) (lf 134706147213380)))) (node (node (node (node (lf 1597573) (lf 666607513789169672) (lf 1597573) (lf 1597573)) (node (lf 12819308711) (lf 127550328717344) (lf 12819308711) (lf 12819308711)) (lf 57731139018789) (lf 3441023)) (node (node (lf 14026940553) (lf 936823494653018120) (lf 14026940553) (lf 14026940553)) (node (lf 97926090784102505085681668) (lf 1044936279760633894) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15906676941) (lf 136350985551916)) (node (node (lf 103364630315148) (lf 6493929535256949604372) (lf 103364630315148) (lf 103364630315148)) (node (lf 5302214727) (lf 936853181466984510) (lf 5302214727) (lf 5302214727)) (lf 210014640521278) (lf 136354475212896)) (node (node (lf 1333122667527831560) (lf 101165136347158) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 1117015867454554312) (lf 3211591) (lf 16443179040))) (node (node (node (lf 11074183301) (lf 693629111553441800) (lf 11074183301) (lf 11074183301)) (node (lf 12752224410) (lf 828755800930730020) (lf 12752224410) (lf 12752224410)) (lf 61029942616103) (lf 112160655638556)) (node (node (lf 696341) (lf 8560289124092278980616) (lf 696341) (lf 696341)) (node (lf 57729259986953) (lf 855785096081817648) (lf 57729259986953) (lf 57729259986953)) (lf 679987) (lf 8412670170690432434248)) (node (node (lf 6509830175) (lf 972858889278324756) (lf 6509830175) (lf 6509830175)) (node (lf 123709085573325) (lf 972891874627551302) (lf 123709085573325) (lf 123709085573325)) (lf 3244301) (lf 136354743648356)) (node (node (lf 130304007577771) (lf 999900282413105174) (lf 130304007577771) (lf 130304007577771)) (lf 122060489244826) (lf 3473749) (lf 134701315047462))) (node (node (node (lf 112711552868493) (lf 738665110377365512) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953575583) (lf 999900283352629284) (lf 12953575583) (lf 12953575583)) (lf 1108016365787996326) (lf 8412724189696705167388)) (node (node (lf 2214780937) (lf 7969660049559096819724) (lf 2214780937) (lf 2214780937)) (node (lf 127557846040777) (lf 8560226095687728234544) (lf 127557846040777) (lf 127557846040777)) (lf 16712130791) (lf 119860458373196)) (node (node (lf 1017906985415508131) (lf 6494019607249497178132) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 14295916691) (lf 3293467) (lf 1103512759717183496)) (node (node (lf 4228259887) (lf 1044919782924877850) (lf 4228259887) (lf 4228259887)) (lf 12913153249393756454942) (lf 3391845) (lf 134704671424600))) (node (node (node (lf 1695919) (lf 792708305771692040) (lf 1695919) (lf 1695919)) (node (lf 1153027620231151792) (lf 8781650068370359042084) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 136355080093924) (lf 9150503889449974857772)) (node (node (lf 14698127515) (lf 8560027917512914272268) (lf 14698127515) (lf 14698127515)) (node (lf 44535388921925) (lf 114361557975110) (lf 44535388921925) (lf 44535388921925)) (lf 9445854497302812360888) (lf 136353669906516)) (node (node (lf 11745419427) (lf 855765297758978068) (lf 11745419427) (lf 11745419427)) (lf 1098997070630109332) (lf 3391797) (lf 134700107071508)) (node (node (lf 16040452263) (lf 999895880608120864) (lf 16040452263) (lf 16040452263)) (lf 141302345441489) (lf 3449251) (lf 134706147213382)))) (node (node (node (node (lf 106663500726404) (lf 828743704423596040) (lf 106663500726404) (lf 106663500726404)) (node (lf 12819161239) (lf 1071971067906097184) (lf 12819161239) (lf 12819161239)) (lf 13134550210374361710628) (lf 7822194192156302082076)) (node (node (lf 3422724115) (lf 936823494653034504) (lf 3422724115) (lf 3422724115)) (node (lf 1468229558850879559) (lf 7674701309857208188966) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 1957999) (lf 1572928)) (node (node (lf 4228128799) (lf 8559964871516177481748) (lf 4228128799) (lf 4228128799)) (node (lf 14027448523) (lf 8560226103384309628990) (lf 14027448523) (lf 14027448523)) (lf 17248821441) (lf 2031736)) (node (node (lf 11611234467) (lf 7010501420816051503126) (lf 11611234467) (lf 11611234467)) (lf 136354476007624) (lf 3342663) (lf 134705744511008))) (node (node (node (lf 9664798852) (lf 747672307484590088) (lf 9664798852) (lf 9664798852)) (node (lf 1581245) (lf 792723698934480932) (lf 1581245) (lf 1581245)) (lf 108203214782563847118798886) (lf 8265096193911231774748)) (node (node (lf 85771907383428) (lf 5682263784414951669772) (lf 85771907383428) (lf 85771907383428)) (node (lf 57730333745221) (lf 972878686393663536) (lf 57730333745221) (lf 57730333745221)) (lf 2007251) (lf 136352864600136)) (node (node (lf 53330676293661) (lf 6493992585651732906004) (lf 53330676293661) (lf 53330676293661)) (node (lf 123709085556881) (lf 1044957166320730182) (lf 123709085556881) (lf 123709085556881)) (lf 3211535) (lf 134699301470216)) (node (node (lf 97318390243469) (lf 7674701301061115166742) (lf 97318390243469) (lf 97318390243469)) (lf 6241869909) (lf 3391835) (lf 1103478677137915946))) (node (node (node (lf 112711552966797) (lf 8560027915313891016712) (lf 112711552966797) (lf 112711552966797)) (node (lf 35738356162593) (lf 855774093852000292) (lf 35738356162593) (lf 35738356162593)) (lf 57731273498697) (lf 9150611967044938924060)) (node (node (lf 5972959253) (lf 828744804203675660) (lf 5972959253) (lf 5972959253)) (node (lf 1044953874766045320) (lf 104465953243198) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1693419988264484952) (lf 8265123241897275113548)) (node (node (lf 827429) (lf 7453277320681902964756) (lf 827429) (lf 827429)) (lf 1744981) (lf 3260711) (lf 1103478675124649996)) (node (node (lf 7449468971) (lf 936849887898239002) (lf 7449468971) (lf 7449468971)) (lf 123160269373598) (lf 3539301) (lf 1103496270666399806))) (node (node (node (lf 3288473613) (lf 8560081958509419560968) (lf 3288473613) (lf 3288473613)) (node (lf 4765294659) (lf 7010555472807673069606) (lf 4765294659) (lf 4765294659)) (lf 7449698347) (lf 8486457131592242069548)) (node (node (lf 981871590655615122) (lf 7010555458514021908492) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 51132727140421) (lf 936859785516154954) (lf 51132727140421) (lf 51132727140421)) (lf 893021) (lf 123159530176596)) (node (node (lf 3288653861) (lf 936830091722784788) (lf 3288653861) (lf 3288653861)) (lf 66526963769429) (lf 3522869) (lf 134700240994326)) (node (node (lf 11215908654132681342992) (lf 114361557975072) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 140752589668560) (lf 3187075) (lf 1103512764549021776)))) (node (node (node (node (lf 2483134469) (lf 675614713043927048) (lf 2483134469) (lf 2483134469)) (node (lf 135252682408086) (lf 828753601907441700) (lf 135252682408086) (lf 135252682408086)) (lf 130307766132901) (lf 94568469331996)) (node (node (lf 14161191059) (lf 7674755336560062316552) (lf 14161191059) (lf 14161191059)) (node (lf 48933166964805) (lf 91264163282982) (lf 48933166964805) (lf 48933166964805)) (lf 16040706222) (lf 125357211287616)) (node (node (lf 6375596059) (lf 8559982885914686996500) (lf 6375596059) (lf 6375596059)) (node (lf 16040714443) (lf 118753161953348) (lf 16040714443) (lf 16040714443)) (lf 3195139) (lf 125358956118106)) (node (node (lf 26941055131685) (lf 7010510428015306260502) (lf 26941055131685) (lf 26941055131685)) (lf 12765570287955625000986) (lf 3342667) (lf 1103486373316771876))) (node (node (node (lf 1155085) (lf 74771488571400) (lf 1155085) (lf 1155085)) (node (lf 12953559197) (lf 8191147092427720228900) (lf 12953559197) (lf 12953559197)) (lf 131407277777063) (lf 119857237147676)) (node (node (lf 116558702747780) (lf 6272559594774731063308) (lf 116558702747780) (lf 116558702747780)) (node (lf 48933703852041) (lf 855780690921766960) (lf 48933703852041) (lf 48933703852041)) (lf 135256306630866) (lf 9150611991234194735176)) (node (node (lf 2885984291) (lf 738671707447132180) (lf 2885984291) (lf 2885984291)) (node (lf 1008921229322190992) (lf 8560289163674697580624) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326223) (lf 1103478674856214536)) (node (node (lf 8707709976289488486564) (lf 8191291199919214952470) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510321741) (lf 3277151) (lf 134701986136112))) (node (node (node (lf 918828892453707908) (lf 747672309497905160) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106115691421881) (lf 8560145024297365651492) (lf 106115691421881) (lf 106115691421881)) (lf 66527500738633) (lf 105564659515436)) (node (node (lf 1261056275651919880) (lf 693631313126834188) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 120410416455883) (lf 1044939579503476798) (lf 120410416455883) (lf 120410416455883)) (lf 141303956300009) (lf 125358016593996)) (node (node (lf 94569074278532) (lf 101165002424340) (lf 94569074278532) (lf 94569074278532)) (lf 51133264076821) (lf 3522857) (lf 1103509461450686476)) (node (node (lf 11879702699) (lf 101166075904032) (lf 11879702699) (lf 11879702699)) (lf 1843297) (lf 3457387) (lf 134704133701700))) (node (node (node (lf 5435957257) (lf 909828288926007304) (lf 5435957257) (lf 5435957257)) (node (lf 15235375299) (lf 8560081975002093977638) (lf 15235375299) (lf 15235375299)) (lf 1630362445313294378) (lf 136350985551916)) (node (node (lf 15944730714125) (lf 909828289194442764) (lf 15944730714125) (lf 15944730714125)) (node (lf 114362968260748) (lf 1044953873154637912) (lf 114362968260748) (lf 114362968260748)) (lf 2105533) (lf 136353669906516)) (node (node (lf 7046832167) (lf 8191291198819703324692) (lf 7046832167) (lf 7046832167)) (lf 8120901717) (lf 3408193) (lf 134700241289238)) (node (node (lf 97318457409680) (lf 972881979022753824) (lf 97318457409680) (lf 97318457409680)) (lf 843875) (lf 3416479) (lf 1103512766159634536))))) (node (node (node (node (node (lf 1161964990027153412) (lf 7674476113383164837896) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 20669939732) (lf 127550328700960) (lf 20669939732) (lf 20669939732)) (lf 15504007331) (lf 3359103)) (node (node (lf 11879456909) (lf 1071957875511640072) (lf 11879456909) (lf 11879456909)) (node (lf 55531042054213) (lf 936849888703545382) (lf 55531042054213) (lf 55531042054213)) (lf 7315693645) (lf 125355869110316)) (node (node (lf 103364630364308) (lf 8560145011103226118156) (lf 103364630364308) (lf 103364630364308)) (node (lf 5436465223) (lf 936853181466968126) (lf 5436465223) (lf 5436465223)) (lf 7449862207) (lf 136354072559706)) (node (node (lf 7046832137) (lf 8560289130689348747284) (lf 7046832137) (lf 7046832137)) (lf 136904298930389) (lf 3227973) (lf 134701180551200))) (node (node (node (lf 11074084997) (lf 7674521149379438624776) (lf 11074084997) (lf 11074084997)) (node (lf 12819341467) (lf 8191102056431446442020) (lf 12819341467) (lf 12819341467)) (lf 1099008067021611172) (lf 112160655638556)) (node (node (lf 1220629) (lf 8191327221019652587528) (lf 1220629) (lf 1220629)) (node (lf 44535120453641) (lf 8191327237512327004198) (lf 44535120453641) (lf 44535120453641)) (lf 974899) (lf 112163608428616)) (node (node (lf 12819095703) (lf 81368424120340) (lf 12819095703) (lf 12819095703)) (node (lf 12396576851988690042896) (lf 1044949469739221060) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3383707) (lf 126458870415456)) (node (node (lf 11068532857727317475340) (lf 101165136642070) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 122610245001371) (lf 3375445) (lf 1103512761596231716))) (node (node (node (lf 9887797121271134814221) (lf 6493992579054663139336) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 12953575599) (lf 909828290805055524) (lf 12953575599) (lf 12953575599)) (lf 9076870068535266394278) (lf 8412697168098940895260)) (node (node (lf 2214780949) (lf 666609715362562060) (lf 2214780949) (lf 2214780949)) (node (lf 119311039013001) (lf 972874282441408560) (lf 119311039013001) (lf 119311039013001)) (lf 991351) (lf 8265096220299510841420)) (node (node (lf 11476983971) (lf 7010510426915794632724) (lf 11476983971) (lf 11476983971)) (lf 5704933395) (lf 3490073) (lf 1103496267042521096)) (node (node (lf 1433647) (lf 101165404782618) (lf 1433647) (lf 1433647)) (lf 1826911) (lf 3490145) (lf 16443179076))) (node (node (node (lf 1695889) (lf 8781397851398063046664) (lf 1695889) (lf 1695889)) (node (lf 869299194305118384) (lf 7969930278730879074340) (lf 869299194305118384) (lf 869299194305118384)) (lf 128108608659657) (lf 8265060173910305767468)) (node (node (lf 120407194837147) (lf 1044912086343483404) (lf 120407194837147) (lf 120407194837147)) (node (lf 119860459299010) (lf 122058139484228) (lf 119860459299010) (lf 119860459299010)) (lf 141303956054201) (lf 123159530176596)) (node (node (lf 1368103) (lf 1044936278552674324) (lf 1368103) (lf 1368103)) (lf 12544200348022960848916) (lf 3244337) (lf 1103473178103300116)) (node (node (lf 12819226795) (lf 101166210138144) (lf 12819226795) (lf 12819226795)) (lf 12986944728738600517712) (lf 3375481) (lf 134704133701702)))) (node (node (node (node (lf 1335443) (lf 6051198663690790535176) (lf 1335443) (lf 1335443)) (node (lf 12819308695) (lf 936859778536783904) (lf 12819308695) (lf 12819308695)) (lf 59930162274341) (lf 3506559)) (node (node (lf 14027202705) (lf 972852292208853000) (lf 14027202705) (lf 14027202705)) (node (lf 97926681079912863791333380) (lf 1071957877524906022) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676909) (lf 8412616123096857378880)) (node (node (lf 1302559) (lf 828744804740546580) (lf 1302559) (lf 1302559)) (node (lf 6375989323) (lf 972881979022819390) (lf 6375989323) (lf 6375989323)) (lf 210014103650366) (lf 1867876)) (node (node (lf 1400875) (lf 972859988789952534) (lf 1400875) (lf 1400875)) (lf 123159866671304) (lf 3227975) (lf 134704133701664))) (node (node (node (lf 738671712145571973) (lf 828747002958528520) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 104466222497946) (lf 8560054952304818077732) (lf 104466222497946) (lf 104466222497946)) (lf 57731273252903) (lf 9150503880653881835548)) (node (node (lf 5704491029) (lf 8781650052977196253192) (lf 5704491029) (lf 5704491029)) (node (lf 48933703852101) (lf 101166881472560) (lf 48933703852101) (lf 48933703852101)) (lf 1666396739890462770) (lf 116561655005256)) (node (node (lf 53330676293663) (lf 1044916484389994516) (lf 53330676293663) (lf 53330676293663)) (node (lf 123709085573321) (lf 999913472794427462) (lf 123709085573321) (lf 123709085573321)) (lf 3293453) (lf 136354877866086)) (node (node (lf 95119232770189) (lf 1044936278686892054) (lf 95119232770189) (lf 95119232770189)) (lf 122060489179290) (lf 3490133) (lf 1103496269055787046))) (node (node (node (lf 95118293049477) (lf 7674584199774221926408) (lf 95118293049477) (lf 95118293049477)) (node (lf 1564847) (lf 1044936279626416164) (lf 1564847) (lf 1564847)) (lf 1108016365720846502) (lf 123155772080156)) (node (node (lf 5972959255) (lf 8191020978444014092300) (lf 5972959255) (lf 5972959255)) (node (lf 118761216090248) (lf 8191327243009885143088) (lf 118761216090248) (lf 118761216090248)) (lf 2040055) (lf 123158993305676)) (node (node (lf 1351717) (lf 7674611227969055965204) (lf 1351717) (lf 1351717)) (lf 14698569923) (lf 3326235) (lf 1103463281961631756)) (node (node (lf 7449485359) (lf 828753601236353050) (lf 7449485359) (lf 7449485359)) (lf 123710025195727) (lf 3424613) (lf 134705745166440))) (node (node (node (lf 113261375897744) (lf 792708305905909768) (lf 113261375897744) (lf 113261375897744)) (node (lf 1153027620231119024) (lf 8781695104366632828964) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108541542600) (lf 116559775957036)) (node (node (lf 10671579283) (lf 828753600296828940) (lf 10671579283) (lf 10671579283)) (node (lf 44535388921869) (lf 118759604551750) (lf 44535388921869) (lf 44535388921869)) (lf 9445854497302812229816) (lf 8265123246295321624660)) (node (node (lf 15503515811) (lf 7674701299961603538964) (lf 15503515811) (lf 15503515811)) (lf 134154714497172) (lf 3424565) (lf 1103496267847827476)) (node (node (lf 16040583343) (lf 104465953177632) (lf 16040583343) (lf 16040583343)) (lf 1153045214564909264) (lf 3473785) (lf 1103500669920936016)))) (node (node (node (node (lf 1089541) (lf 7674512142180183867400) (lf 1089541) (lf 1089541)) (node (lf 16577257623) (lf 1044957166320730144) (lf 16577257623) (lf 16577257623)) (lf 13134568224772871192612) (lf 94568469331996)) (node (node (lf 1812127763) (lf 972852292208869384) (lf 1812127763) (lf 1812127763)) (node (lf 1468229558850871362) (lf 7969849215037097885734) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 909415) (lf 119859653066816)) (node (node (lf 6375612447) (lf 828747003763834900) (lf 6375612447) (lf 6375612447)) (node (lf 14966989007) (lf 8560262132181328658494) (lf 14966989007) (lf 14966989007)) (lf 141303889002688) (lf 8412724223781565628506)) (node (node (lf 11745452195) (lf 7969732112650693017622) (lf 11745452195) (lf 11745452195)) (lf 1794139) (lf 3408201) (lf 1103473179177041956))) (node (node (node (lf 109960827576452) (lf 792708304429383688) (lf 109960827576452) (lf 109960827576452)) (node (lf 1548461) (lf 792723699068698660) (lf 1548461) (lf 1548461)) (lf 131407277777123) (lf 8412670146501176623132)) (node (node (lf 116558702747794) (lf 666609712812425228) (lf 116558702747794) (lf 116558702747794)) (node (lf 48933166948361) (lf 1044936280431722544) (lf 48933166948361) (lf 48933166948361)) (lf 2023651) (lf 8412724213885960978504)) (node (node (lf 6510092321) (lf 828752501322055700) (lf 6510092321) (lf 6510092321)) (node (lf 123709085524113) (lf 8191327260602071187536) (lf 123709085524113) (lf 123709085524113)) (lf 3244303) (lf 1103472077786349576)) (node (node (lf 103915460010125) (lf 7969849206241004863510) (lf 103915460010125) (lf 103915460010125)) (lf 6241869901) (lf 3440987) (lf 134702523875376))) (node (node (node (lf 774704907479523460) (lf 8781388844198808289288) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 175926223028272) (lf 7674701308757696561188) (lf 175926223028272) (lf 175926223028272)) (lf 7047274597) (lf 126454307012636)) (node (node (lf 5972860937) (lf 7010438364923710062604) (lf 5972860937) (lf 5972860937)) (node (lf 1663051) (lf 936853188446388286) (lf 1663051) (lf 1663051)) (lf 206716307161192) (lf 119860458373196)) (node (node (lf 6778363941) (lf 7674638249566820237332) (lf 6778363941) (lf 6778363941)) (lf 48933972369477) (lf 3309863) (lf 134702523580428)) (node (node (lf 4228243495) (lf 8560145018799807512602) (lf 4228243495) (lf 4228243495)) (lf 1008928926708908190) (lf 3408231) (lf 1103500668712976446))) (node (node (node (lf 5435957261) (lf 855785093397463048) (lf 5435957261) (lf 5435957261)) (node (lf 5033730115) (lf 792724798580326438) (lf 5033730115) (lf 5033730115)) (lf 1630363545496207434) (lf 116559775957036)) (node (node (lf 1286173) (lf 8560081960708442816524) (lf 1286173) (lf 1286173)) (node (lf 44535388872717) (lf 972891881070067792) (lf 44535388872717) (lf 44535388872717)) (lf 25502253148) (lf 125358553464916)) (node (node (lf 2617548809) (lf 936830091722801172) (lf 2617548809) (lf 2617548809)) (lf 6510288981) (lf 3277119) (lf 1103472078725873686)) (node (node (lf 106114751783085) (lf 122058139484192) (lf 106114751783085) (lf 106114751783085)) (lf 140752589619408) (lf 3219847) (lf 1103503968992739416)))) (node (node (node (node (lf 4630618117) (lf 6051207670890045292552) (lf 4630618117) (lf 4630618117)) (node (lf 135252279607446) (lf 7010510435711887654948) (lf 135252279607446) (lf 135252279607446)) (lf 1099008067021611234) (lf 7822284264148849655836)) (node (node (lf 10403111059) (lf 7969930263337716285448) (lf 10403111059) (lf 10403111059)) (node (lf 57729259987013) (lf 972868784883269670) (lf 57729259987013) (lf 57729259987013)) (lf 131407076245678) (lf 126456722931776)) (node (node (lf 4228112407) (lf 738671705165398036) (lf 4228112407) (lf 4228112407)) (node (lf 16040845519) (lf 122052099489860) (lf 16040845519) (lf 16040845519)) (lf 3227907) (lf 126458467762266)) (node (node (lf 26941055131661) (lf 7674593214670058078230) (lf 26941055131661) (lf 26941055131661)) (lf 12765570287955624935450) (lf 3178833) (lf 134701180813348))) (node (node (node (lf 42334217805837) (lf 936823494652723208) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992669) (lf 8560081973902582349860) (lf 12684992669) (lf 12684992669)) (lf 135805324288167) (lf 123155772080156)) (node (node (lf 1237015) (lf 6493920523659648335884) (lf 1237015) (lf 1237015)) (node (lf 57729796874249) (lf 7674701315354766327856) (lf 57729796874249) (lf 57729796874249)) (lf 2040053) (lf 126457259802696)) (node (node (lf 2886000675) (lf 7674584206371291693076) (lf 2886000675) (lf 2886000675)) (node (lf 1008921229322158224) (lf 8781695136252470034526) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3227927) (lf 134702523547656)) (node (node (lf 8707655931444491223180) (lf 8781587010278994346006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510321693) (lf 3318163) (lf 1103496269726875696))) (node (node (node (lf 253969) (lf 747672309632122888) (lf 253969) (lf 253969)) (node (lf 106115691389105) (lf 90164651655204) (lf 106115691389105) (lf 106115691389105)) (lf 8121032805) (lf 109962706092076)) (node (node (lf 1261056276323008520) (lf 8559982881516640485388) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 120410282221763) (lf 12348604484) (lf 120410282221763) (lf 120410282221763)) (lf 136905775456441) (lf 9150611993433217990732)) (node (node (lf 125355869642914) (lf 101165002440724) (lf 125355869642914) (lf 125355869642914)) (lf 48933972254741) (lf 3244331) (lf 1103512759985618956)) (node (node (lf 11879702695) (lf 909817289648668704) (lf 11879702695) (lf 11879702695)) (lf 53332690018385) (lf 3285391) (lf 134704670638148))) (node (node (node (lf 3288604689) (lf 936849886690279432) (lf 3288604689) (lf 3288604689)) (node (lf 55530505150531) (lf 855785095410728998) (lf 55530505150531) (lf 55530505150531)) (lf 1941613) (lf 8412697176895033917484)) (node (node (lf 18143888187405) (lf 936849886958714892) (lf 18143888187405) (lf 18143888187405)) (node (lf 129756131049612) (lf 1071975470918910040) (lf 129756131049612) (lf 129756131049612)) (lf 2007277) (lf 123159932829786)) (node (node (lf 7046750217) (lf 8560226080294565445652) (lf 7046750217) (lf 7046750217)) (lf 66526963769417) (lf 3522881) (lf 134700241305622)) (node (node (lf 105564995960976) (lf 1044939574134423584) (lf 105564995960976) (lf 105564995960976)) (lf 15504023779) (lf 3441021) (lf 5460866824533992112136))))) (node (node (node (node (node (lf 1204357) (lf 5534689829625983565832) (lf 1204357) (lf 1204357)) (node (lf 169328146415636) (lf 114354578571296) (lf 169328146415636) (lf 169328146415636)) (lf 1035953273856082082) (lf 3383707)) (node (node (lf 14026940557) (lf 8560145008904202862600) (lf 14026940557) (lf 14026940557)) (node (lf 55531042086981) (lf 972878685722574886) (lf 55531042086981) (lf 55531042086981)) (lf 7315693613) (lf 9150611975841031946284)) (node (node (lf 103364630364300) (lf 675621310113693716) (lf 103364630364300) (lf 103364630364300)) (node (lf 6376005711) (lf 972881979022803006) (lf 6376005711) (lf 6376005711)) (lf 210014640652382) (lf 125359358771296)) (node (node (lf 1333091880531165192) (lf 738672804677025814) (lf 1333091880531165192) (lf 1333091880531165192)) (lf 136903762026697) (lf 3342661) (lf 134701314785312))) (node (node (node (lf 10000375941) (lf 7969669054559328321544) (lf 10000375941) (lf 10000375941)) (node (lf 12819194011) (lf 8560036937906308562980) (lf 12819194011) (lf 12819194011)) (lf 1892455) (lf 8043699236229295472668)) (node (node (lf 5704425491) (lf 8560262102494514708488) (lf 5704425491) (lf 5704425491)) (node (lf 57730333745223) (lf 8781695105466144456742) (lf 57730333745223) (lf 57730333745223)) (lf 811091) (lf 116561655005256)) (node (node (lf 14966579351) (lf 81368558338068) (lf 14966579351) (lf 14966579351)) (node (lf 12396644407632502259728) (lf 1044953867785797700) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3178765) (lf 136354475212896)) (node (node (lf 97318390292645) (lf 101165136658454) (lf 97318390292645) (lf 97318390292645)) (lf 120410684874907) (lf 3391829) (lf 1103478676869480486))) (node (node (node (lf 95118293082253) (lf 828752500516749320) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953575583) (lf 936849888569327652) (lf 12953575583) (lf 12953575583)) (lf 1071984270166999206) (lf 119857237147676)) (node (node (lf 1543675913) (lf 7453151215494289850380) (lf 1543675913) (lf 1543675913)) (node (lf 128107132035209) (lf 972874282441424944) (lf 128107132035209) (lf 128107132035209)) (lf 8121147495) (lf 8486457149184428113996)) (node (node (lf 15235080355) (lf 7674593213570546450452) (lf 15235080355) (lf 15235080355)) (lf 14698586323) (lf 3195163) (lf 1103500665089097736)) (node (node (lf 3288719403) (lf 84666959003674) (lf 3288719403) (lf 3288719403)) (lf 6510338139) (lf 3514795) (lf 16443179078))) (node (node (node (lf 1433759) (lf 7674611221371986198536) (lf 1433759) (lf 1433759)) (node (lf 9445602264933595545776) (lf 8560226089090658467876) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 136904835915977) (lf 8412634126500250615852)) (node (node (lf 10537361555) (lf 6493992581253686394892) (lf 10537361555) (lf 10537361555)) (node (lf 119860593516738) (lf 127555697705028) (lf 119860593516738) (lf 119860593516738)) (lf 136904835801273) (lf 125358553464916)) (node (node (lf 6912532515) (lf 1071957876316946452) (lf 6912532515) (lf 6912532515)) (lf 119311307530389) (lf 3309873) (lf 1103478675661520916)) (node (node (lf 16040452267) (lf 936842186350477344) (lf 16040452267) (lf 16040452267)) (lf 12986944728738600517664) (lf 3408249) (lf 134704670638150)))) (node (node (node (node (lf 1597587) (lf 6124985639985762959368) (lf 1597587) (lf 1597587)) (node (lf 12416508055) (lf 972891874627551264) (lf 12416508055) (lf 12416508055)) (lf 13134568226422340206660) (lf 3539327)) (node (node (lf 936845489248239752) (lf 999873890375729160) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1468216364308684866) (lf 855775193229410342) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 15906480301) (lf 112163071557696)) (node (node (lf 2214846491) (lf 7010438369321756573716) (lf 2214846491) (lf 2214846491)) (node (lf 6375989319) (lf 1044939574134489150) (lf 6375989319) (lf 6375989319)) (lf 17249018081) (lf 136354743648356)) (node (node (lf 1342097980676988962) (lf 1044917583901622294) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 136354476007636) (lf 3260743) (lf 134704670638112))) (node (node (node (lf 1122313) (lf 7674539163777948139528) (lf 1122313) (lf 1122313)) (node (lf 12617859226) (lf 828759099465662500) (lf 12617859226) (lf 12617859226)) (lf 61029808136231) (lf 116558702215196)) (node (node (lf 117108525670547) (lf 8781695088973470040072) (lf 117108525670547) (lf 117108525670547)) (node (lf 57729796874309) (lf 101166881488944) (lf 57729796874309) (lf 57729796874309)) (lf 2023669) (lf 123158724870216)) (node (node (lf 4362346525) (lf 6125057704176870785044) (lf 4362346525) (lf 4362346525)) (node (lf 123709085556937) (lf 1044949469739221062) (lf 123709085556937) (lf 123709085556937)) (lf 3326221) (lf 1103458883646619656)) (node (node (lf 130303739125925) (lf 855766397136388118) (lf 130303739125925) (lf 130303739125925)) (lf 120410617757850) (lf 3539285) (lf 1103509463195516966))) (node (node (node (lf 112710479093893) (lf 7969732104954111623176) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564831) (lf 1071957877390688292) (lf 1564831) (lf 1564831)) (lf 1908841) (lf 9150593952646429409308)) (node (node (lf 5972877321) (lf 8559955859918876213260) (lf 5972877321) (lf 5972877321)) (node (lf 127557309112456) (lf 8781623053369664536624) (lf 127557309112456) (lf 127557309112456)) (lf 2023655) (lf 1671244)) (node (node (lf 368677) (lf 828759098391920660) (lf 368677) (lf 368677)) (lf 14698569875) (lf 3490077) (lf 1103464381473275916)) (node (node (lf 3154468903) (lf 101165405077530) (lf 3154468903) (lf 3154468903)) (lf 123160269373646) (lf 3457381) (lf 134702925643838))) (node (node (node (lf 1187857) (lf 7674638242969750470664) (lf 1187857) (lf 1187857)) (node (lf 1153027620096901296) (lf 828755801064947750) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 136355080093896) (lf 8043735273822407524396)) (node (node (lf 14698143899) (lf 7010510422517748121612) (lf 14698143899) (lf 14698143899)) (node (lf 51132458688581) (lf 122058139484230) (lf 51132458688581) (lf 51132458688581)) (lf 9187586568371679461560) (lf 119860995244116)) (node (node (lf 15503581351) (lf 7969849205141493235732) (lf 15503581351) (lf 15503581351)) (lf 134154915848340) (lf 3473717) (lf 1103500665894404116)) (node (node (lf 1450033) (lf 12348588064) (lf 1450033) (lf 1450033)) (lf 123709958062288) (lf 3506553) (lf 1103503968455868496)))) (node (node (node (node (lf 4630585349) (lf 7969660047360073564168) (lf 4630585349) (lf 4630585349)) (node (lf 104465954029718) (lf 1071978764487606304) (lf 104465954029718) (lf 104465954029718)) (lf 13134568226422339960868) (lf 8043555121041219354652)) (node (node (lf 10134659219) (lf 999873890375745544) (lf 10134659219) (lf 10134659219)) (node (lf 1646665) (lf 8191210143922015158310) (lf 1646665) (lf 1646665)) (lf 16040902862) (lf 8412724209487914467392)) (node (node (lf 2080595991) (lf 693635711039127572) (lf 2080595991) (lf 2080595991)) (node (lf 16040730831) (lf 8560289153779092930622) (lf 16040730831) (lf 16040730831)) (lf 3162371) (lf 123159932829786)) (node (node (lf 95669055742114) (lf 8191093041535610290198) (lf 95669055742114) (lf 95669055742114)) (lf 52232909840411) (lf 3162443) (lf 1103478676735262756))) (node (node (node (lf 13422895236) (lf 101164196823048) (lf 13422895236) (lf 13422895236)) (node (lf 1548445) (lf 7674638258362913259556) (lf 1548445) (lf 1548445)) (lf 128108608643239) (lf 116558702215196)) (node (node (lf 116558232961156) (lf 6051198665889813790732) (lf 116558232961156) (lf 116558232961156)) (node (lf 57729259970569) (lf 1071957878195994672) (lf 57729259970569) (lf 57729259970569)) (lf 2023635) (lf 8486529204579442917448)) (node (node (lf 1335331) (lf 7010501419716539875348) (lf 1335331) (lf 1335331)) (node (lf 1008921229322191048) (lf 8560262142076933308496) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3260687) (lf 1103473177297993736)) (node (node (lf 130303739076749) (lf 8560145016600784257046) (lf 130303739076749) (lf 130303739076749)) (lf 6241869853) (lf 3473755) (lf 1103486374122078256))) (node (node (node (lf 918820095555379332) (lf 6494001586253917896712) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 175926223028256) (lf 7969849213937586257956) (lf 175926223028256) (lf 175926223028256)) (lf 66527500755017) (lf 136349911810076)) (node (node (lf 5972959241) (lf 828747003226963980) (lf 5972959241) (lf 5972959241)) (node (lf 6107537483) (lf 972881985465417790) (lf 6107537483) (lf 6107537483)) (lf 206716307161176) (lf 123158993305676)) (node (node (lf 125905692565667) (lf 8781442893991406600212) (lf 125905692565667) (lf 125905692565667)) (lf 46734814781461) (lf 3408169) (lf 1103486371706159116)) (node (node (lf 7449468967) (lf 747687700647411744) (lf 7449468967) (lf 7449468967)) (lf 123160269275294) (lf 3359083) (lf 16442245188))) (node (node (node (lf 2214731785) (lf 101164197117960) (lf 2214731785) (lf 2214731785)) (node (lf 5033746499) (lf 7674638259462424887334) (lf 5033746499) (lf 5033746499)) (lf 1630363545496207402) (lf 125355869110316)) (node (node (lf 18143888236565) (lf 855785093665898508) (lf 18143888236565) (lf 18143888236565)) (node (lf 114912724082829) (lf 999913478834339920) (lf 114912724082829) (lf 114912724082829)) (lf 2105589) (lf 9150611997831264501844)) (node (node (lf 7046750245) (lf 7674755343157132083220) (lf 7046750245) (lf 7046750245)) (lf 66526426865737) (lf 3309887) (lf 1103478675795738646)) (node (node (lf 106114751766673) (lf 127555697704992) (lf 106114751766673) (lf 106114751766673)) (lf 6913040483) (lf 3375485) (lf 1103509466550960216)))) (node (node (node (node (lf 4630814725) (lf 6124994647185017716744) (lf 4630814725) (lf 4630814725)) (node (lf 135252682260630) (lf 747687702794911780) (lf 135252682260630) (lf 135252682260630)) (lf 9003074085041039229092) (lf 8412580074508629049372)) (node (node (lf 14161207443) (lf 8191291192222633558024) (lf 14161207443) (lf 14161207443)) (node (lf 40136939708425) (lf 972868784883286054) (lf 40136939708425) (lf 40136939708425)) (lf 131407076245678) (lf 136352327729216)) (node (node (lf 6375596055) (lf 792714901499150356) (lf 6375596055) (lf 6375596055)) (node (lf 1712209) (lf 127550328717380) (lf 1712209) (lf 1712209)) (lf 3318163) (lf 136354072559706)) (node (node (lf 24741897609229) (lf 7010555464011580047382) (lf 24741897609229) (lf 24741897609229)) (lf 12765561280206010400794) (lf 3211601) (lf 134701180829732))) (node (node (node (lf 9887652997286160605188) (lf 972852292208558088) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1564735) (lf 8781442902787499622436) (lf 1564735) (lf 1564735)) (lf 131407143526567) (lf 125354795368476)) (node (node (lf 152834129715218) (lf 828743704692031500) (lf 152834129715218) (lf 152834129715218)) (node (lf 57730333745161) (lf 7969849220534656024624) (lf 57730333745161) (lf 57730333745161)) (lf 2007269) (lf 136352864600136)) (node (node (lf 11208532131) (lf 7969732111551181389844) (lf 11208532131) (lf 11208532131)) (lf 1008921229187940496) (lf 3277079) (lf 1103486371437723656)) (node (node (lf 8707709976289488486540) (lf 8560289131788860375062) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 6241820749) (lf 3375457) (lf 1103500667773452336))) (node (node (node (lf 1216014783430770704) (lf 7674593206973476683784) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 141300197744825) (lf 972867685371641892) (lf 141300197744825) (lf 141300197744825)) (lf 7047258185) (lf 7822338316140471222316)) (node (node (lf 1269787) (lf 101164465258508) (lf 1269787) (lf 1269787)) (node (lf 981897982156300482) (lf 111063023042628) (lf 981897982156300482) (lf 981897982156300482)) (lf 136905775325369) (lf 126457528238156)) (node (node (lf 1026915284114751620) (lf 909828289731313684) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 51132995510293) (lf 3309867) (lf 1103464382010146836)) (node (node (lf 12819243183) (lf 972867685371379744) (lf 12819243183) (lf 12819243183)) (lf 53332690018337) (lf 3482023) (lf 134705073340484))) (node (node (node (lf 5436088337) (lf 972878683709308936) (lf 5436088337) (lf 5436088337)) (node (lf 55531042021443) (lf 101166210383910) (lf 55531042021443) (lf 55531042021443)) (lf 893029) (lf 119858310889516)) (node (node (lf 10478164982626875818004) (lf 999900281742016524) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 129756332400780) (lf 1071978769453793374) (lf 129756332400780) (lf 129756332400780)) (lf 2007229) (lf 125358956118106)) (node (node (lf 3288637449) (lf 8781587009179482718228) (lf 3288637449) (lf 3288637449)) (lf 8120967257) (lf 3547567) (lf 1103496267982045206)) (node (node (lf 105564995944592) (lf 4698177568) (lf 105564995944592) (lf 105564995944592)) (lf 15369789635) (lf 3473789) (lf 5682227753418909384712))))) (node (node (node (node (node (lf 1335429) (lf 5682263782215928414216) (lf 1335429) (lf 1335429)) (node (lf 20669825044) (lf 118753161953312) (lf 20669825044) (lf 20669825044)) (lf 1876069) (lf 3408255)) (node (node (lf 11879456905) (lf 74771488866312) (lf 11879456905) (lf 11879456905)) (node (lf 55531042021381) (lf 999900283486847014) (lf 55531042021381) (lf 55531042021381)) (lf 7315497005) (lf 126455380754476)) (node (node (lf 846763051944411276) (lf 6051207677487115059220) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 7449747535) (lf 1044939574134472766) (lf 7449747535) (lf 7449747535)) (lf 210014640652350) (lf 1835104)) (node (node (lf 1333122666856742920) (lf 792716001010778134) (lf 1333122666856742920) (lf 1333122666856742920)) (lf 136904298930377) (lf 3162439) (lf 134701985955872))) (node (node (node (lf 11074117765) (lf 8559964864919107715080) (lf 11074117765) (lf 11074117765)) (node (lf 12752224426) (lf 8781397866791225835556) (lf 12752224426) (lf 12752224426)) (lf 61029942616135) (lf 8265060165114212745244)) (node (node (lf 237589) (lf 8781623031379431981064) (lf 237589) (lf 237589)) (node (lf 48933166964745) (lf 8560081977201117233194) (lf 48933166964745) (lf 48933166964745)) (lf 811059) (lf 8265096218100487585864)) (node (node (lf 14966841503) (lf 936830091722489876) (lf 14966841503) (lf 14966841503)) (node (lf 114912858317001) (lf 1044957166320730180) (lf 114912858317001) (lf 114912858317001)) (lf 3195149) (lf 126459138850916)) (node (node (lf 97318390292621) (lf 936849887629803542) (lf 97318390292621) (lf 97318390292621)) (lf 122060489244874) (lf 3424597) (lf 134701315031078))) (node (node (node (lf 112710479126669) (lf 738665110243147784) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953575599) (lf 972878685588357156) (lf 12953575599) (lf 12953575599)) (lf 1108013067185963174) (lf 9150566931048665137180)) (node (node (lf 5972877333) (lf 7674512144379207122956) (lf 5972877333) (lf 5972877333)) (node (lf 128107668906121) (lf 1044931877553094704) (lf 128107668906121) (lf 128107668906121)) (lf 974951) (lf 116561923440716)) (node (node (lf 15235113123) (lf 7969741118750436147220) (lf 15235113123) (lf 15235113123)) (lf 14295916739) (lf 3277083) (lf 1103509461182251016)) (node (node (lf 3288719399) (lf 84667093221402) (lf 3288719399) (lf 3288719399)) (lf 6510338079) (lf 3375461) (lf 134704134553680))) (node (node (node (lf 1695903) (lf 828759097586614280) (lf 1695903) (lf 1695903)) (node (lf 1153027620231151800) (lf 8191327236412815376420) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 136904835899593) (lf 112161729380396)) (node (node (lf 120407060603027) (lf 7010501415318493364236) (lf 120407060603027) (lf 120407060603027)) (node (lf 1679437) (lf 111063023042630) (lf 1679437) (lf 1679437)) (lf 9445854497302812360920) (lf 1736788)) (node (node (lf 1324114368627269666) (lf 855765297624760340) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 134154915848402) (lf 3375413) (lf 134702523645972)) (node (node (lf 12819226791) (lf 855780690384781344) (lf 12819226791) (lf 12819226791)) (lf 123710025179345) (lf 3424633) (lf 134705744511046)))) (node (node (node (node (lf 1597603) (lf 6493920521460625080328) (lf 1597603) (lf 1597603)) (node (lf 16577405079) (lf 1044949469739221024) (lf 16577405079) (lf 16577405079)) (lf 13134568226422340206628) (lf 7527046286976412385308)) (node (node (lf 1204243) (lf 1044909887320522760) (lf 1204243) (lf 1204243)) (node (lf 12027736546106405347394) (lf 855775193363628070) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 130307430383788) (lf 116561118134336)) (node (node (lf 2214846487) (lf 7969669061156398088212) (lf 2214846487) (lf 2214846487)) (node (lf 7449731143) (lf 7969930293024530235454) (lf 7449731143) (lf 7449731143)) (lf 17249018049) (lf 1884262)) (node (node (lf 11745468587) (lf 828752501456273430) (lf 11745468587) (lf 11745468587)) (lf 136354006204616) (lf 3293511) (lf 134705073340448))) (node (node (node (lf 598025) (lf 738665108095631368) (lf 598025) (lf 598025)) (node (lf 12752076954) (lf 7010555471708161441828) (lf 12752076954) (lf 12752076954)) (lf 108203214782563847118798918) (lf 8043735265026314502172)) (node (node (lf 117108525670533) (lf 5534689831825006821388) (lf 117108525670533) (lf 117108525670533)) (node (lf 44535120437257) (lf 936849889374634032) (lf 44535120437257) (lf 44535120437257)) (lf 2007267) (lf 1638472)) (node (node (lf 6509830173) (lf 6272631656766815633428) (lf 6509830173) (lf 6509830173)) (node (lf 114912724066449) (lf 1044953867785797702) (lf 114912724066449) (lf 114912724066449)) (lf 3162383) (lf 1103463281693196296)) (node (node (lf 103915460059277) (lf 855766397270605846) (lf 103915460059277) (lf 103915460059277)) (lf 6510321755) (lf 3359067) (lf 1103512761730449446))) (node (node (node (lf 112711552835717) (lf 8191093033839028895752) (lf 112711552835717) (lf 112711552835717)) (node (lf 1581121) (lf 855774093717782564) (lf 1581121) (lf 1581121)) (lf 66527500755045) (lf 125354795368476)) (node (node (lf 2214764553) (lf 8781316788803793485836) (lf 2214764553) (lf 2214764553)) (node (lf 127557845983368) (lf 104465953226814) (lf 127557845983368) (lf 127557845983368)) (lf 2039929) (lf 136353133035596)) (node (node (lf 6778363941) (lf 7010555462912068419604) (lf 6778363941) (lf 6778363941)) (lf 981901281160872082) (lf 3227943) (lf 1103473177566429196)) (node (node (lf 4228243499) (lf 101165405093914) (lf 4228243499) (lf 4228243499)) (lf 1008928926708908190) (lf 3506533) (lf 134702925660222))) (node (node (node (lf 2214731789) (lf 7969786148149640167432) (lf 2214731789) (lf 2214731789)) (node (lf 1597507) (lf 828759099599880230) (lf 1597507) (lf 1597507)) (lf 136355080077512) (lf 8412670155297269645356)) (node (node (lf 14698111123) (lf 8560054939110678544396) (lf 14698111123) (lf 14698111123)) (node (lf 42336231399437) (lf 127555697705030) (lf 42336231399437) (lf 42336231399437)) (lf 9445854496202495295672) (lf 8412724220483030745172)) (node (node (lf 126455515504802) (lf 8560145015501272629268) (lf 126455515504802) (lf 126455515504802)) (lf 1777753) (lf 3506485) (lf 1103509461987557396)) (node (node (lf 4362477613) (lf 12348604448) (lf 4362477613) (lf 4362477613)) (lf 140752589668568) (lf 3539321) (lf 1103509466014089296)))) (node (node (node (node (lf 1409392645) (lf 8559955857719852957704) (lf 1409392645) (lf 1409392645)) (node (lf 135252682408102) (lf 6494001601647080685604) (lf 135252682408102) (lf 135252682408102)) (lf 128108474425509) (lf 8412490002516081475612)) (node (node (lf 10403094675) (lf 1044909887320539144) (lf 10403094675) (lf 10403094675)) (node (lf 44535120453701) (lf 8560145025396877279270) (lf 44535120453701) (lf 44535120453701)) (lf 16040902830) (lf 123158187999296)) (node (node (lf 4228112411) (lf 693635711173345300) (lf 4228112411) (lf 4228112411)) (node (lf 14966972619) (lf 114354578571332) (lf 14966972619) (lf 14966972619)) (lf 3187075) (lf 9150593986731289870426)) (node (node (lf 1417261) (lf 828753600967917590) (lf 1417261) (lf 1417261)) (lf 12765570287955625001034) (lf 3195211) (lf 134702523777060))) (node (node (node (lf 13422952585) (lf 74771354353672) (lf 13422952585) (lf 13422952585)) (node (lf 12953559213) (lf 7969786163542802956324) (lf 12953559213) (lf 12953559213)) (lf 135805726957799) (lf 9150539909450900865052)) (node (node (lf 954848892909928580) (lf 6124985642184786214924) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57730333810761) (lf 855780690787549232) (lf 57730333810761) (lf 57730333810761)) (lf 1859795) (lf 125357748158536)) (node (node (lf 2617548835) (lf 738671707312914452) (lf 2617548835) (lf 2617548835)) (node (lf 941365585509941392) (lf 8781623070961850581072) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293455) (lf 1103475376321282056)) (node (node (lf 6936768500368374268044) (lf 936831191234428950) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6510321749) (lf 3490139) (lf 134701986119728))) (node (node (node (lf 918828891648401540) (lf 828753600028393480) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 175926222913568) (lf 8191210142822503530532) (lf 175926222913568) (lf 175926222913568)) (lf 8121032807) (lf 8412580083304722071596)) (node (node (lf 1261056276323024916) (lf 693631312992616460) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12175256455500821782594) (lf 999903583229689918) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 206716307046488) (lf 9150593979034708475980)) (node (node (lf 125905692565637) (lf 855785094202769428) (lf 125905692565637) (lf 125905692565637)) (lf 51133264076869) (lf 3457321) (lf 134699570216972)) (node (node (lf 7449600047) (lf 792723697592205344) (lf 7449600047) (lf 7449600047)) (lf 122610177917086) (lf 3391851) (lf 134703730999364))) (node (node (node (lf 3288473609) (lf 101164197134344) (lf 3288473609) (lf 3288473609)) (node (lf 14161633475) (lf 7969786164642314584102) (lf 14161633475) (lf 14161633475)) (lf 1630363545496010794) (lf 1409068)) (node (node (lf 18143888236557) (lf 101164465553420) (lf 18143888236557) (lf 18143888236557)) (node (lf 129756332400842) (lf 1044949475108126800) (lf 129756332400842) (lf 129756332400842)) (lf 2105581) (lf 126458065109076)) (node (node (lf 3288653833) (lf 7969930269934786052116) (lf 3288653833) (lf 3288653833)) (lf 5973385289) (lf 3350935) (lf 134702523662358)) (node (node (lf 105564995961004) (lf 104458168549408) (lf 105564995961004) (lf 105564995961004)) (lf 827491) (lf 3391869) (lf 1103512765085892696)))) (node (node (node (node (lf 9463472261) (lf 6493929528659879837704) (lf 9463472261) (lf 9463472261)) (node (lf 16711688377) (lf 7674593222366639472676) (lf 16711688377) (lf 16711688377)) (lf 1099005867797004452) (lf 105563585773596)) (node (node (lf 14161240211) (lf 8560226073697495678984) (lf 14161240211) (lf 14161240211)) (node (lf 48933703852103) (lf 7969930279830390702118) (lf 48933703852103) (lf 48933703852103)) (lf 974947) (lf 7822338331533634011208)) (node (node (lf 10671579287) (lf 101165002129428) (lf 10671579287) (lf 10671579287)) (node (lf 53331750395977) (lf 972891874627551300) (lf 53331750395977) (lf 53331750395977)) (lf 3350935) (lf 125359358771296)) (node (node (lf 26941055082509) (lf 7969786155846221561878) (lf 26941055082509) (lf 26941055082509)) (lf 122610245066955) (lf 3244369) (lf 1103500666968145956))) (node (node (node (lf 9887797112474236461060) (lf 1044909887320227848) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1432179870104141854) (lf 855785095276511268) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 135805726941351) (lf 1277980)) (node (node (lf 10671546515) (lf 7010429357724455305228) (lf 10671546515) (lf 10671546515)) (node (lf 99135754527527676485861384) (lf 8560145030894435418160) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2007253) (lf 116561923440716)) (node (node (lf 11476967587) (lf 6494001592850987663380) (lf 11476967587) (lf 11476967587)) (lf 1728595) (lf 3293463) (lf 134699301765128)) (node (node (lf 8707709974640019669132) (lf 8781650060673777647638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6241820701) (lf 3408225) (lf 1103509463866605616))) (node (node (node (lf 1302673) (lf 7969741112153366380552) (lf 1302673) (lf 1302673)) (node (lf 106115557171377) (lf 1044925280483311652) (lf 106115557171377) (lf 106115557171377)) (lf 8121032777) (lf 112161729380396)) (node (node (lf 1270064574955216914) (lf 76970377609228) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 113263389532354) (lf 114361557975108) (lf 113263389532354) (lf 113263389532354)) (lf 141303956185305) (lf 136353133035596)) (node (node (lf 125355399856260) (lf 936849887495585812) (lf 125355399856260) (lf 125355399856260)) (lf 12544200349672429731908) (lf 3440941) (lf 134700106776596)) (node (node (lf 16040468655) (lf 999889283538255904) (lf 16040468655) (lf 16040468655)) (lf 53332689952801) (lf 3359091) (lf 134705744511044))) (node (node (node (lf 5436219409) (lf 999900281473581064) (lf 5436219409) (lf 5436219409)) (node (lf 46734412161093) (lf 101166210400294) (lf 46734412161093) (lf 46734412161093)) (lf 893005) (lf 8412724198492798189612)) (node (node (lf 86322065875085) (lf 1044936278015803404) (lf 86322065875085) (lf 86322065875085)) (node (lf 1695823) (lf 1071984267011932264) (lf 1695823) (lf 1695823)) (lf 1941693) (lf 126458467762266)) (node (node (lf 7046832165) (lf 8560262109091584475156) (lf 7046832165) (lf 7046832165)) (lf 8120901705) (lf 3178821) (lf 1103500666028621846)) (node (node (lf 417811) (lf 114354578554912) (lf 417811) (lf 417811)) (lf 15369789603) (lf 3506557) (lf 630578716770140168))))))
set_option maxRecDepth 524288 in
private def p20358 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12dc20d4c5d847a08a22a6c54d0bf5316e07483a898b30f141cd45bb897a16ea62bc0af06d531561ff83fd0021314e1a283a698a308cc2804c478762311a627cbbd09a1313609f819498972ef426a4c4987ee11e2623c341073931160028158988700a40af4c418a4e162261fc29316e602f261ec4bd02bd15ce0e482510ae530ee61d8ac505662b0261dc29d054e2b0a61cc48d05f50e861d08b40986f018c0308498986b01cc00d82f3008130ce034833698630b0c01b4c2f811607e21e7c393079d30b618983d498570c4c161833a9853022c0fd4c278bb6309600580b09847097c2804c21800a00c260fc1df03f13076122806a98370f841904bfd86362fd25fbc2f3007d06d6272846e836706d40d9850084bb09742804bf583d6126a5f5cb8502b12f8e0118030975b10ac0ddc271051d06de0dd84ff036d2e8e2cd832096f713cc2bd825496cb04642ca4605812a2eec0604601812a03022ffc4e508d917f60378bac8bf30c245fb45f780f22ff22f9c30517c50a4e18582928be300a45bd45e1810e2e8a2eec30317e9176e01481588bb312ec5b245c58bf217da001c5e1000516562f88bea8a2b17c428a457d8be216522bdc57d0af515c62be85708ab315f42ac45c38b8a170a2dbc5c50b6d16ae2e285aa8a9b17142a645d58bba17622e6c5dd0b9912ae30284aa8b4318142ea45778aee16822c2c5770b0916e62ed85b88a3317cc28c45818be61602279c60109e517ee2ff84f28bef17dc27945df8bfa13ca28dc5fb09e512ae2ef84aa8007146c00145198a32000a28ac515000508fe08b81cf047d17b626485ec89df12ec2774b6989762da220ec4bd0839139e25d84e6883712f420d4423897a108a20fc4bd083d108625e842086db12fc1b64369897e0da21b5c4bf06d513a625d84e889db12ec27644eb897613aa5b0c02316c12d9e0448b668b77122428045618bba15822bac48d05ed09ae2dd857484c709ac27c82628b3315dc2cc4c19837e305e04181fa982b05445a74c1383b607e2608c13d02bd303e02f806307ad30360118b7e9817079424e4535804600ca02ec53500b9154600f85509813022c603c31300d52eae00380308a5f2eac020451780ba145c2974bf78a3e2fda2a2c5450b1130160458c028b2f17cc2cb4c0383b201aa600c08317ff076c0354bfd855e0c825fdc06300d207e25fcc06303f52fde180827517eb0a8c1474bf3863212625f8c1e5093114e629c805c97df017c03281f897db0f7c5ae457380ba14d42ed8573047d2fae297805c97d308f410e4be7805202c25f2c42509392f8e1ef832497c3077410b455d8b7615725efc09517bb0304091821697b702545eb4bd987be0c145ae4bd7824a03022c1c5e10b052f5609f81bc97a709a411045918aee16425d5cbab00b906ae01381ab17a304fc0ac45318a6201725aec05d064a2d742974bcf84b608725d9c02917652f362678220979301945e44bcb83de095a5e4c05f03f52f1e0108b7e9783020c5e04bc58b4215dc296452b8aba16ec2954bc383b607ea5e0c1b103f12efe2698bbd89e617942fc85f68aaf17742ab4bbb80be1592290c34106f20ec429045e98986134a2d8c5f90b61179e2f485e68a6f14dc02e45a58bf216925dcc31509312ede18a806a975302045d44bb583d612625d9c13d02b12ec602f8ba096fb008c5be454f8bc2153a29dc05d0a7602f2293c5f30a4d148e2918508975f148c5c94ba5881e12ac5d285c6975b043407b805d007e2eae29785f10a492ea600f80528a3f164402e851f0a7114ce299805c974f017414785330b1717842c5429384ea0a4a5b3c02316cd159601080308a7714ec2f085328a3b14742b245478bb6151a2a2c5f30a89161e2f885868aa30204018453d8a7a176c2a84ba58c0a177a2a9c51d0aa52e8e00f80308baf181c0b0c5f90bad056e0ad800702c12e860128052973f079c5cec13d02dd2e6e004800f02b1180e26385070a47180c29185f58bea13ca1b3c4bf06cd05160a284b88bdb12ec1c2846509cd14861b085ab09aa14842f64b99897e14025cbc3bb025e0f925cac04705f92e4e26185088ad317e42b445178a2e166c1914b91899612ec287821f09d52dbe09982548b7f16942fc85be8ad7080c2798b6f0ad5169e2f485a68a8714842a145a38b4616be30285ae971f101425c4b8d8bd215aa202c00b001a10125c5c04702092e260f081948b83122417b433d8bce17a42e04335866a018c19e4b87897a0d9a5c2c13f04592e0e114822d027e2e060f1819496ff021c0184b7d858e00d2277c50d09dd2dee058800b02bd2de6119822c96ef017c03183ce96eb08dc2804b738b1a2dc62ed853c8b9713cc2e58b6f8bd217ea0a0c14109712db618b82e496d702641a74b69899213b25b3c2c500652d961c384ee96c712ec2774b61810e00ca5afc3210b0e2d762f8859a87a3077c24d43cd87a2019c1e64b5b89e6094c2fb85f90af12d6646980cb12012d5e11d850096ab08e42804b5387660b5423f8b51872e13cc2d786050be911de23f82d508ed2d3e269840f169b17942e4c5f90b9106860d084f30ac217742fe4b4b896212342804b4987660b541ce4b47875e0e62195c32b066601aa5a2c4c3088e112c226849109a6141c2f18b438c0a180a5a0c09f01e12cfe38383710dcd2cf61a383490021) (ReplayFast.packedGroup 6 0x89a2e5c3f708fa172c2074dab86220d9c1a3834505c936a6188833a9b4f018c1724da589be0b041c84da3988e13526d0cb3d06cd367e05680109b3b0b9418882fc9b3704bc30e4d99812e02c26cbccf508453656058836a9b27003400480b48407028c1014d91865e01aa6c7c4bb0a1a1402290c0a90a41312623e8c489b1b12a41004d8b84f20b926c4c5ab0b9d0e762da839c9ad735ac3044d878432361608f809b01e1360e26a8d818bca34fe2b485a51a7d35fe2548360999f08f406e8cce9af711841fd8d7a9a2311846884d7d89ca20d26bdc4c9088135e65c682069aef00c41654c47889217922d1c341072d0d7e1a08c470b460d7a6bac031059935ce03f8516982b116c60a4d718012057a19ec33d09ad35be09f84209adb055c2104d6b8bce17a26b4c65501561be26b3cb8d040535960a582069ac717142f285e88fe7112c234413182621a723c7c7f307b60f843c74d3f86c2341e254820299f3130c6254bbd977a135a3f9c78d07be1fca01ec07b007914ae038852a987f047461f45f980f217e2662c31d1a7d010600c804099230aa467c4b2f9a0e2cba08cc119198932261878c90889f113c6444bf780e62fda62cc3af18b135860e7818c8be701f42f942d786020b5a69cc1211a71345e00b8d16990b11f46424ccd81363332609c0871825015604280548bb314342ec4d37886a34da1d0c1210741015e6ab80571abf001c0048d5d832a01a416f4d5b81d20eaa6acc0e90459355e0308063032a003c16f4d558146081a6a9c0e91a79353e27b8d4e9aa30e0c2754d4f86ce12d42754d4d870231aa6a5c187174a17242aa4d49801600140af4d478632302a660c13b1981351601480b69a830ec46a04d4388fe11f436c4d41877e0ef43124d3f85462c72643c4cd07f6110235cc08703f51ad635c8c870d6934f61a283a88a5f01cc183852e9a37100c00842d784e60ba416b4b8982862e2250eca1d02ee346a69dc01d055a10241454d39862e0e8c1e94617829a054430b44978426051425c82790021125624a8069092d34de25984af096e051469ac1db02dd2d760e4807f16b934ce15582f3003601cc1818271199616242c585810b3e0a241b983209a6309c41818c350a52162c1464d2f810e335201ec0fb007934b614b889c9a570ec41a0835e9a530ea41724d2798460882692c3a301e1348e0ac84209a4312fc25d83889a3f0fa4280403d833e00f258ecb1d055e0ad45964b1d962e0aec58e4d1d856a1f5268dc1731465345e07d8d169a3304ec28c4d1780de00fa68ac41b1a2712dc1b54041833e0102688c3fb0835343e2f584d6984709846114d0d8ae2081a684cd0910ee0acc56d4d09854e3422685c2a50562221a684c29910e92cbe5978b19057a2c72597c2b3056a2cba683c29d05520a9c5924d0585462c7a681c29f05322222680c8970532223a67fc74105321cfa67ec25f185133ee074822899f30a8467c4ca18762328267cc29b111133de1fb847d081d338e1fd841c90c3338c4304cf588de11b41fd8420889315a41034445889212cc2224cf3854e2bba4e3c9a3019227b2470c29d15bd236646c89c701f2238246cc0fb01ea2362678c4c30a0933be246805105f920a625a821c900f09d416b47ff8ad208023fec7fd10121fec07b88068ffb1ff43ff80f910511ff607d80f50ff933b6151829710e933ae675887699c308d46704ceb85460abc56d4caf8996087c6574ce985460a844544ce785462bb2539c48b0a01287650e817d14e533960b8817310dd262665182009043030c410490b93120324067890a9313247c062898898e303244f945bd98e216f2306c2530af61832671c17110e131ce11d8c7299c303a40814cdf8ad2080a66ec17702e628b266dc48b084533661fd844699af05dc5564cd5858e00da669c4b7029133460ca8ccf846608a2666c11f0181332e1388299051932fe1b380b4803f007c65f4cc980c6018424e4cc7846a1402662c39501bd14ae0e2852a8127045404980bc998709e425c4cc1839a059a65fc081006516d62ea85b4997b030410e4c75846231d2319c0a7015218ca65dc2310a012dd62888b749973008401a4cb7899611ac2734cb5870a0d9a206c3f7081916b625084a30b5932ce27b8268995b0fec6564397875e0f141cb4cb190ae29f414e8a7e995f143c2744cad88c6106a63fcc7f07c932ae19683f2995316ac1af4913923e244c07b88bc994f0e041b34ca5881e328e2e6856c99430d041b04c9f816a041a64ec0a3020d16b61b082030ae216b264dc433097132661e2839898cf319c1af4c9783c2050c0b74c9583b62e72301c4810926180a634c14709710156634823b00a9324e02f83388a2b04dc28a4c91885a0a42647c30b0b2932362638506991707640fc4c8988b21aea643c455089e1ada5a6cb4d09a532161fb841292ab0bac17488c092a325444aa84711291320e1ca82d68a57066c2954c81805202d2295c03d0a56063263fc5c30bf5078e0f1806a98fb100463dc4cd097131e61878427051d31de23a81fd847a062c11341f783fa01840fb4c758482089a639c051021131c65a18504974b0fd420740b987ea2e92059c0b9000a02ca637cc5f06cd31b61e582de98d70d141b34c69810a015a633c5ab0bf531961e283af07c9318e1a2836a98c3177c2ea847898bf)) (q (ReplayFast.packedGroup 6 0x2ebe2658b81001e38225a9cddb0e4528f611a84891c1e2fac21046d7892a28f2301c06307a906360c687108b870c5c16f45a3877a1b520c6c235031a03a46b782030b460f0c3018663047a170c32f855b175d198e11a8cfa8c07374c36a83bd0cc603a411a8c5d175d170e1b883b71c0a360a2d1c0e91ab20eaa2adc3b90d8d06366b7818d0e3a080c361855b0682180c2e185fb0b6e1b3c16a85a28c071b5c3268b528ab7080c374418d9ade180c63b41398272000c2ad818c98ef1bec63b82030d860dc469c8cf898ef080c3764b4986f23742301cd6f1c32180c10186c3169131861fd841e9693197c1b883410bf616ac2db8361014637b406e8c988c07080c36186630bf616dc1a082350d960b545a480dd045a062c63084a7046a38142b543f98c06124c1fc8c769c3338646e982030dd60b5411a822a9c33080c3634e178266095a6e9c2030de11b0e6e986c28dd711fc240865c8d871b0c1dc83af0d811b0e36183b30dd5319e2508c668d4f12f41fd8c7a8d3f1a7c1dc86a69c2b13cc2b882010946312a64cc3411931198e23f84810cc5384e24086729c23106c21183ff02b101362448009009a35e2707c3ff1701383605a8dec9b8b08246f74d6f846a35bc0748dc50dfe12241ea831305b20bda1afc3b106bd382e00580b49c13002c1a783d29bc30f143804d6f8912348c1cb8513091235e40268c751ade064c6f04d23801e00241fe8d229c0f0e441b34dfb862e0f526f8c36709ee317a6f6c2350205378611a801101ca2e026cfc37f0d5936761ff81489af727741288a369af3367417d4c8d85f6021419d4bf383b20652101c23504060d146a980e90cd30eb418b86ff07a90f4e25e83ff09710b861fc849318ee3232101c2e104060f4c5f9866898df120433e4bf388f612f411a850117e602bc637842102b22e1407f82fb0cbf11fc240865e8cd3120434445c388fe120433443d38e021c1c17083c5075e08d42fd85c307a6316611582d50d990f8e23084ec87a708d424485c105f60c741f1836f06ce0db425b80ff1b85080e38382e1046a12f4267820308f6140428983d318b234e623f86d298b311ec62c82fa87a711ec1e942038e0e1c041e283af046a13cc2fa8baf0ae216bc1014c59809a122462c43d3846a0f1426183d30bca178c2b485b116861424101c23d040634e45a34203867e12a41014d3981ba08a2306c60d0a0d32761208cbc98df12dc1ff83fd1b3e0daa62ccdbb18ea03fc6b7836b03262cf25f9c36d06d6137c62f4b8389021a025a6c33f06cd0f4e26a84d306de113463742e1846a0b8418b8d3907a61bfe0938228898312246564397897a122466342e185a6354c38383970dfe130417083191af619f41e28667169a1a1a37fc3970e0e354c33e8d53046a12f41698c9d0a26140423d822a898308d425e84891af2140420d84df1b560d9c1b682fd01fe2e0a115c3af04550e5e2608706845717d42d785df0baa0f1462c839701ba129425084790a46062c11544c18902354c16984c1171a08f41258bf31af6378438744c1993a120411a84bd05a6144c280848905c20b8c034800f04ee09e40ca8c7d0972089c260823d1bda378429183c50dfd37b625e85130a0212241dc83af0da5080e101836a9b9f05040ac4c9d98ea32741708dcf05c535e625b8dfa993b12246dd8c751ade018403482e504ee09e41b38ded08360b0419d4b8d899608d46f8455f9af2157a2b0c51b0bbe2e342b08205034600e464e4e058146040a701c5c50af2095a700cba9059937fe1fd844d083d35666ac80571b8b12246e24df18452089c07080e51be12e0e25b827717060b8c6fec489084136f663a82411b7937ee1b5848907fe09e45c082e5012e019c1888ded01e137e6108822e969f17a45a785e5094e1ffa4c4c4a3131137de5908b2b053a22726fac0a306de311c26b4df3878a1bf26f8cb8919791c5e2668403097119361e287088c8f191c38b83b50c99191e1d783bb0c8d37be5c482269bd712dc25a8dea9bdb0bf407f836a970308b45c082289bcf12a46f34deb82d6112a115c23d0455379e5c68de7040937a66258d678a36128c6b34c859b8e32126f3c0a306d5329665282069bcb092c1134609868a00a41b545b3878a16cc3048c591bc72e4c06e8c5c9bc3124c64f85d71919377e25d84cb097135be6b78194969b11fc6ef440d88fa2d342064ddf993e175c6ed4ca9881a32a42e74ddd8152368a6b7c3ff1add37562b88dd48c17182c6edc493098e14126ecc34118cd375e0a78b4e9bab128c1004dd387620ef41db86d09ba302a46c14dcf80d2003c0ca4dcd895a12bc2204dcb831631226e4cc750482132c10f8dbc9b8f328c1034dc5846a03a41d484b71b872e0c2104dc1899a086a6dfc23d0a450d7626a85e50b9215a4642835d040d36f65c482169abf35fc10246718cba19c423f8d5e9ab308d46ac4cc384ee330a686cd0d09e5357e2ef85d5193d35761b887048ccb11f43324c9f87f2124c23940579aba357c02b823501d2327a6ddc231048208a2332c48108fe19926aec00b001a35726dccdb91b7618841dc86309b770eec1e086c29b730ef41db83bf0c4d36de2e785d10ae216ac6db82049b0716b46c14db789520d8a6dac4b3083536ce0a88ba49b630c4416f4d079a0e0d8a6d7cb0f16160a5c5824dad849a) (q (ReplayFast.packedGroup 6 0xe41b78329008e015c2b083ed06ba130c22d847887db1c4401c836f0dd90ca601c83ed0652130c29143ed8e2200e4023850d171a0934125836f09a90f2e37483770d610d761bf865a86530de433541e386f21b9a02bcc6b07d900e602b80390ac20fdc19440578072015c1ae856103c6068c1b680a3098637a46d181530cfa0ecc33341e38072015c1ae804703c60f2c1f6c32d06ce0d1c1f984f705ee2db41f6435d80ae011c1c0856106ba00e223cc153169d0d761fb83cb06ba054c33b43cb88b21aba194c15106b9051e0c584788073015c295836d0cd2158401c8057028e028c0d182070ae213cc38e83b30d9d068e0238235068a03a45c0800f0d5900e602b852b06da011c02b85610cd2078c29580a30072038407f81a306ce0d1c6bc41a389ee0ca201cc235045a04140c5803903461a220f1c047046a03a46a98229045a2e2c37f83cb03c519a602382351b1e123c286852b0cd11bb602382351b1e123c2868669971a0934125866906530ca41f746ad9aa631b41d6447985a611e22d4c4930e5514ae023805707061c4226ac04d07e511ce5148a4d08e2290a228c01b0a550d7e1fb847286b311443954331800e02d4084405780ae158419886e706b2130c1af435982a63854261835886bf19f41d88c4a8663015c11a80e9045208b411e818b09a9063637683b30d8d051e0a9868880af16a43328331046a1be402b870306be1b3a02bc23501d208b45c4818b1702051c0078229047a1be4023805707860f2c16f83ad067e12d40c6849109261cac36f8443077a11343564b478ae236322d4c5a90e211bfe11a80e10dfd08ae11585f48cf308d40748c5c8b5316a433c83b10dcd19e633c87008d2713245a34679846a03a4114824b049a19a2194c3d706520fca2d4c0470ac219e437386930b521aba5a3c50d070e262623284e68d2714341c38caa8cf32e34125824d0e0219a611a804701d22e2c03582d90796356a198c235008e123c6c7404d86620ca40354047808e013438545b59aba1b921cdc4730b6a0e6a2d8c989081d011e28480468b5f100468d4047808e1a4a26ac4c309a9157e05d8be88733081c051836c86830d042f285e30b622d0c6f183988a470fdc23e8bae86bb0d7420744a18986128226ac4d50bca178c0b08b4318922e4c16983c30755011e0238509898611f4250c3f71829011e33483af0a46011c23e82350a3617d42d783c50942062c28480dd0cf22d1c0a9833f1bcd14262e28607046a08a411e85090abe19e2334c523008e1c741a28668975f116c6eb4523808e013439480470a461c92362c0e91b75148e0238679008e2ebc23e86c5076e17d42d7852301ba32643814523808e2ebc362847d076e08d4116818b045208f438183c50a46157e251855e975f011c37c4719978a0c82351c07f064515f62be852486bb1734687435986ba0d5c1ac8c848d27011c39245d7850a0a0c35145bd9bde085a023c0470e0d142e38a83b10de1011e6e48046831b11d42eb850a808f0134023818d0cca08d462c418d809a011c0c686930d920ee433285c50af22e3411e8b6e89430f141d78227045a08f406e852309422d1a023c04d0ac2011a2d3c373015215ae28d856b0b4e35fa2b0c48108fa1a0a1f2c5bd07c9011e02380dd031a15841d787008ac317d42d78de10e022d1c2508dbf1719157e0a98560808f01340238cfb008e37b40518235045208f40c6804d0e31011e11a8b81045a051c6ef847d009a063411a8ded1702003c005834f06ca011c25a8baf014608b40c58cb709ee35e401c855e975f37b40518235170208b40a38b890316002c0c684bb088e113462d80670182086c08284e10072140423d81a30cfa05445d7447587ee11d262dcbf10895011e6f6818d046a2e04007800b069e0d940518229047a08b40c5804d18b6011c19382f705f211ec01c855f0e3337cc68883af0e3134466b385228abf068c33b4047831a08d45c0800f045208b412680468347054c2af81a298b7003c00382e51b56018c6bb418d831a19a202bc0e900ae0eaa334c0e9046a19a462d46c581d21b1267dc4810d0532a61db8672831b0d140c64c77876e35ba5d7c3af0b951b1611a8d3917011b0e18c8cc305c917561938d90808f0b940f18047065e0be22d4c2831bb10d7e16a82851a560d7c2d480dd0baa372c11646ad850a32a22fdc103020a16de01280b487f30ddc356422b8b5e0e62101c0071c150636074823518ed01366ac83f919f61c1c0c6804d0cbe080c36185f50b4217ec2db85c50c0e08d45d780dd04560b8438d422b84560f1464c82d51bb61b12026c04d09120fe47084cfb831a13241fd8d1109ee13a45c68209088d31be1048226947b0fec338c48908350fe66ac83f88c1737ec1d643f98406182c361818d08c21c1c11a8cfb0cbe17ec2db83f91ba619c432e82d50cd9182e305823501d2383c2448dc28c1706342308707040608d451e80dd0c1528f60268a3c8c1738142788e1318de120464c83c50d0e16dc3054e059c0a0edc2fd85b707f30fe41db8c990cf90fe61db85f50b4217ec2db83f919321c6a702cd6f0ce6374e2fa85a107f21bda6b7c3af0dd9356611a80e91c1e080c0c68c771bbd33ee06e8cfa9a73001c0058e0c99f708d4707818d040608d45c08ddf0016003c1a74c77869a31765c080071c19) (ReplayFast.packedGroup 6 0x22dc6ec88ce9c73166c7188303064325541904e37916a38d60bf88ba980f0c3460388ca9c6701fc1924e31852e2302717c8af1c5b083445e4b67841222f25aec17902e205dc46688b50ff62d745b388c696bb10b4187807f0a2e23340bb87fb16fa23244598e27053e2d742cf4c078606301c4634e2b841622f21cfc39f069d341611a810896bb162c28fce2b051d145e0e5807f06060a840bc88bd116e082445988bf0222147c63c826f04ea2d7428b88c507be0b9c682451f917a22cc0bc88b7041222fc088807f03960c0c28f4e2b84e22302682c5c31195326e0ba8c0d116910de21b8c9a808b08ec02281089227244c682888a92270a5c14e889a91ab23544894905819a034c06a8904938f271c43a4e299c5225d417788c69c530bcc17488c4982312f46084e2786060f8414f83249adf12ec25f838c978b0ba46b747af897608843b344298f5e10a421587e88f5f1ebc21387a8922f2f1419148558976088439d485398622102428c17502f6214a420c85110aa245c420885110aa245c4214e2582de0872019c08900652156428817f030205d442a484182f22102711c239016538861518297111d387e04380369c3b22741548b2a9c3712646434c5f98be329a70cc38106d93846221899e96af06740cd8930963b12345ab4a17889a0aa458e491782f6060c0c08a1691b3236448b4e0f916a102446045458b160a3a149c2930a8a0462706c38506d9382e22d81511c13311c2f44d139a2637f2703c47f07821712250c4f10941270e11989c30322089a4e1c9c3002135b62458d6c9b4b0ffc0aa8dfc87d312f42458c5100a233bc6888dab07d2381c6bc8da51909381e028823301d20412377c4bd0ddd1ffe3a387ff0fdd3816606826c9ba712ec25f80a90df11ffe15187e68fdb1ffc253841080ef01e403b87ba8f172ffc221467f82a2053433f46ef8362056a100c4a7040118de0a684bd097e18da350c4bd097611ba31bc1510cdd11de23b836f09fa13d425d80c701a2034c31b837906fa1e243b887910e6208841058269181a021c3c180370d420b141f946a1897a12fc0a886ee8c6f034c06880a30c6e12ec35082210f1118de05486368d431a842a887308b0f0bd40428dd287bb0dbc3c783dd0f1515fe2c3857e87bb0f741f087ec8c6f12ec25f80a70c6d11de25d8711097a0e7622d870a87370e6c16a8477094a0e721cdc47f05aa0ecc1cd4dfb829e33da6f9c277073e0b925bcc4bf14f3085c10d812314860302512c19116f12186245841c90a328944308850944b28940bb817314752896512817d14f137be27f81049bdb08d41134de9827a310a23cc4c3090a11e24e2c0290162270e077822891ab27144e188d49bcf122421149c581f62352492cad1085629ea491c4b5042d237e088807d0a71235e286838309cd03e646b80f901ea237a46bc8d701f6271248bc9171185245648a80f71245245e49280f7122d235646e80f511a9270e07c89c2923324ac46680f71231267e6f3899e939303ec07c89c89bcf115c22d8726933f1ca4229872a93271174394481f903e0354064899e903f379c40f481b903603544c94de7819621ba40dc84d0196206a6f1c141188537660a1843902dd375e1c980f09ba70c4419b4dcb80be019c19b4dc987062e42636cc0318e924264848c6d101d370e06188bc9b7f0bcc68b8d3b0b0b16142964c31811230c26cfc02302be05646c8c48b0835363604482c50676007c19a831105f5360e28683f29aff0fec230841c9787021c5e140b5804202d269bc1df17f20f4260dcd37192a10825a7c29f183516c613c841e893f2d3c24f85b09aef02ac1df8d829adf0c0419144c5898a124c2824279896e0ea41d682790b8535ae286838709cd332e1868cca9acf0c0c6654c078112049c6034d5d861209d41464cad823a02f2484c0cf019224224c9c0c9132531c62458cac935326a4638887e9ab708d41144d59853a2c8a6a9c0c5018620fa69cc857085a21da695c4cd0439346e2458d13084131a6266844a807b07946348cd0802f005c01e4d1180a230e21afc47d06bd11d623e84749a1f14441f84071891a35b2020c071008131662458c588ae704442b94cfb83ea07cc0354cf18766146a019c021006533761c083ee995711fc36f4b8b965e222c5c588a4993312d40504c8587fa106a636c0cf0186207a62ec4b3043110fe21f84b88d4308e4084469f8d3e0edc1de86a098b713342234a899512004262cc3ff02aa1072625c109020a025c640490b80220394114452f803614ba410c90b106a20844084c45868e0daa291c4f90211039e0738522983b2aa447a819f147d30562938bf780362fda4c5c00b1889243e1fe8420904b209449488150192243a412cbe9104a033c4c54be98186031441e4bdd97ba086a5d7c3451c0d193632687029727079c0b749bf942a22ac06489be971b0b6c17b4b8b8536224a5b6c34d01ce2db42e183ac96db0ea40738010951302b40728dec8cd719ac4228cdd143129361be8d9e9487086c514c09d09711c765988ce916711bb615082bb10ed19ae376866a8dff07a40b746ed82fa05c442b46b191022acc0bb8a888d5b02a4494467d86e61b9a335ca6f19ba219a334c1250429196e26582168a57026425c4523869a0ea226ac1790306215a1f6cd6b19e1090e1218c1c8653)))) (q (q (ReplayFast.packedGroup 6 0x454461803d05fe0c6418a8539118a231c2c882751c620a3202ec8bb00ba230c08b88af01be22fc08c8c070b71046645d8e4104d5037e02e8e410422230c08b88af0216073202ece410126233c02e88b7022e22bc08a88c3011e003403481eb03ca22fc45c811901be0842049c09311763904149409385ae230c02e88b7085a045c45781d9012622e2149c29311850b5e461830f00ba22dc2168117115e04540e1c03d011e14ec050c8c3022e22bc047810b00da0a4403588c706260c444658c3f11890176005805d0142390469a88ba8143037405081c303ce076c45f82111175070e02e81c28143230c08b810b05fe0c3c18688cf119607a403580a1069a303a02ec05d119a0b5c1488e41118e22ec5f88e450ff50b5e02e88cd0872230c4678293861e09ae08b88af022a00f4047853a847f00ac46242118ae622ca02ec0dd1186045c457810b089a08440f4805d039b0bfc18181cd00d5017608b80dd089a08440f481d3087a22bc08a803d011e042c3a5805d16e232b4465831b0be60f5a108cc99088212dc05041cf86920daa09dc53d198104662a4826b0aba04ec6b081ef047d045e08b8119119e07a445b800500c2077c45d81770b29046608b81191176026c0ee81d9045d04664aa8b5d1185045e08b8e2b117d045e04d88b1011e073c08b854704220c6c18c8119119508460e78e2d116e02743a58211086e084c46640df81be0c241c982e51189084e085817902f622ec63c87fa842312740e741198232231208bc1cf03a6026c4588117007a017469781cf013622c408b803d1c5a22dc0e9805d02160bfc0358e3f1196231c6048089117605dc3fd41d3821601b4148806b062a231a0e7c10b119e073c036829100d6231c1898e0e839f233c5b388c31c5a22dc216809b116200f408b85370aa608f40058cc119a222e20e6c8c7011216e20e1c00b02dd00f60e6803d0b1a233a01ec08f03860c5418d8319118e230c46588c51c6200f44578cad16e6357201ec1cd0e96026c04e8213042222fc01e81ce8387070c0e6800b0e96074c0eac16f087a10fa0e9c00d0386023c085834d013e0b9445888c5093a1094461829307ae232a0e6c1c3116e07544678499116e07544678319118a0c6c46588bd118e073445c81d3117e023c11288b1072a04642a5859905ae230245ec1d5119e042c18a8bec8be70d3463d449782262f620e7c1cf11710c5e08580c082cf230c14a8317085a22dc0b385f2862f230c1388303052a0a3c2c5859f0be500ae46088c304e20c0c14a829102160c5c5d588cf116600ac0438c7917fe300c0ee88b7117222fc21681110a8a3012015c3171756233c45988c311820a5418e810b0e961fec16688bd084a10b445b8c9503b62ffc015816f0016389c6f98497115d22f61388303051e03242c888bd115e38ec45b820b03aa237c45f4bab862e230c460831d0216077c63c82cd1166042c18b81df18f21fec3a58bab019222bc5eb809d086d2eae00a827106060a446a38bfd117222fc08881cf0a6203244578bab17ae22dc0478d188bff109421588cd058e17fa5f8c2c5011600da5dbc1df176d2f9604480368a3f154c660429180fa22ca085c8c3183e231c71788b70216019c032830317e222bc09188bf1166074c03e85330b160a443fd82a31912233c5f2851e99130a4471487fa852333f460f88c706062fc4457810b1c5e22dc459807d024622fc0e985330b16019c032829505223224212849b119d2eb614a82c7119a2eb44604bf1983e231c459807d0606042c02f80c90ff6326c5f885330b160a4414a803697e338bc45b806703aa07344678bf11171326e45980c90ff6326c4648e2f116e017c2158cd51199326e06588b2983f38bc45b8c1f0ff638f44668e47193622ea723ce3d119a38bc721c179116d38f660f87fb058a33f602f8036983f38bc45b8e43119a1d2c7148e3d119e22f460f81771175307e1608dcb00ce017c19d806519fa307c2468d1e9c8b01d44594e439c5e05ec45b4e4180f622ca717ce2f1c8216e62dc87fa9c8322cc02f8e41019600dc16388c89c8302ec46683c9117605fc5f188b48b1b075c2c64e3f861a230a71ec8c901aa22ca714c8b3019222bc09188bf024a383e28188ca96cf0c3c46145b9819222ca0d2c1a503f1165601887fa8b1b2d9c45f45819c5a0f260438031115e22cc71c88cd0012004c0118e0f1c7a230446688c7055a22cc04388c3060609c42ca85890b1a16042dc828b05ce38a42e182e311960e4c1ef83c89c7b22cc61880cb119138ee1518079060633344588bab084a10e414788cf0b16084445f81d7022e14ca5d5cc95175622d20b3c27100fa0c0c2cf85770b160a3c2128c971172074471c85388003046c299853b0a9e00040b340938386076c45b813b02ce14f40494e39821e22bc0888211117d389e45980871acf03243fd4d2f8606230a63cc08700d530160e7853297db071c0e688bb180a22e25d5c17312ab22f410688b68b2b0a3c63c84250856233c45b8bab0dfd04367188595021a22ea2cac955118201f41808d2f11922d3c2cf858b1acd0436180807d1bb20434465811317d904362ca810f021a22bc66688b08b2b3764180807d0a62165c2ca859b1c7201f471388c89c730b1c4618e3907b200dc460805f00c60f3c16b4dd9838607140e381cb1172) (q (ReplayFast.packedGroup 6 0x12dc6fe44a38946337a381c9c911c603d446d46e988c6338a371c47f0d8d1ad61fd81668d570fdc10846a581962012351c16f192e076c0db454d801a002405b40fd877e153407e467d87720f04325461b9356263c20489a28bff24ac4048183123917ce4958d531319177e61882fc8baf255c4f580c3134104c639281310ca916e61508e208b4f0c1c351458d801616322ccc48905f90ca620383288073101c01c40578702015a184c309100d165614b8d308b2308d4485458d800a2db22c2c37d0e05031e0638be88797145c1e543f986e60fe22c0c0291b4232020f2c1e5189915ce25a821a834f069c48982a71a05069e0d3857305660aac4484573962e0ae444341a7834e2c622aecceb15d10cf61be833d172d154e58e80468a97101c234454982de32541ff841c8a8f0e14635414982d605221b4c0c1012a02741b445458476014429fcc4b038114f62468c508a7712f453941a7834e2ca207ec0ab077e03f229bc3150675145e1bf83790d4913be33e83f90dc5127611a80e9170111666e38ba483cf086410d81e7005511564f189970192215a227c38309dd11160a8820086470c0c191440f80360a242c2803e8403177c27985cd0ae208020a9c48502a617242b482018402103a21fc3b70b4d10de2eb86ab05021b1a1f2c0a70152186a1e4c3030bf90e8e2888cba86b30c4416e430b8616320a19bc06719250c860148027020d0c5e6058bf5044d0bfe20d83fd1af10b5e0a8845b19490a4e1e283e4811f023c149845908aa1c9a149c3590e5108460a88211040d0a461488293106605cc4f0429382fa05c4418429193ae20bc0bb89d484d7008c01a426584ca2a9453581731159099642888630302289a11fcdbb18ea090404d8c970439085e1fd8463083d084e11d81028423328c20841eb971234aa0f0c00d001202c20e9c0a9014e18d20cccb3f03a5024e04988f311d2066447741d989ee13fc13241d383a61c220eac32d05f9074e1b986e8839b0f1438341c3878a1c8a0ddc5110472099a0d3c913055e224a0d2c4cb033b333410c419b891a0cda0b3c48b0841051609383d482771234023411d810a014a08bc235173104562598216821b02cc410410b80f6045205ec23904d1024e0498aa7033a28ea049c19f033628aa047c6b5089e1af202ec083034e322a000c05d115e00042dc402b828a05ba000c02b084a02f4000810d1175000605e8001119e024c466810b011e231c18a806b03d2390a047c0bd005610944618001119e024c466810b06060a8408b81e900d60c6404788c50b3e09d42a240bd8126233404388bb0112231c46182a1060600ac21280bd1c66167c2c580a1118102f604488c700c622cc08583d907be0f54465402b8126233401588b7017a01840318212817b230c04988cd005622dc2158001119e22cc0858117017a22ea08bc8b7012605e4466410d918600044678093119a22cc08580bd807a077c05e88c700d62314148830305420c6c13a88cb051e0f7c2c5859f064100ae00088cf03d21bfc5ce8007116a00c404988cd010e38d2000c093119a000421388c2800300ac46388c3061e024c46688c1053609c4147858f0aa6000445b808901262334660817902ea22e445d88b503b20692000c00111860c3c04988cd11820a6c138828f0b2222cc64b88b903a238e429c8e41117632540864001812612440008445022e008c09e8011080204662668440822f12440498445119a22d42c08e34822b072c299410d8126233401588c70112042c45c8e3717fe0c4408c402b9186024c46685171176387c4618093119a145c45d82a1052222cc46080a102ce162c465859f00562f1446240939186043445d8dd901be231c14888b300ba22bc0878303019623241638dc3118214cc2c58093014217fc45b410d821a0454467410d81be231c459810b017a230c08688c4822b387c46080df118e22cc4618167021a08fc46540df858a2f9205ec31903be31e2050c303052e06ea049c303006e00d403088c1000e0a5c138816f084a0a3a047c8b306060c6c4658e3107be38ca02ec001062d016e0898c8e807b022c5db4001801a230c02e88b100020bfc1868309023a232a000c8b30002028446580df022a22dc4618117115e00f4002810f019214cc3fd80cb0b16024a000c115116e230c08b88af007a016c09d88cf085a000445f81dd16ba22ea02dc115116e230c08b88af011e016c72088bb03be076405e88cf117214fc216851e8277045c457803d011e07ac45f811b0a75047646283a305c9045605088cb022a078445c81e9119e0474034810b07ad047602e88b10746046623888c4822b045408b88af023a233c08c85b8823b0174458809f00161d2c0ea411980ba22c404f88c3022e002c3a5816f18f610d446683c90a2e22ea08ac0a11196045c457810b118e0c4c459806b0112359a06fc10b00da0a440358313118d028606f88b70016045472088bb03b60284212816e822b023c08b88af023a00f429d40df81be22ec4618115119e10b408c8117115e04740e14119822e22bc04781d9117204ec656411581be22ec08b88af023a00f404781df03a614ea06fc117115e0474461803d000a39040bb87fb116614e40658591012723245d6803480bb017404988cf022e22bc08581df03a6037c63c85b881bf024c4678117115e) (ReplayFast.packedGroup 6 0x29dc15682af114929de44d82b51669209e6a9882691c3238457c4a37999a085241ecd091079216642d829910b1288657b8ae505e623fa466c88d1a5a2252445cb25163e0aec4454887910e33944268177146d221e53b88cd1441217e443885e95372ab4555829d10cd221e54d829d153916e644385b898332cbc6804c0986de0acc1538c3b02fa296a5f8c31307dd238667988808ddb1bb45f8455d8aba33b4470887a980f12245cc4c05866a069a5f8c88115ee0a8c5774bed9bc21c1a41ec83d15c12fa66738af4907b21f414e8aea8aab15540c44457907e35f441e418d88ae0632311c6c9076a188a320cbe91a250ee61dc83b3078219025f4c489188a35e401388b71b4a014c031808505ca1702308c6110782197230acbe907820ecc30a4be98c1e0ed43304627876a0ecc31344a5894a0d8a1afcd131b4a055c45b414787ee051c67b41d18cbe2efa09cc35f1892074409c47138e260ed43244b4d87ee2d342554bd989122f1667a8de6976f04b434a4bad83de19da5d5c2c108dd2e9e00f8cb902112e960038034974702bc0568c5496cf0a7444041478296051a5a7cb3d0322334a312cb670c491a5630f81330c95187630e812d1b361a52183c07f060d244e03e89128b1b00342c641a5843e0692149c3af052521460e588508a93076c2a442ff89120bfa1cdc3b30735244e1818b4e828f244c0a38d108c3b18740998648883b122420e4b978012289a5c3c19915f11b8631683b50dc1190e1d783bb0c852dce1b783f303312dc60bc8ab096db13dc27c81b888af0ec422b46c188b61bca317cd410c5e0f041da86c096cf0ebc313462f9a8218bc31146358782193a1dbc3b70c6a0eec37843b7876e0efc3254b5d88fe1b325abc6bb0d8e0f0431a4b5580520db256fc0b1116d27164e28c6281d708cc1138229031e03ac03545a18b420b824e4c3c313911b4e369862907661912369c3c1076a1b4a50bcc0f07e1224604281bc910f285c6488887055a2242376c6ed10f60aa45744a4d95d60aa443e471b8166000235dc3bf077a18a2221c5af088519b61de83b30cd91a7e11d853a8b63325c526437986f21b8a2d1c09d0431156e01380290211117e2888b54873b0e742ad86f0873b0edc2d1425d873a113434f825d08be1aec62f8e19070213dc16783f30666159222fc39d04ba1a7c56f848b089a117c70c8c6117662d5a22fc45f0d5d115e1de86d284bb115c12e86f70986115c1ce844d06f202a42908d771b461c6c329814b01d2379c2d8425d8dce09740a583790986377256fcadf07392d5e2668cd88d3f1a7c22b870e965b08746668228954f19c44638a6b896612dc25e81e7012a0304032812314d529360b781db03710ce6030806906711aee22f84570d751a7e1ce844d099a0fec20f8a4d154e1a7c22682cc949b008c01888bd186e110a34fc39d07f611346c884cf07220e741fd84cd089a1a7c6ff844717660db234fc39d07f6113412e814b083619c434f8a4d08f6385212ecdff0739096612c825c8d3f117c34f4b1982da126258bc3fb099a111c0b68e1a954f11341ce8b17154e130419c8c37190d2c5e18a8c8695bf0fec226841a954f113451e8334954b30dc29b4a7386360fc2535c3ff02de045251dc26b08451b96202852a811b0de4372405980b202320aec00f00120572317c3b30c5d07ae120804703d5180e02f860283d736ec63a8d8503d528ae25f8345097110f621e82cc9453092c126806a944f013c6bc412187aa04841d649eb934e032443d49e1868e0d9a4ebc1b90daa06f24eac3bf169127261698c5286570cac1f949938482361c6dd498d86fa1c1a4c2c0a30ac231cc6a14983999a08724aac051020923ee28880bc91f30ef46b145c7837a050436a44758b8e168423a48f780c230ca219c43908662de2417caef11fe2bdc2ca8ae49037206c41789dd019a2612417c81b105d0bae47d88f905d60ba447b48f995ba0bcc47c48fb91f62bc41778ade922708ec489493f983206e2495cccd02050ca629e83289227123402881be921711b420e427981de09e2479c0b1016602641b348ef81162ffa474ca2901810a26138828891c705c439a48df98d60f5a46dc0c901861cba40fc4bd09162dd240ec93f101e05cc49842918522207c06a80cb103605c440e42dd87260b7202ac10300aa0402467c23b0916363a466c17d10bd232e1a28b40912f026c08f8c9c8b7316e444f8d59165916e666285b9112d232651684e5146d231e2448d14918b119c1c28df109cd230e25a8385170d230608484ff05f91af627c81028d6f1af422d845f0d6d1af64c986bc917f26f450980c3130522f621e826a8aff0bcc00d829704e202842bf828a9127224c050405b87be016a45dc233044d22e60f78688916f2cf41b548b584e2125e1878ba6869b01f424b434b89720d341a580109167008c0af83fb1b3d10f6011803100c22e7409e88b3087210f46cf48b3804600c40308b9d027a22b40af48b1891a0752192c47f0c510c1e1838324915f008c0af4805985201a440246d5804e057a33ec67d0c520eec36a48ad88c6321a449cc411869016e180807d00b62e8a431c05f00ce0cea208c3f502a21042428c3071ae520c65ab8000900f1a9c0b74533838a14ca402c08b06751fee028848d1af11d2e1a480b08823114c208470986ce))) (q (ReplayFast.packedGroup 6 0xe145c849c9992e2e4c11348cd919a37da4dfc3cd0b5219344df4993878a18e2466c8cd05460abc58d43ff89160ffc0aa8420930712dc6b68b3c8b7f31942df8ca08b47168c25c4949994e11b2462c4cb0a1a13a2418c4cb1061230e19684891c020bf244ac0971b751c7644a871c90930d1425f86091b9d19f6266867c842b090410a84cd132520c62868d508b9705442e5474b97ba2e7c5ce821900ca030238acb0306691b460008831033e252235fc6011255101647484050181069612081a51b751aee0f08c4484db13dc27f826c8d6b12dc53c460b999a30cc24e447398ae2a22075ca2901d50ee61dc8472893b0d143054473893a11cc368467d97be370233cc01f0a6a19b604482fc8cd3013c458466186ce1d2c1b6465d865e2e52322cd931af118d61608cee8c4f02542fd4625801e35c2308c1b318950eee1dd83af076a192a1ddc715077619120d4c04b0a121b64284804b0c6a09740d48d6286c70a141b1440b8156081c2058d068c1f130c206458d8c220ef41df860e893b0ee4312414988060522239c3af0c4d10ce46188c486830ec41a0441f970e260a199c3751831076612e85e90bca1724025870b02a233da0d4c04b1a8506362888117048206a463a404b80961ad4199804b099a063426781d904420fec5bc86a7068e0b8c5c48c61086619dc0a684728667012c0c684cd07f628aa0c6c04b042e0764267804b04ba145c1fd84bd044216340c68517099a29e420f816b093909fe1de837504fe0cca2d8c66d0cba0ec4330458d8cbe2ef220fc65f083d09860a68a2c83472f5c1f7404b8096098460f82610096097426184d30bce068c32f86cd19e21c02025c1e30095084e5c585b0809709840ec825d099e084c0b38221114a012a109c6690b1a19e2025c23504260424072804b18a919a632f818d177913465f883f286f3088457c426186f20dbc130825d09862d7463584c58da62efa1bcc26104ba135c2f28379098a0764267847b0cbe108411088a51a35131633e85c486f3097413083790702329c63584b70986059c32f8c3e86f30de4130825d09ae17940b085e316862d7467c86d30dba13144e48c9e86f3133c1bc8cf9078218fa1bcc47b1b2d05161ea81450cd10cce2e285e518ce1342130c25d0986134c2f2833304c2130c12e84d30bca0de435d85c484c30974130841e866718b470386be84c313c46274247943a1c4c42441d983b2085c1234249896e2e8c1b542478492091c63a8dbb01c2325c072816709663272124c2410492091c0ec804717de2fec6368c490666343a124c24711f6011a123c241048d079e25b81e6848f076410b8b3f048e30ec2458a170845091e59f825f04c214ec1248247167e097c5f78bfb1b762cec005800f183603c259fc1d9042e08c46378217046236ec5c38ccd043a12cc6598420942f122c50b8166842b31d46dd8c97042909261238b3f048e0974124841e98df31d464b8a36849336e46e886e2848f0764288824906de091c124836f0a2207646378ca718d612dc0b38c8303b231dc637c1e3049314440ec8c6f070231e4123c24704920caa63cc1d918de329c25b8167070231ac2888c7919072fec5f783d719b931e60ec8c6f18ef329c25b842109fe31da637c81f18dd31de288826898df197c12e841e98bf02bc0844c499b76038436283d683b307641fd81671891313e5a486e2989316f40ec4c3f8da6313a61dc231048231d45c48a3698370f5416f8c52842b361410a41d9899e30ec0ec4a179836045220fcb57177907660ec84cf18ea2fcc1ff841e912f0db40578da083b307641fd8167112d242e2888a16912f07642dec4cd048231d46dd8b89112e34aa0ecc4cf1876133c0ec84cf0b7a13fc6cb45bd899e09046dd8b87199a0874259841e83b308c412085bd03b212cc485497f88da074c4bf4c3b8916365a61bc24104d130ce0928d3c983f059c5d18d1a983302ac2d68d8109a10dfe1bf86ae9717325c0b4893e970f325c637441f88da107a59dcbf304b6089a340cca90d012c262ea82fc930f31541a545df89fe15442ef49158aa230340de48b9867230a242dc38d059106a60d488fa80771b7c01d86888e27287442d817110d511d645c869c84f711d467b4003814a000a09cc27b0271190663186408c87190c38949098caa0eec39240f981f2245400046f58dea0dcc39048339212247441980c5130d04766bc8025023a014c17b80631b1524be418892e946f28dc11446e1871a2e1a32ccb090dc1142e63b850a890b19642428698966b01940ca8dac965f0ef436c4b2583c61c42413c0c91369205e4b789b5018627ea394c7290d110ade15b8827102d2c7e16282fc96130ec41df8638960736a417d4b019b5e2c24581829f16012c2614c82ab161129de41a8a7713d92bf658f8afd16020ab45844b1f961a2c7c5884b2392062c441798b06912b387415d8ce91129268606589a0963f0a5c5834afd85420a6c5814a9d8a1a13aa53bc29d13dd1b461dd86d094d716a457e460b8c160ea2488c88113ea03244d54729890a1ca2365c5a90c9a2cea1bec37d0d95222e5648aa102e229922f9c437111d0ade2f980cf01922442158ca6b11160af415882b7111120365c58b2f1a163062405c80b02e22032535c88b14d60acc155889e94d7223c15c8b22914b0fec535488b9116) (q (ReplayFast.packedGroup 6 0x22f45484003807601bc0528bc7010e303434b8037006208344498905000604dc162817510fd04de58780d112d5000e10f806f0d2e08344498905026e004c2a88003000225a4699896c80070c74068890105e6000c2948d16843f2c140688966814b00ec10f8abd01a218144a7403b8aa230c40528295058e00ec60688bd157623c455b8abf157229c403e830308561a94050812f182a162201dc0a5058e01bc61885510076296452988e7145e29445278bc705e60a2449a8d17041a14a450d858b08560282052ce1f197200dc01a894f00be001406180c1133900ee0378c31058e00ec5888abb178e25ac06189b1041a05d4548403b858e0a540378c310aa201f4052825d007601bc04d8220814b2c1c5868abf12062c8c00e8271178e25bc40b80fb1a2e08342078525152e029428a403b80fa0b1c14a8c310136154401d8de70bbe098c1958269178e0b22195c4f705f90b26618809b0aa2230419584090ca20534097868511621c82131c2e7160e2c3455f890304e22f1c4b788c101f635a41a8840e807701f416382951862154401d8b07161a2afc4818b2304e22f1c4b780a9014e103a01dc2c70aa20b2427b84ff04d22f1c084844301360cac13182f319b600ec315432b865601ba164c2c700de026c2a884230591110e03785510002030c46981750807083447642c98592098c478875518450b2655b87cd1845098e20482f30db5087e55e80cb133901be2a888f500de098c6188ad3159e0bcc10f89571a2e14b42bb832315a1087e6188ad30aa223d456782f31972008414a82c700622b645688061060609c4191859f0b16160c1478d3b084a24945ce8a3e8137087c04d826388062b54068860512ad026e10f844301122b4c2a882c9010e307447a8a3f159e30d417985290b06026c65c82c715b22b441388d3a8137087c2218551010e098c02f85d70182001404d803502020e1c34a4443843e154447a82c9147e00c40108acf12ae034456a8c3119aa2b4c56c8ad104e236fa164c21f181a008c45e826b00620a5404482c9089a17643018ad3155229ec3598ad68807268456a42c9804600c4044821f0aa20b2456a88f515a62b3c6998ad085932df456c421f8592087c1358465117a132422384031165087e31884431862087c3458e1f197200d400286a914a628bc5278289055a08345eb8a1b14ae1ace0e3834c8d5310240bf8ab68d17087c1648631088630c42128551070a1a2c01080b31b2602d400585908d171a2c52988e7149e294449a82f30142310468b468b88120cae287820d02ea2a3210fc21f059218c4226844318c230c421285510d161a4c30e86b302ea1aa45e38101199a2f0c19546b394a6239c527857f14a11aa60bf8ab702fe2aec478814f15711a2e10f82c90c6211342218c611862132470f86a915fa1acc099868a8d5300d4002803700be32e422688d701820a2457e86a902fe02a44a7450f935a030c4b344438c62113416484c90aa2139c27c850d0a1e1a542918021088605ac6d08aa2888718c422682c90992139c27c85510a1a143c34a85230aca018c0308105012e008424c84428c630b24318846509ca32e401b8697010e083444988a301a221840b88a549147253c0b8893491272a4c06889428c630b242128551120629643188abf033e05c454b88a311262c32451cb13019608344da48938aa2240c6188b1111262c1a318c55112060b245e38087102e25bc01b803101a203ec3498005162630c45eb838516222c5466683df020202a431842c991460b2426ec235174d0b2616484dd09ca228c2a88387070a2a8c27f823b047226640188061132202d4302800b1c4926462a88101199a264445e821c9323108c4c84999847208ec27f8551004600842118101199a26464f38288921b2fdc179852d083f15dc191432b9286030c4cc42c991461544164856512190b2626588a30aa2022419584e70a460b2465c432b91461544044805f00c22e4426584e11322119c195841f02092a8e0848105012e02d2195c23b0656056c4d989e78cfe04cc32bc151029a195a4d9ca5314a2239c5278d3314a926462a88cb9121b2f7c34b48a39146243426e8387006e00d4030805f000e00140b78cbc921b228c286890d0996139a486cb351145241652a80d11269228e10f8694851324d406189908007160c5828b0116160a24138800290ff2c4c068896e8d2f1a5c06180cb12d91a5e48680d113651a5634a812f176e1a5a43cc4f909ee07dc5e48c03037d21862728abd01a2279a41cc46110c119be0a6866e905721e443f8395105520965518acb02ee228a40cc25d1ac5066e0cd829b056a20e2404c5110b751a961798b5f014117de059891e86030c0417485f6829f02842c48527186a053c2bf4323852e0c8a063c825120a1a9406380d110311a9648286a510112fe633981ef0d1d0a461488886906f2eb4348419b93fa0aa441b408b83ee30a4045819a8e273024389829910d12fc60348bf8966b037c6c1419b80d2066a078cb3501e22e02389c71314652a762658a9c97d3256c408829d12b12f7e6668100974721142048874973f2fa443f4b95999a37e25c5c2c706cd1ad625a86b494d712541e6864d14d52de653f830d150d2cfe23084e8960707bc3414a8987fe260c65341498322052229fc23b0a7d2876124841a942f) (ReplayFast.packedGroup 6 0x12bc0f3403f8b6a1bd200dc01b007d0636362824118ea063447d8bf3032630bc48581f886670e7419986f08ab337145964555874212e2098c9090262380c34e454b98d637d4631452d803e19b401b45299bfa146e11088a489ab257c2728976893f219c272887082a705440f781530aa911563a3840f8fce0a743ef440d8b721aba1efc55d0d5d0ea65048a03053a20fa1acc3450752318c3048d98869b118428d42e184660b82191ce19070200a4479431f865a0bf42a882ca861312d41a4874a860b00a46134301898e1832174c3bf18310aee11981c116da013c0c8801085170924338427b9ad21c6a13ac3a5168109ce12e840c84c30dbc63540b1804a025c07f80b083cb030441441e1910605dc55a41c59a72220a0d7c885104e27ea090c15b02421a0c11081ae8243071409081510ac2127a0e2c25d024106be0fb806f04c104860fb847502b60b241108a2c81ef263c42280c913b103d6499894d02fa204206dc06103be1e2a040c121079901f61c982e480eb0acc3574073863e1aba01fc30305e60a5c01f406d8d821be200ac01513c500be01786ae80b70aec357403f80e6245c01f40418a82036a00ac041002a215c02d8997018615944a0405b999a005442b804100b625040688a85184229f44e5894101ea2f5c5438075052a0b0c5418b7900fa0f7c036855111d501d6020803680b7005442b80410ac90056016805b150e033c4a08455012a01d453f8081139606bc0e280b306a234f453e8cb1002a09c405881e1004a23ac07b8273081e0bcc54082e706b22a0a0e2c1231ab506be0168528810300b4666845480db0bcc38c8bf6808301042ac8a8300da29fc04088eb13c629f4179801b064616742cb8527035e0e4c60741af80da017c68b803f0612156a040c0410102016e4f1852d10ad010e16686ae808301042ac8a83150e0f7c4f14041950e016c47589e30ab22a0c2bd834d0ab22a0c18281af10ae021c53781c9038a29ec53685d90b3a149c2ac8a8300da01842be8041143231340cb82250bbe010a0d7c02d0a95016e53f8a870af61564541808314de278c0d7805b1516072c1a6405b950209d44f1808314de020442b855915062a1c2bd849114fa005418082e90b3e016c26a817d0b06071413d828a835f020c537855915060c142bd8e3301021564541830500da167c2cd858b0bae020c537808110ae15645418063039607145458a6d03ca0b7c6ab826f035e1774212831683cb020c53781c514da072c54580810092079433545df81ee272a2ebcb650bae11522ecc57b0ab238cc54145d7999a272a2bec2f314f9156e4a0855b150115ee2ac8a8314fe0a5c53e455b81e603dc4e580971a491566044885713c6152e02f85288a5b11540678bdb128114a622a80cf0c022502285c76f0a010ede5cd898b069d0e761db839d032e011a0c4c14d0bca17bc2b48188873b0e7434043e989ca2b121cec50b076e08ec1f4839c8a4b05540ab89868313081c0f7857b0ab22f2c06781888a371324273451584ca34dc42043e981d22552028c051047631cc4aa809707d23202028cc1f18e608ec4aa8051091603a43224205840a36dc2b78413094b16ac252450f890e146a258c61102b50c2e664803684e709cc177830b0afa00fa221c6d1125d10ae0038c24883f3154338441d87260f3220bc03d14e5102e0ad82c90f41100e2ad815887c709041188a368593054416443c9834e1aba164c14d0d090a265ec804a84c713241f1421f9bfa012a107c4f31baa2efa0fec4c9167d068664b8b94826f0efc205412f970e2cb207dc1fd0341026e20e804a80df2c0c34c403b82ae270a00cc15702aa004200bc4cb0441000e2a8806f000600ec00c80fb025e0b1c66a803500be001409b80c3002e03044694017807601bc001801901f604bc1638035000a335402f80c100de000c01d801901f604bc1638035026e030c00980df0136143c14489af1362005c17980a4826f00ec2a8806f0006006407d812f058e00d400980df0136000449a896712d6067c1798c3512d2029614b80a4825f1a5c482820d02e2224a07dc019007601bc0118b7d00621a5c02f820f01f612c425b88e881f7006401d8b7d004600c40378697041e017c060800b187a12e420b8d48803300ec06f806f0136154465c8021058e00644d988bd044218144148895197d006665c800302e200ec163829501be000c037809b0aa203ec0978137043e0bcc00c421f95222c3c10680cb136104de5828a8d019608344d640198032010429680a50aee244c582412f88062d6207dca8f1616083406589ae814b14a42c1858b04e2028414584250a9500ee001807b0aa200ec5838903014a15940448b11164603ec52c80410a5a107c58640fb8aa200ec052856501122c8c5888cb9052a240c583800300f622f454b81c7161a008400d8271060617f44e98097016a02c41a880f3081d029601d8b070aa2240c00d800300de21fc40b8c31041a2c445918a97038e333458683c913a500ee001807b00de15440bf8179014a04bc45e8a8d1126250c47680fb151e30c4486803a825f286c1068288814b01bc04d8221000605fc0bc8565011200ec0108cb904ba07b404d8551014a02f447d823909ee1c9455183df143a180c4cf8a9514ae05ac45940a5816202cc32a8099194e04bc392403b94a6))))) (q (q (q (ReplayFast.packedGroup 6 0x51c227428b88da0a2a199c3330c910d061ba837a864b0e3c1bc42fb8b7226ea174cb8306e2384a144c4cf041f027c23640ed848603b4114418788ce35aa0abcb610845041e15386ae813f133430685e50ad212f41fd84b906ae041c0cb809f02ae012c0a5820701460edc670860d0bce09745ab850f0c520ba43634157864a027e1fd809f0ce2041c0cb8217030d027e1fd84cd043e052c5158107032e027c12e828902ae1b4c1074157832e197a083c4bd07f6133425c8157020e05260a48982820f085c1fd84cd02ae087c0a58a2b04ba133c04f82fb05120d0423d810685130fec10f84cf046a0884144816b08050d0630a820e820f041c20d415782ae0c9603882fb842e28f40c3c4cd013e133c083c221020d055e03884cd06ae12f41fd84b90c1a17942b4825d0096052c10380a302ae385437582e91736262c1a78ce10c25055e2c68ce10b61041e26781870511027e17d8dbc80e313341fd8071097a05241a5823309160d5c25c8217020e01441928167013e09341258b41009a08b40d582fc813f08cc04f8157117505260aa8148864b0144119860d04ba1abc19283890c5a18e44c9834087130ba43734325866618ea083c21708261abc25e804b042e122c267810704d60e8c1924107809612f410b848b0466133c08388bd064a0884231432587123012083c04b035613341fd8071097a05541a5823306ae09741928b2d099a0d2c25c8225020e364c5b543258c5e2ef437182e90649104e26683fb097a012c10b848b0466133c63a88bb047a104c0318bf10a6a06f40d985130d5e118c1048b4488c7157468f883c882708cc6f288bb18ea133424c8a29089611e445e820907bd0d5e1b783fb0c1a17942b4841306ae087a209c2170a2d0bee12082310ab1055e0d582fa80e3055c038804a86f70dec3784217842e118c4568413062a2c5a209c3fb08c610f462d4289899a0fec25e8a78830f104c357818708de0a24209418782c611340a58bb3117a20f45f4836f08ea135c2f58557030d11d60678a7688271abc34484cd1b7a11d40fb814d145a22f454d4363899a316c58c8440850b2b945b38aee840b0a140a88483040a129c25484131b120d8a2c2c1fd09ee35fa2bfc4e516690fa61f48ac68a53081c278856d0b9a183a288c5291a25127e24f886e86b302a469f42ef8bf602ca14fc29f0d5d0bae14c86ae84db09746b4406d995e08dc2a8863100da381460688bd004613dc28880150b0a09b417588b7071a06645b886e085d72f8c30180890aa2065c1cc8a1d18e20d64535825d105d09b62a8806d181a08dc70284f702131614457406d8aa232bc11b826d03ea18ac0188009004201b4246810903b20bac6b4827b126625642bf81511b621b6c177895c85d71544631836d05c630c417586ce80db154413681f5006200843158caf0c7a30c4322865101520db4036465193ea034457c4645995e24cc3b3896102a22dd41b6803e8c7b154413681f5006200843158caf0c7a15fe4b1893312b200044af899f081210942bf895a8c7b154411b826d03ea00c4010862b0c7a0cac12082668c7b32bc0ec863d149628840a886da8c7b32bc0ec899f084a02a437c857d18c60f343268a4911fa2bb457a814f15c509b611b826c8c63154411b8e1f04d609b613681c08c57303466d46239bfa11a20d3c1a705961aba122c24501c2356a308c76d0e5e03343ae460f88a636ca306c25d0bd1027e25c82291986027c1a745fd899604ba2f7c0a90de1177e14b86ae8bbb08d46c745c784622022297caff135623fc55989f515ca288457b810f039614ba0dcc5c7037117262468b968b0b2f540e04583944a0042280c9ed13ea10244ec44d39692384a23ccc2911210fde01182ca87931d9c28043c1827a1b52158c2b10d5d0eee19a83c8876b0db40108660875f2034357439981660dfe2a88aa286ef0ddc357437d88a6352a1aec91b127a032c483431f99720db2102c3bd02a2120c14282048273054409c42ed9a92320216bc1511b8d09ce5948b37085a2a7a130c85f10b20acc1538a9883c71bb43574147802e235a09cc14d0ce900764c6836f03c600742c1814b04ba17a42f2856906fe355470c401d8e1611f440c81e304c2007418f836f09e20fdc1b680a305ad007618f837d003a015c1bf401d863e0dbc12e801d0b060db40a580a31c11007600e83b30db100761be831f075e007402b839904ba130c26985e502c2172427881471bf60d7200ec39904ba130c18f827309a617942e48cf7003a0dbc2f18b4d02c21b2423c81ff05da04e21ccc31f04ba1bf426184d30bca15a41b7858306af052c1cc431f8e020ecc1d886c706ae0df41b784cf011a0f2c244831e86af097437383570c1d0ebe25083af06de19641da86390c7a0ecc2cd8622876b19641e083b50d92166c37e43af86de31ac31f83bf0dcd0df61be83bb06de31ac1ce437d873a0dbc635839d075e0dbc37d83b306fa27843fd8046875f0dbc26783af18d616122ecc81d101605f40bb892c8baf28d453a8175111516e64cd842d136d16d60b888468b3b13244c4459b8c821c2401486608b2f0efc05584a582a2081c10884a50add160e384804a875317240a887ec8337066c1d44363877a0d8a0c9c4b3032515f625f8b748af70fec41c455b947a2a9a12fc0950345079e12f8b3a8327) (ReplayFast.packedGroup 6 0x1f3c3bd82f302362142036c0bf010601b421c80438ffe010a036c19700f2109404184bd095e12b425d844108de0a5406d806d0fc202842c48527186a05f43ad83c10f4501b601e808300ee01e421284bd09fa13d427d817d023e1e5c3e183c100da1d4c09783c8823f065c25e8209041a047c3b98779078201b43a6875d025f029c00d411f897a047c3cc87cd078216543aa411f8396046c2818851092e22d42fc87dd05ce09bc2e187d681b700f403b87f10fb2072c45a87c7041208343e8811b0ef901e605f8425010600f43df87bb0e7210e403c87b90f820a8c3d98209041a1ed43ba81d7023622d43db40bf810600f425e84fb01b61eec08f83c10f6e0bf405f8750823f00f406d873903021e5206dc18301061d0c25e84fb02fe1ccc1e082fd0e5a1cfc05fc2f304ba113a041c0bf010607a45dc408381061134066c4bd095e12b425d8441133d02fe041844d097a12bc25684bb03f1020e05f80830582036a05ec17d0f41020e04180bd025e1e7a062c1730f4902f604180bd0332033205ec0830e6600f439c88e3017a082439d40bf8d5e12f425d80c508de02fa062c4bd097611bc3a340bd817a03143a382c10d41031605e803d023e07cc16080c483e71a843e5803d09fa13d425d8bd2823f02f404184bd09762eac3d040bd810602f439980cd0f3d042e0bb8792819b00f43ca81770f2603343cb820d0ee502f608f8295017a109401e81f30e721d1c39e87410e7e09c40b8873508721d24187828f0b1600f439c81f502161cc20fac1110e6107ce0978199807a05f406a8786825f00f43a2817d0f79047e25e84bb023e11bc3fa411f8d5e33fc35782b3054e1f5205ec0bd01b71d1c04187a1007a03160be87be817b12f425d8468811b00f40bd81790e71020e06d844d011a12f425784ad017a031408f84471bd2020a08fc11f01b5031604680db017a113425e84af095a0314097872e817b113401e84bd095e12b427a84bb097e267c1368447041202f4110412f9bd2111c08fc4bd06e1031605d80c501921d7c12e844d097a12bc25684bb1bd2111c10e872b08520c545fa40db811a13f427a84fb023e036c097850b018a1e04106819883bf275c0ad4199807a049609287be825f00f43df84bd1bd204960bb87ac81b7036c25e84bf058235240928c81017603143084125897a12fc176808d024a1d7401e8765041a05dc3b141258976023406d82c1007a13f427a8221024a082c134412581a61dfa08fc0db0e8e0b043a284bd097e11dc176872e81b71abc35080da811b00f425e84bb0f661cec04687cb08de0b043e4811f02ee005208fc4fd09ea13ec03680d30791023601e81830f6500f6046811f007a12f425d8e1f0d6e1d1a08fc08d023d02fe01680bf081d047e01e86af097612fc1e5838f0fb60ad43fa40db88aa02fe05f8d1d0e8102fe14d82a90e7d023601e86a080db00a4608406b8fa608243e4403d89fa12fc01e837f007a036c03587330f0602fc231406b80da00f40358151097a12ec386406b8976036c035822103b218342f285a5097e12f40a8814d011a047c31b80a919421b1433d411f8c6a31cc3c68745025e03243bf40db89fa12fc3778c4a80d7047c06d403d80da00f425f80b303a613d425d84bf0e5e021c66a80df16e61db201ec03d097e02cc27e84f509f601ac3af83c90192020e106875c80d70314067834f0f1100f601684bf016612ec035803d071a06643c680cf0ed901ae25684bb10422f3c110403d80da13d425f80b3007a0fc425e84bb09f604945eb80db0016001461e822103e6077c18d806b19f6020c0ea81d91ad20d5a0f9c4bd095e12b425d87f2807b01b425e84af095a13d425d82c107de031c092803d0fe504be27e84bf199a189a08fc73b0f1213f427a84bf09f60dd4067811f0792025417740db8f1213f427a84fb0e760dd40678601079101b603680db03e601b40fa84bb095a13f4110825b04ba1e44122821d17fe0e24097424589fa13d427d80c10c0200142858b7f019e1d1a0f9c4bf00da13f427a84fb04ba07cc05981d30a1507ce1228bc881b709743e540bf8f0613f425f80cf08161d8408f80bf05dd01b60f98bc903ea13f427a80db04f601b4133812306e909ee25f8bc904b60de413d8245016509ee25d84bf0df202a427e875f0eba032c46d876d0bc200c46188aa3071a09ec33487690ed60bcc2274379895a13f41068b2c83e712ec0fa84bd06f60b240f9806b0712267c1bc438989ea12ec25f8dcd062a105c42d437b83ea0dec0f9806b097613d425f83b706de13440cc41f38976076c0f9822107110ede25d81f5097a13f425f806b08262f046a48be31902312c06083b71ad2100a209c4bd09ea12ec25f87a10f3e267c1c684171b990dee06d81f5897612f4030805f00c6021c041837b03ea104c20d82c90f061ccc231c40b019e18043b0441b89f6106a1bdc08700be12ec110878910aa033c1ba86010f5d07e6223899e81b712f425784ad09762fbc5fd81f906f6036c4cf444f89761b7a20dcb0903b1104e25e8cfb02b5102e25e84bf019e03243ae82ed0ee50dd61ba877688071cbc064875e876f12ec25f878104da1d721c4c4ad17c10dee25e84bb08150de625d84950b521fe21bac73b01921e221b8c4bb133d0d5e1648760869f08343b8434b909e277c0648994828f)) (q (ReplayFast.packedGroup 6 0x19841c2855105ca0b340338319017e024c1b280b100d236ec110409386d637ac45b40698026370421a8c7a8093004c02b848d05fa01240278575068a2e3416c871701d6004202bc0690a8e015c26085bd0241015e049806900ae0d1463180cd0912243c2cc85c11bfa02c416c82491a522ec41ea40cd80d2015c2a38c6308d20334166809717761272066c0690a8e11a402b834518c60b342a8802105fa04ec6ca409380d21824631805702b2011c2154069802603c404980e501b6015c06684c109121704172806900ce02fc0858b9d021e0dac35a882904b20882087c14b014626fc623860c821712246fe8d1304920472066c0e500ae03340f58120819b024c07280cc81e303c42448d2281f7004c63d40f1868e024c07280bd019b11a416640bd802631f2049c0e501b6015c2a882fd0b320be423d84ff05a60334172800f001205740188061032a154417c82e5001200c45bb8c450c0a0d1c5c58b7f1b1616641b1899f012614bc05e86ca819b15443808063006200841b5833f18be031406640e59c1a32d41a380e5004215440188da705f103961c282ca81b7004c06d838509961b0c17b84f70b3a125206dc0db00ae07ac24a40db892a130409040cd903219345a840c58c8e128432140bf8c02073c06040bd979a154405e81d9019a00c4030805f161213fc2a8803101120cac05f80c5186d03360098551017a076412e800900420db470c8c6306d6344c16182c7079a12d425b82f90d860b942208067080a2fb445f40c596fe096c5e38c1317de00140f2836a817f15442468c3905fa0b0c6d540bd804622f41208c7504622f4409f81ad02be260c5968b8b1b6902966ee86c68143128c6d1408f83de199a046c8e1149a0a9415e88768107132c274407f84762e9a03cc14d03de03ec5ad40778482011c0dd88fb046a31d46dd81e700ba03940c6833080db0a0c357406b827e262c078403f802614f201ec36b0a361a9c33889490a25004e25f801309762c92009c4bd097600f4237803d00d600fc00984bd095e12b425d82c708d2112c10687c8807b00f403b806d0f7a1fd403c807700da1fd401f8013097a12bc25684bb117a3842036c013097a12bc27e84fb00fe367c036815a80ff004c161807f007e033203fc0130aa21e843ef87ef007a1efc27e84fb05fa07043ac82f3033e199a03bc4bb097e0e3c25e84bb010501ae25e84bb00ee01ac03f80838d6e1fd203fc6a100d70a5401f80770fee00f43de81cb0efe004c25e84af095a12ec04182c50fca1f6c3f5807f08d2109422588b5023601aa041c077010501e60bf879e80ef01dc01f8013097a12ec03c8dcd011a023c14a8d6f07b2267c01f803d0ff21e043df87ef0fce1e4408781cb060e01fc18185770a71023e01f8dcd097a12ec357808f0fde1f9c14b87de811b02241f38c2a80f3004c16386a080ef004c03b8c3100f2020e3fa803f0fee1f946e680a080f3004c03b8089058a00dc0094077802612f425d808300ee01e401f84bd09761f9c6e6899e810700fc0418dcd011a1fdc3fa80a1884e1c3a046c4bb097e0e3427a83f08107004c25e84bb00ee01e6163846e80ef13d41f587eb0f1e1c1a01fc013097a13f427d803f0046056c61e806d827e245201fc06d007e374a036c01309fa12fc1cc84fb007a13f403681c1007e12f425d8356807f097401f83c309220fb201fc03f097e004c27e837e80db1544009403f80ee004c036807901060b14161803f011a11dc3fa408d897e12ec136403f897a13f427a84bb097e13ec3b6850b08b600fa041c077097612fc1c68077097e020c04680a10fd61e3c2f740a1897e0d6c1ee86f0811b01e425f84bd09761db4705803e81071f6c1ee870680f312fc059406d80ee12fc357834100da34843ed84bf068212f43f5878f055a1bc4141833280db01b40094077802613d41f88c3107dd01b6044853680870aac3574013802601b4021808300ee01e404687430e6a1cdc0e3807f097a056c0cb842510aa093c660854f0ac607c2046c4bd097e05dc1768763019e1e1203cc013007a010c03680830f761ec43d287b7084a00f43dc80a10a3e163a009c043010600f425e84bb00f2056c09f81ab032e30f400980bd0f761e943a887b7011a30d417987bf014a1ee205ec079027e30f400984bd02b6065c0d58043010612ec05e818302ee1eac3a787a70f5a30d417980a50f5102f60418079035604fc61e8013097a056c0cb804309761d0c39a872d0e7e023461a82f30e8e02943a04079808601de03b807902161cca03cc17d11c501de01e8739018a1e52036c043007a12f425d8469133e04943a34043807a12f425d804308d2267c64b87470f7e02f401e84bd09fa13ec09e81de808712f4036815b008604e43994043897612f40368121049e056c03c80bf084a020c021843908de01dc14a80db0fc501de01e808300ee109425e84af095a12ec220846f052a0b2c1b7811f02fa1e8a08fc1cb02fa1e743cd80a1116a163c2c5851d0b3e07c42d38307090e0bc41e3812918fd01b60cb8079017e109404184bd097601b43a3843908de1d243a181cb052a1d0403f873f0596028445a836f0b1e162c28e859f03e2169c183847f05e20f1c0958c7e80db01e405f8083097a12ec03687e30fce10e423787e9052a05f43e2879d0782082410687d50eae) (q (ReplayFast.packedGroup 6 0x2860528077033e06a424481d517521ba410f80e3036500760cf813b051201dc19180a5003a028209dc0a500ee067c0a08609005204ec03b801d0359050607180a500ee067c12e84cf02820074192819f00ee0294071814102b204f40fb825d1092005c13586b08283353409dc4c304ba230c5ab81d081c701dc12e85e90bca15a40cf80e3040e052c2e381a881c7038c03b819f0146074c320818f0da608c40a040e3814a01dc0cf825d1ac6197c269818f060a1902052c19f003201dc4ea863e80ef067c0718077014a1abc00c807116ba09742f485e3168617940b0827f05c21b72038c14900e1029603b819f1512038c025814b0986097400e8b5d014a23e400c407780ee038e0cf805103561c0409d848904ba17a40718191035e062434741af898614820c8c0510ced01de12e85e90bce197c0c8870100ee33c433340778e02197c12e85e90bce33c40c480770d1906460cf8191009506ae0d7801d035602860a5825d0bd21794050819103a506be0d7819f091207542a884c10842171c0d9c4cf03ee0884335819317122e520d7c19f0356133c078c20f033e122412e84cf003a0c9440480f11c4606b60cf825d099e027c1c7897e8357067c1a281ab06d606b409d8305031d06b602484cf175e207c0c541ab833e012c0a5825d0a95067e284870a831f133c0c781a8832303a40aa409b8c46026a0c7c48900922f120c5c04902cf12242678d970cf21abc12e809f08da08841424155846a0c845f5413b899e012409d413198c61c02090c1ff095502361d38700810334f4380403d99c21c0201dc70b00331b9c2458233029200f4098808118ea09040d28dbb0afa062c23680dd190a006401d8097118e0232040c149091608cc0908d8f044209ac2368080824305240aa8983031e059c2658ddf033e09e4090418f8d5e05240aa8983079a2fb40b3819f066a09ac466413188662a240988167891608cc2898b9882632a242198049029208cc01e8c75048236ec0c580dd026202363808bed011a1b7c2d4839a811b2fb4380860d0bc6179c5a1808d1bb60b5436e4141848204c636289c4811b1c045f685b316a500f60a48233007a31d41208c9702ce12cc59640818d5e02343768093072100f6245814902aa08cc4e4803d038202042a882210cd5020621986af003e19ac42084e5028100f62458191031e243c0a48155130608cc6148bf10d7200f4219819f0d5e0b7c29d850d0102314c5f68b9f09c21c7201ec48b029206440c786b903da055411989c9130604c401e8c068263012c65581ab1512307c09841ab88da16a428a41918466379449f4155891608cc0aa81911b3a31d4109419f86ce08cc603835f1bbe138c452414982921a9a0bbc6af02a20a040bb8be5108d05de0a886af08ba0a0452f817702a21abc1408407036a29020ccc4350876013a0bbc6af005a05441408177108d06565718add072a27320c6c061000e06520bbca5b054e29720b4c48d0a59057628c85888283098444382470e26302414c85b48277027c145412f8cc61c02095c6930e1d004e00986e48253004c0dc412580261552090c0130a49047e00984b0823b004c2d1411b80262e3a087c013080900ae009802a8217004c66140f18026117a076c01311d103ae009832881cb004c2a940e380260e8a070c0131bc5036e0098b1c819b004c52140c5802614aa058c013198d02b60098c508127004c68f40698026308a02bc0130281013e00984b88093015c02780690092151c0904049818a02b40248069009e015c0908385076a056c1968701012608341e68bed01620d2a049c15b0e0207dc1e68bed0162024a062c04900d2013c02b8121015a38341978ba1070a1aec6a78d7880d3013c03440ad809e02b4034c433044201a2056c05700920cb4027832f024238341c283cd015e00c40ad8701015a02c440d8ccd018a2fb442780d514cd03164ef89c1072a276a058c1f70cfe279c1e2883713d102b602b8049009e04841c28daa8127213c51c81771445013e02b8049065a285c049804f06da31ac02387010146056c056825d016219fc30b83c5067902c61e68bed003a299a056c0c50e520b24686404f942e024c02b8049065a0c9c1b7804f016203140f58231062e15844cf8bbd015902c60248057065a011a056c3cd02b60b2432685a914d1013e02b85bd142e0124049899f065e0c9c1218c6301620b04618805702b60cb43058495019a08e405680db01c606bc2ea8c2d18a60b6c02780110a0605a413240db868a041417a83ac819b0d1463180b1112a3652058c0490582015c049815b000e30ec63a81e71712214a049c0490162024c304802716aa0b0417f40b18e120b046f3409380260124197803100d20c9c12184890982285c02b832d02b2262c09e841f0582349c1b38c6b10520f341b480650932024c32685a9104a22ac06a8a1481270f3400e8bed104901a626080490ab60b041b383090e11015e2468049065a015c03483850026144c628406998d601a44f087fa80d317243304057846e12340248327065e36ec0758c75031e06442ea80ed01c21aec5138ade809f22a44de80c91425012602b848d05fa154402482cb070a0b34234835f016236ec00980570092123417e855105960e1416684690702144428981b28093012402b848d05fa013c2ba8cef0d76) (ReplayFast.packedGroup 6 0x377c00642419b1e003211fc1a5185108e62f6800c846f2da40064231870e0032116cb63001908ae273800c84431384006421f8a1a003210ac4db0019084e26c800c841f132c00641ff899200320fdc385001907e60d2868e83ef069434641f5834a187a0ddc1a50d3106c60d281fa8313069434d418188c200320bfc465001905f60d281f682f7119c006417989ca00320afc4ed001904ae275800c8227137c00640fb89c60032009c00d016a00c46f4884b10da05fc44f84db08ca060c009800d08ca325c2db81b6816b0034233843301f610f40d2800d016a227c425817f10da076c0fb8c1718b215ec35140b58aca018405a82030132201a07dc00d08ce03ec0c08a1f14ca212c0bc818881f700340d2843308ce03ec0fb898b016a04aa07dc00d022608ec219846701f60e64095c89f10ba05e443640fb978e03ea089c00d086602ca07dc00d036208ec08980fb05d9044e0068433189503ee1c282d081a7034c01682cc81a7003401884e5005a069a02bc00d006203ec09584e508ce05f402b83f702bd015e00680d312ea07d44a9817d025600c426a84db02f6002c0078057027e252c1cf897312e2249c4bc8ccb00f6044c18681ba81a7003409581f901a6204a0fcc00d02fa03ec09584670046057c00680fb025605f4232813f129611c424a897c83eb05f40fa8c0d102507d6006812b01a7034c26a417d927605f44a9800d034a03ec095846508ce34dc0a8806912f905f600681ed127607d407d812b08ca05f40b88813128a325c2a881b683eb069400680fb0256119c0fb895300de056c0a8893a830706940a8806e82af069434a412b834a25ec07d818312a6055c095892702661a42095c70b08a604ac383418382f2060c0bf8945102622f449d412b825600320f9c3c50e0905ee0068e0d01f700344b880fb12f61354175897281f705ec4a9897101f6387c409417b82fe24ec4b880fb04d6204a0abc1a502ae0fec6c881f682af06940ab881312f607dc245854902f625120abc1a502ae021c0fb848b0846008c6ba4157834a07cc0ab848b03ed07ce4bd881301f625c20f8c8cf00190646006844d1ad605020c7c1a50d2106060ba8aa1030205fc42e8189978e175a0bac17502e605c444f8bc71591034e06a80d3124d03461bb806d0311033e6c1800c812f35243a5406b834a084a025c04b02b500c6035803107bd01ae00681a5006221ec4f880d5019e27ac579895f070a02546408601148a2f240be8aae806327c40188af3019603444d3860512bd00c600681f103e615441c281f50322257c01080b51b2602cc01880971bde018c32e8603031e01aa0fac00d034a07c41c281f30aa227c43028ccd12be04042f7813307c907ce00681eb070e07c665c8035006e257c002805f018206420f5ca9d0019026e006836f00ee1134272809b08ae05844f64131997204c20f4c1a517f1024e0d281d3012506be03684a481f303e446c81090e062462073c1af01cd079e07c88d902c21ff20f2c4c70e1d0566408815912b5063e16e818e83bf0f1431d41d9991a0cd2072c0e50669016e0ec805b027622320ecc89d01f62c820d7c1af0329024e34a85f6808302a41ac80408117022c04941d790e628fc0be8aa8835f20ac0b081ae83ab13bc5008a0d0bbe281a0e8c00d08660cd20e5c2330395073e65b800c83970034286838306ce014c5a581c7801a14346c18dcb033506ee2c58532837336b4465822c836b21f4570816115d506ce4eb813d16d906be57689cf072a2b9a0d6c1ad10ea056456d41ad8bbe052443b40a7814e25620d2c1a5001906ae44c8395113906a60d48ae901e221da0d4c29f020e21ea0cfc4f3168e08aa0cdc3ef09a203ba074c27701d1063e0c78af0814f20440b0895a814301b405080a70c4106464d380c313e1063e57a839513a1051e6e4814683170a541464189857e1aba0b3c2a10d5d058614e86ae82b30a8c3574149855e1aba0a0c45d0d5d04ee15686ae82130a6c35740fb856a1aba078c2b90d5d03be1c983d681d30e4c17140e787561c02071c3a50e0102960748700805703ec01540a185021aba04fc0b30c3a18cc494409b93de1394503407783361aba038c2cf075d0036006871080d7039c380406989261c9a029c3450e01012e00f8b610211007634381ef0d350036025801d06a20034284803b008d0076025801d033e014c63a8dbb01de063c304813f15bd014e029801d033e31d41188dbb048208546e28d85043a12cc035821e80a7012c1a885090075012e0cf809f003a31d4118804b033e133c64b80b303a60f8c03881a900a6122425983fd047e379c23685bb00d20aec2ec8ba9163d01c60e9860d0bca15a46b24053899e026c0d4404b833e0034023805100e218342f18b430bca05845ae82e10e1d0076267800d033e144c00e8027891602b200ec00d004e00741748e131aee011c2408618803b009c00e865e804f09740068d63004e012c1ce8c63008e0ee2025c19f04ba358c013804b029618342f285691aa9009e006839d003b062c0cf400d84ba130c03b80a5003a003432f84c4801b0074052819f01c607dc03b8489014203c40ea832d0b8201245d4802700a6017c03182e5001a153441b80c1106503c60cf80e302cd02860cf84cf01422f6200ec077003a06a40cf84cf0276063c078413b803a)))) (q (q (ReplayFast.packedGroup 6 0x21401082c100620b1c0c9804b134a268c086882101e603142db801b11a1012e01c8067010a00440fd820f00420b0401882c7032603240868821138e21dc07980c50b6e006c4004021801a186c28080c90186021c02780210095021e5d18880810b0214060812303420912042c20f00ce101c04e811a810313e431386bc80fb004403ac1fb012501ae1078037006a0184003800502de2f7201cc0110716019c203803908d6003427c81e3174e002201cc0110716218c0338407041e0dbc05f846b0326003427b84f90486086c1848c9700d600e40dc40678e161c1c387801100ea07ec0c78133005e019c24981e500220dbc14980530102090c666819280eb00441c5839d0dce063c099817b00220dbc21f80a906b215042bc80d704aa2d7405d823d18ba19c2033c8350c0600da02ec9a513de030c4ad4059891a151202bc1611559013e2a880210a45002600881fb003e32e401b8035186204c402f8063000a00240188dd711aa015c03e82f88097055c48f404384d6029a011c0110462026c017886704a2063a008c043010a05ec025400f8a6a2e6c4c58023001e0042025c04b02b605f409c82851459012e0258067041e057c021817b00b20174087821a8097013c02e804b034e08fc0ee8244809f017402180590096013c043870e8097013c04a8043041e057c162804b0061013e0218059049e01d2025c043041e016402e804b032615cc027404b8086016402e801503d6012c302836d01121bc4054896512b610b4387409583d601740a24075841e057c021817b00b204ac27c84f700ba2fd460589230251010e107812b03d601d4021408987c20f6c4f9405d812a017413b82791801017604a805d041e04ac27c84f702be07ac04481b280bb083c0af81eb192e01740bf8042812b083c0f5812b02be012c27b84f9012a325c0bf804304ee09e412c88ef035102560df81bd117a09dc13c88ef192a00c40bf80e0811305ec0214087802a07840e2842d19ad01ce24986dc80b305fc11b40438096016419a8031053e010c56d405980b2012c039801f053e0bac0188aab01120cec1428311187101ce02c804b15b6010c5f2803080b30164025c09503fe08dc095817f09ee021c02580311b1a06d2025c1ff025613e427b823702fe098c0398ab1003e012c52381c10305021e04a823702fe07fc095807584f209b40188075010e2d8400f827a812b1c3c24a849315f50216107815e80eb0384039cae1029221f202cc05910ee01d456d405985d6041c43a4027804e0164023815703a9009e01384f7044228ea02cc21f07d5003e5d2800e80af192c03986288053015c04a80cb0519003e1d780b508d60ffc003800b18aa003c074806300be090c02980ef0052013610f83ee8053011c2cd833500b1003e1d780b508d60ebc05a805f0016001c62a81a7010a03c4007842100520cd40268def03360292026c007001631540078421016a0ebc0d380f100520cd41f784ff01d2002c00380b7009a089c1148143024a0854335404d83d6074c10485d8801f02d41d78063001e069c078808507fe001c0058c5501d2017c030813f083202c405b80c7009a126c12082df01c6088c0f3861903a607d40f7895081c704fc1f7822f0742090a063c063034e0ebc20c81d9041e018c007807d0016001c1d781a701e2106405880b7027e0f4c09580e3045e082c06340f187fe001c0058c5500c6017c27b84f9043e084c21081d9170a0f4c023827481d302d41d7846b07fe05f2070c0f1053e21da069c22b002e08b2065c161050102d60b5805f001602d40608d2a816b05ac00580070b5e31a40318bb4812b0bac03a886a80af21a45608107158500a6244846a804313e41cc401381a6015c01480130092025441180211075025601880950c0233345eb801700ce20b404081ab02160b72010c1fb0196226a009c02903f60124009805701a602d40188565178e2eec2a88605002e033c031821d0042310c2f8815b01c204fc11d81bd00a603a427b83cf04722fd407f8a11141611c44f240ff81fe070c13980cb05f503fe59980cb13710086009803100ae005c014860503f608742a880cf00422f1c082823501fd04160fd866081ff041411281b7008d00a602b80290166154411a8aa28053004c02b80d302ea217405a886d02e2212c0148c430c4a35240ad8d450b0604d409f888901e603fc4328451100505d6009805701a602d40ba817f04f20f4445082ed10960544034417590ba02d40ba82ed1095027e0188a6502f2298a009c0570062004c010809f0166364c10182090b21027e0188057002615940308209013e325c0b78ded0855027e02b81fb004205ac6d0401380ae034c00981fb113600c41068823019620ea009c013013e05fc166409f83b6080c0b7408b834a022a041c1a5013d00760d2801c801b020c0064187830e00320a3c14700190a3e2ee800c851b127c006428b8b0a0032144c5fd00190a160d28836850715fc006428187d2003213fc34d001909ee0d28878802f069400b406f834a01ba13cc1a517e109de0d28bc884e320c4006426384c60032137cb35001909b60d2880484d3231400641fd83fa0032133c1a5117109960d2848484c310cc006425d9192003212dc1a50cad09660d28bc2849f069469b424991ae0032123cd6b0019091632d800c8487) (q (ReplayFast.packedGroup 6 0xea01fc0090016186200dc235174e0e5c00d815b108100ee004817d0cbe15ac1de83b116ae199c04780a5046a2e9c0a68155108500e60048031041e091c1bb802f043e00fc11982410a7611ec2b583bd16ae1b6403f814100da223a019c3bf025a0102018c00900521bc410f820f048e08ac1b7802f0062002410f803f007610dc0a086aa8063002410781e90ce60534103856d0ade15a42ab85430af2061406c825302c6157a014c01f00120f641ce813306e616fc1ac80410af200b470b8b6f03da08f409780b30bfd009e00484ef073a00bc02086e6804b05040d7401f8dce002600f8009028d007e0148031004a007c019836a804b00940ab8029004e00e4502810913fd00e609d816713f9009e0048a0f1412177c50140258012009c01284dd006300240188029004e03940048076805300240fd802701a500960fd80d2803f009c00484b5045607ec0128081003e00240184025803e014c00484b504921074013822b06ca07ec11a80e51256073401c401f803e009c00484b5045607ec67e401f804e002425a822b03f62f940138009096a08ac0fd801f06ca341446580530492107407c81df00b50026022836d014600240138239008a0d9c0128117046a02bc02b804f047a00a40a580470012009c11c81e50a0e11243034047808a0d9c02980090092009c11c82611a861134034807307660802014c009009209845a7848e804b01141b3834917ce011c0048049004e08e421583b5034e0094032824d066e05bc0d1821c804b01141da81a700120d9c0298049004e08e405f819b04ce0ce40b78290801301140428025089a009c02f800904da00a419a803f050900960428045004e0094004836701ca014c03a804c804b018c0428045004e009412f860110c60022012c085001201f403880630856009c0358b3d1196009419a8715007e13fc5c04071808a009c0cd807080fb0214031842b008e0114226802700ca093410e816f04fe06c42f880090052218c0e5807c80c701141b6405f808a017c03188df00990216022831e8103083c1248be500ef055c03b407d80de054440d40758692009c20e831301de049c5eb81c71052225c0b5813d0e12073a038c05300d701141b3405b80b62ce459081091655016e02d813b02ce2c6a02dcb270bbe2cc201cc05b056d009e01384f7009200e4296804b00e1009e013870b0096087c27b803904c228ec0e882b0804f054401c86cd0906009a033c0a306b60db40f4405d9086154406f88e5146a28c46998a3280b304e422c806e804f0db41b380a300a60ecc6864005804e0012014c0290009015e144800480ab0a0c002404f970e0012025c2210009011e10a8004808b05e400240438416001201cc0fb000900c61668008805707e40f48e02804707bc3394021805e2054407837703d1006e00282351b89005e1bb86e6802b154427f8aa2802301bc09683bf00222dec66780fc8023087c23d80ac801b1b9c1df812d04ae380c2bc85690b4a04dc385400b800a02cc00b819703a6063c005817d03de00340ad8139126100360cb8187005e203c00f8035006e09ac0c684428017063c0e980b303de065c0be81571239002600281a702f21032002c00904d20044118800d014600140058b7d19aa01ac618828b00be00c4060801500ba177c09c8a40802b0044118826919aa028c138802102d2011405086328017003405188210012004411883df07ce00340518271199a039c2c3810103a5001600680a3001209c40088231043e001401a801503fa002c0c981ad199a00c40e983e70202039c17a80548017002c10780cd1726047200ac0110462001401a8d49002a19ac12281dd047e0f7a00ac011046209a42358005006a028c107816d086a00ac04e8820801b002413480110462006c2358015001a02640cc867c801b004400482710036003400a82ed016608c465c823b0b6e0f7c04585fb004606dc11281d6802b0044118826908d610940218933002a007c618800112b625640a78030802b24cc0088231102203d40b9827904ee005447781590061006e006800904e20044118821f03fa01ac34f80b3014d00360048271002208c410f817d007200340fe806b0036080c45285db084219ac1ef848911ee05ba01cc0110462101c0ad802f02a2004411889331972211200dc17d050a2532006c011046205f4037894d1972219c02b8aaa80130034004801b0022055c04d401b80fa003601c80090036012c02783df10c6011c02c8435001a13e435f4059841e03b2023c20f008d013e01c820f0431012e01c820f033a006c0bf800d002207ec01c820f01020862023c11501d900e600d803902fe011c00482cc808f004401c801b02fe003427c84f703f6085c107824b049a175435f8c2d1b8208fc02584b7080236c4023808d0a7e04a41e08225032a006c0bf8217001224444d480f7081207ca025c01b02fe2ee408c40398036004401c833501ca044c025816b04da013c25b8119154a00e2027c0bd08e60164023404b803600e407284f91b82048c35f403987be002600d800909ba00440fd817f009e0032004c01100ea0044004838a8043268c4ac80c313d9006e1078067080e025c0428193041e00e400881fb00ce008416382c10062012c4f689ef021a208407980c50b6e006c46e404b802200e403381fb041e) (ReplayFast.packedGroup 5 0x1682001c00b0012000c00b400b801200640228001000600bc005805503e202cc40a80a9003d002e00480030002003c059801f03a6002a007c00300320114028807f0775003600480f30166006402286e70026003c006871f06e6020a006c009002603cc059800f0dce0044006400f80121b9c055800e800f0ddc003400f80060064022842509260ddc24a898080170064022815707f224a2000c0090002002c33b4007805e00ca000c0230926109400080070032000c2268045175a0ddc00740078002008c009806f015200640be815b0272081c12e856900ba15e406a8256800300a401184930152002400c8045089a05f400184250056052c1bb802f000e000401088a7110e080c37f402b80120064022844d02fa000c2128377005e001c0008021109a080c4c585808053004c0dd40238052005400481f90926004c212839702b619bc0be80230dad00a600d802900121baa014c00903f2124c0118301047a19cc11a8079076604ba00dc0090d8d004e00f80a9002500560258018802700a4229815108920fd4009801505ae104413e828706a6081c2b384c70242006a014c1510a510056009845302a211241fa8015082209f414385ad040e15bc2d583610686006e30385d3092614142178431061a05940ae818a802b173c2e885ab0ae2357a009c45307ea01b4108400f805e001e003824f1c3e229a003cacd06160a32002c17f0031000e0bd8018800300040048019197205fc00e817b0aca028c22680b3002a197433280588003000400481e90032011406f80a90086000c0ad813906b9000e00481e9003201140bd8181000a0ddc00e8bfd09262602000c0190006001c162800f0aa2002400c817b02b607a409c80a90026000449b8d331271003e00c800702fe0074263817b058a00b4004806f03d2056c0c181c903da0064022844d13ba24f46bd8a5d013e298403d811104ca0a1c13e835506060df405c853102ca024428c4007801207a400c8045001e00d401b800706ee0184014801b015224f200dc171003500a600c804504a21ab200dc0450152096c4a3818102dd000e00c8045000627e4490806713ed0066004820f0032091c01480a90146074c017801b00fe31cc0048247043e1a7c37981910be5006e004820f0032091c01481d3043e02a40fc80a302fa19cc11a828f003611ec3638079076602940814019801200a405481f9073a17bc09980191c2600aa00cc0090052074c05481f90bde04cc01880190de500c6004839d03f2054423e8b7b047a356c09780dd078a067a014c18f006200a438340318062083c1238377005e00cc01c803f02fa087c10782470036))) (q (ReplayFast.packedGroup 3 0xec420a85d10ae2081c051803c801300642268025130a1112001c00f00120064022800b019e1134001802f02a6003411d801502ee004400d4009803211342e580090739005600a8009023d004e00486f6801b0024339400b8012002c3738003000e193a005c0150012002c00c804507e60c743738019089a01b41d48593005e0342005c009073a0024373800903a60092001c1bb0006002c00c8009002a07e4226817f00da165c07581f4801700040c44003801206ec0fc81f701520812000c0130002000c0dd40018006003400080130c9e08ec0058011802a036a005cd4300162cbc007c0090de5002e2e285f50c0e) (q (ReplayFast.packedGroup 1 0x4c1bb80070ca609bc0f8801d02fa0a32004c003003206040008723000600640c08001031204cc01340038e16000c0058019089a01b40a8800909e2) (ReplayFast.packedGroup 0 0x3000a000438740038012000c00c8181008a1134000802f0312))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20358 : (runProg 6 (evenMask 217) (s20358,get4 s20358 0) p20358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h93 h98 h99 h107 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4609 u43 43) u56 56) u107 107) u120 120)
  have u67 := (R (R (R (R Z4610 u43 43) u56 56) u107 107) u120 120)
  have u5 := (R (R (R (R Z4611 u43 43) u56 56) u107 107) u120 120)
  have u69 := (R (R (R (R Z4612 u43 43) u56 56) u107 107) u120 120)
  have u12 := (R (R (R (R (R Z4873 u43 43) u56 56) u76 76) u107 107) u120 120)
  have u20 := (R (R (R (R (R Z5162 u43 43) u56 56) u84 84) u107 107) u120 120)
  have u26 := (R (R (R (R (R Z5387 u43 43) u56 56) u90 90) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5811 u43 43) u56 56) u107 107) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5815 u43 43) u56 56) u107 107) u120 120) u127 127)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s20358 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6721 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R Z7464 u80 80) u98 98),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2547 121),Z3879⟩,⟨⟨(R u71 Z361 71),(R Z6846 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1724,(R Z7591 u28 28),Z1724,Z1724⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z7005,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u7 Z1981 7),(R (R Z7769 u98 98) u99 99),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R (R (R (R Z5793 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u20 Z986 20),Z7169,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2279,Z3633,Z6226⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6754 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7497,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2611 u98 98),Z5002⟩,⟨⟨(R Z436 u89 89),Z6877,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1824,Z7625,Z1824,Z1824⟩,(R u57 Z2940 57),Z5656⟩,⟨⟨(R u71 Z746 71),(R Z7073 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2052,(R Z7809 u98 98),Z2052,Z2052⟩,Z3337,Z5841⟩,⟨⟨(R Z1098 u30 30),(R Z7248 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2334,Z3696,Z6394⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6793,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z7523 u28 28) u98 98),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,(R Z2660 u99 99),Z5029⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z6893 u98 98),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1861,(R (R Z7705 u98 98) u99 99),Z1861,Z1861⟩,Z3018,Z5709⟩,⟨⟨(R u65 Z847 65),(R Z7097 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 Z2089 57),Z3433,(R Z6002 u99 99)⟩,⟨⟨Z1128,(R Z7293 u80 80),Z1128,Z1128⟩,(R u62 Z2368 62),Z3760,Z6530⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6816,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1650,(R Z7548 u99 99),Z1650,Z1650⟩,Z2694,Z5260⟩,⟨⟨(R u93 Z628 93),(R (R Z6939 u80 80) u99 99),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1921 u69 69) u117 117),(R (R Z7744 u28 28) u98 98),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,Z3115,(R (R Z5753 u43 43) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7133 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2159 u58 58),Z3531,Z6114⟩,⟨⟨(R u71 Z1167 71),(R Z7412 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2472,Z3854,(R Z6626 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6733 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1372 91),(R (R Z7472 u80 80) u99 99),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2576,Z3883⟩,⟨⟨(R u71 Z367 71),(R Z6858 u98 98),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1734,(R Z7595 u28 28),Z1734,Z1734⟩,(R u126 Z2815 126),(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z7042,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R u7 Z1990 7),(R Z7777 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5800 u43 43) u107 107)⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R (R Z7192 u28 28) u80 80),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,(R Z2289 u107 107),Z3644,(R (R Z6310 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6764 u80 80),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z7502 u28 28),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,Z2620,(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z6881,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨Z1828,(R Z7688 u28 28),Z1828,Z1828⟩,(R u57 Z2947 57),Z5666⟩,⟨⟨(R u12 Z765 12),(R Z7078 u80 80),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z2058,(R Z7823 u99 99),Z2058,Z2058⟩,Z3375,(R (R Z5860 u56 56) u120 120)⟩,⟨⟨Z1106,(R Z7254 u28 28),Z1106,Z1106⟩,(R (R Z2344 u110 110) u125 125),Z3712,(R Z6422 u99 99)⟩⟩,⟨⟨⟨Z289,(R Z6799 u99 99),Z289,Z289⟩,⟨(R u91 Z1585 91),(R Z7528 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2664 u99 99),Z5036⟩,⟨⟨(R u12 Z551 12),Z6897,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1865 u98 98) u99 99),Z7725,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,(R u121 Z3046 121),(R (R Z5717 u43 43) u107 107)⟩,⟨⟨(R Z859 u89 89),Z7107,(R Z859 u89 89),(R Z859 u89 89)⟩,(R u121 Z2119 121),Z3447,Z6026⟩,⟨⟨(R u7 Z1137 7),(R Z7305 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2423 u43 43),Z3776,(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6831 u98 98),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1656 u80 80),Z7565,(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2714 u84 84) u120 120),Z5266⟩,⟨⟨(R u93 Z635 93),Z6957,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1925,(R (R Z7749 u28 28) u99 99),Z1925,Z1925⟩,Z3119,(R (R Z5759 u43 43) u107 107)⟩,⟨⟨(R u91 Z954 91),(R Z7138 u99 99),(R u91 Z954 91),(R u91 Z954 91)⟩,(R Z2186 u98 98),Z3564,(R Z6138 u98 98)⟩,⟨⟨(R u71 Z1174 71),(R Z7441 u80 80),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2497,Z3861,(R Z6650 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6738 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u91 Z1384 91),(R Z7482 u80 80),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2584 u58 58),Z4927⟩,⟨⟨(R u1 Z395 1),(R Z6864 u99 99),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1790 u3 3) u43 43),Z7600,(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,Z2825,(R (R (R (R Z5622 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u7 Z713 7),Z7051,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2007 71),Z7789,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3306 126),(R (R (R (R Z5814 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u93 Z1054 93),Z7206,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R (R Z2293 u76 76) u107 107),Z3651,(R Z6342 u80 80)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6780 u80 80),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7514 u98 98),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,Z2635,Z5014⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6885,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1832,(R Z7693 u28 28),Z1832,Z1832⟩,(R u121 Z2952 121),(R (R Z5678 u43 43) u107 107)⟩,⟨⟨Z774,Z7084,Z774,Z774⟩,⟨Z2071,(R Z7830 u99 99),Z2071,Z2071⟩,Z3384,(R Z5970 u80 80)⟩,⟨⟨Z1114,Z7260,Z1114,Z1114⟩,(R u62 Z2354 62),Z3735,Z6450⟩⟩,⟨⟨⟨Z293,Z6804,Z293,Z293⟩,⟨Z1614,(R Z7532 u99 99),Z1614,Z1614⟩,Z2669,Z5045⟩,⟨⟨(R u12 Z559 12),(R Z6907 u28 28),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1870 u98 98),(R (R Z7734 u28 28) u99 99),(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R (R Z3092 u58 58) u64 64),Z5725⟩,⟨⟨(R u26 (R u20 Z879 20) 26),Z7122,(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z2136,Z3503,Z6058⟩,⟨⟨(R u7 Z1145 7),(R Z7357 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2450 u107 107) u127 127),Z3783,Z6582⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6837,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1663 1),Z7579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),Z5272⟩,⟨⟨(R Z647 u69 69),Z6983,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1935,(R Z7754 u28 28),Z1935,Z1935⟩,(R u62 Z3191 62),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨(R u20 Z971 20),(R Z7147 u98 98),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2254,Z3570,(R Z6174 u80 80)⟩,⟨⟨(R Z1206 u56 56),(R (R Z7448 u28 28) u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R (R Z2504 u80 80) u110 110),Z3866,Z6686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6749 u80 80),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z7491 u28 28),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,Z2599,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨(R u65 Z422 65),Z6869,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1820,(R (R Z7605 u98 98) u99 99),Z1820,Z1820⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u7 Z720 7),Z7066,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2019 71),(R (R Z7799 u98 98) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3319,(R (R Z5825 u56 56) u120 120)⟩,⟨⟨Z1077,Z7218,Z1077,Z1077⟩,(R Z2318 u61 61),Z3670,Z6366⟩⟩,⟨⟨⟨Z247,(R (R Z6786 u80 80) u99 99),Z247,Z247⟩,⟨(R u126 Z1542 126),Z7519,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2646,(R (R Z5021 u43 43) u107 107)⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z6889,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1836,(R Z7698 u99 99),Z1836,Z1836⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),Z5696⟩,⟨⟨(R u1 Z817 1),(R Z7088 u99 99),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2080 u120 120),Z7846,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3390,Z5986⟩,⟨⟨Z1124,Z7284,Z1124,Z1124⟩,(R u62 Z2362 62),Z3754,(R Z6506 u99 99)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6810 u98 98),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1633,Z7537,Z1633,Z1633⟩,Z2680,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z6925 u99 99),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1899,(R Z7739 u28 28),Z1899,Z1899⟩,Z3102,(R (R Z5740 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7129 u28 28) u98 98),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2149,Z3515,Z6094⟩,⟨⟨(R u71 Z1158 71),(R (R Z7401 u28 28) u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2454,Z3806,(R Z6610 u98 98)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6842 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1704 65),Z7586,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u53 Z2744 53) u61 61),(R (R Z5283 u43 43) u107 107)⟩,⟨⟨Z657,(R Z6995 u28 28),Z657,Z657⟩,⟨(R (R Z1972 u98 98) u110 110),(R Z7764 u28 28),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u126 Z3203 126),(R (R Z5786 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),Z7164,(R u20 Z977 20),(R u20 Z977 20)⟩,(R u12 Z2258 12),Z3615,(R Z6202 u98 98)⟩,⟨⟨(R (R Z1231 u84 84) u120 120),(R Z7457 u80 80),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u57 (R u53 Z2518 53) 57),Z3875,Z6710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6726,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z7466 u80 80) u98 98),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R u121 Z2548 121),Z3880⟩,⟨⟨(R u71 Z363 71),(R Z6847 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1726,(R Z7592 u28 28),Z1726,Z1726⟩,(R u62 Z2789 62),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z7007,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u7 Z1984 7),(R Z7771 u98 98),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u63 Z3231 63),(R (R Z5794 u43 43) u107 107)⟩,⟨⟨(R u20 Z989 20),Z7170,(R u20 Z989 20),(R u20 Z989 20)⟩,Z2280,Z3635,(R Z6294 u80 80)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1476 93),Z7498,(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R Z2612 u98 98),(R (R Z5003 u43 43) u107 107)⟩,⟨⟨Z440,Z6878,Z440,Z440⟩,⟨Z1825,Z7627,Z1825,Z1825⟩,(R u57 Z2941 57),(R (R Z5660 u56 56) u120 120)⟩,⟨⟨(R u71 Z748 71),(R (R Z7074 u80 80) u98 98),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2053 u56 56),(R Z7810 u98 98),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3341,(R (R Z5844 u56 56) u120 120)⟩,⟨⟨(R Z1101 u30 30),(R (R Z7249 u28 28) u98 98),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2336,Z3707,Z6398⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6795,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u93 Z1581 93),(R Z7525 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2661,Z5030⟩,⟨⟨(R u12 Z547 12),(R Z6894 u99 99),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1862,(R Z7708 u98 98),Z1862,Z1862⟩,(R u63 (R u57 Z3019 57) 63),Z5710⟩,⟨⟨(R u65 Z849 65),Z7098,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 Z2093 57),Z3437,Z6010⟩,⟨⟨Z1129,(R (R Z7297 u28 28) u80 80),Z1129,Z1129⟩,Z2401,Z3762,(R (R Z6538 u28 28) u98 98)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6817,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1653 u80 80),Z7557,(R Z1653 u80 80),(R Z1653 u80 80)⟩,Z2695,Z5261⟩,⟨⟨Z629,(R Z6944 u80 80),Z629,Z629⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z7745 u28 28) u98 98),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3116,(R (R Z5754 u43 43) u107 107)⟩,⟨⟨Z917,(R Z7135 u28 28),Z917,Z917⟩,(R Z2161 u58 58),Z3547,Z6118⟩,⟨⟨(R u71 Z1169 71),(R (R Z7413 u28 28) u80 80),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2475 u64 64),Z3858,(R Z6634 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6734,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1373 91),(R Z7474 u80 80),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2579,Z3885⟩,⟨⟨(R u71 Z370 71),(R Z6859 u98 98),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1735,(R Z7596 u28 28),Z1735,Z1735⟩,(R u126 Z2816 126),Z5592⟩,⟨⟨Z705,(R Z7043 u28 28),Z705,Z705⟩,⟨(R u7 Z1992 7),(R Z7778 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R (R Z5804 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z1023,(R Z7198 u80 80),Z1023,Z1023⟩,(R (R Z2290 u76 76) u107 107),Z3645,(R Z6330 u80 80)⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z6769 u28 28),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R (R u93 Z1497 93) u125 125),Z7510,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2623,Z5010⟩,⟨⟨(R u26 Z459 26),Z6882,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1829,(R (R Z7689 u28 28) u98 98),Z1829,Z1829⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5669 u56 56) u120 120)⟩,⟨⟨Z768,(R Z7080 u80 80),Z768,Z768⟩,⟨Z2061,(R Z7824 u99 99),Z2061,Z2061⟩,Z3378,(R (R Z5866 u56 56) u120 120)⟩,⟨⟨Z1108,(R Z7255 u28 28),Z1108,Z1108⟩,(R (R Z2345 u110 110) u125 125),Z3713,Z6430⟩⟩,⟨⟨⟨Z290,Z6801,Z290,Z290⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z7529 u28 28),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R Z2665 u99 99),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u12 Z553 12),Z6898,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1866 u98 98) u99 99),Z7727,(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,(R u121 (R u91 Z3048 91) 121),(R (R Z5718 u43 43) u107 107)⟩,⟨⟨Z864,Z7113,Z864,Z864⟩,(R u121 Z2126 121),Z3449,Z6030⟩,⟨⟨(R u7 Z1139 7),(R Z7322 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2429,Z3778,(R Z6562 u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6832 u99 99),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1657 u80 80),Z7566,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R (R Z2715 u84 84) u120 120),(R (R Z5268 u43 43) u107 107)⟩,⟨⟨(R u93 Z637 93),(R Z6961 u28 28),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1928,(R (R Z7750 u28 28) u99 99),Z1928,Z1928⟩,Z3120,Z5761⟩,⟨⟨(R u91 Z958 91),Z7140,(R u91 Z958 91),(R u91 Z958 91)⟩,(R (R Z2187 u98 98) u110 110),Z3566,Z6150⟩,⟨⟨(R u71 Z1175 71),(R (R Z7444 u28 28) u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2501 u110 110),Z3862,Z6674⟩⟩⟩,⟨⟨⟨⟨Z35,Z6743,Z35,Z35⟩,⟨(R u91 Z1387 91),(R Z7486 u80 80),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2585 u58 58),(R (R Z4928 u43 43) u107 107)⟩,⟨⟨(R u1 Z398 1),(R Z6865 u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1791 u3 3) u43 43),Z7601,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u63 (R u53 Z2836 53) 63),(R (R Z5629 u56 56) u120 120)⟩,⟨⟨(R u7 Z714 7),(R Z7058 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2012 71),Z7792,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3315 u120 120) u127 127),Z5817⟩,⟨⟨(R u93 Z1060 93),Z7211,(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2295,Z3653,Z6350⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6782 u80 80),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7515 u99 99),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2640,Z5015⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z6886 u80 80),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1833,(R Z7695 u28 28),Z1833,Z1833⟩,(R u121 Z2955 121),Z5687⟩,⟨⟨(R u12 Z777 12),(R Z7085 u28 28),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z2074,Z7843,Z2074,Z2074⟩,Z3385,Z5974⟩,⟨⟨Z1119,Z7261,Z1119,Z1119⟩,(R u62 Z2356 62),Z3737,(R Z6494 u28 28)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6805,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7534,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u20 Z2670 20),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u12 Z561 12),Z6908,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1871,(R Z7736 u28 28),Z1871,Z1871⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5729 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),Z7123,(R u26 Z882 26),(R u26 Z882 26)⟩,Z2138,Z3505,(R Z6062 u28 28)⟩,⟨⟨(R u7 Z1146 7),Z7368,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2451 u127 127),Z3786,Z6586⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6839 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1666 1),(R Z7581 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨Z652,Z6990,Z652,Z652⟩,⟨Z1937,(R Z7759 u28 28),Z1937,Z1937⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5776 u56 56) u120 120)⟩,⟨⟨(R u20 Z973 20),(R Z7153 u99 99),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u12 Z2255 12),Z3610,Z6178⟩,⟨⟨Z1210,(R (R Z7450 u28 28) u80 80),Z1210,Z1210⟩,(R (R Z2506 u80 80) u110 110),Z3868,Z6690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6750,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 (R Z1391 u89 89) 91),Z7492,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,(R Z2607 u98 98),Z4981⟩,⟨⟨(R u65 Z424 65),Z6874,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1821,(R Z7608 u98 98),Z1821,Z1821⟩,(R (R Z2876 u120 120) u127 127),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),(R Z7068 u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2023 71),(R (R Z7800 u98 98) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3321,(R (R Z5829 u56 56) u120 120)⟩,⟨⟨Z1079,Z7222,Z1079,Z1079⟩,(R Z2319 u61 61),Z3689,(R Z6370 u98 98)⟩⟩,⟨⟨⟨Z267,(R Z6788 u80 80),Z267,Z267⟩,⟨(R u126 Z1546 126),Z7520,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2648,(R (R Z5022 u43 43) u107 107)⟩,⟨⟨Z493,Z6890,Z493,Z493⟩,⟨Z1837,Z7700,Z1837,Z1837⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5699 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),Z7090,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2081 u120 120),Z7852,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3425,(R Z5990 u28 28)⟩,⟨⟨Z1125,Z7286,Z1125,Z1125⟩,(R u62 Z2364 62),Z3756,Z6514⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z6811 u99 99),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1637,(R (R Z7539 u98 98) u99 99),Z1637,Z1637⟩,(R u20 Z2681 20),(R (R Z5249 u43 43) u107 107)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z6930,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1902,(R (R (R Z7741 u28 28) u98 98) u99 99),Z1902,Z1902⟩,Z3106,Z5741⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z7130 u28 28) u99 99),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2151,Z3521,Z6098⟩,⟨⟨(R u71 Z1161 71),(R Z7405 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2459,Z3823,(R Z6614 u98 98)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6843 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1718,(R Z7588 u28 28),Z1718,Z1718⟩,Z2772,Z5286⟩,⟨⟨Z663,(R Z6996 u28 28),Z663,Z663⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z7765 u28 28),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R u126 Z3204 126),(R (R Z5789 u43 43) u107 107)⟩,⟨⟨(R u20 Z980 20),Z7165,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2259,Z3619,(R Z6206 u99 99)⟩,⟨⟨(R (R Z1233 u84 84) u120 120),(R Z7459 u80 80),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u121 Z2535 121),Z3876,Z6713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6731,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z7469 u80 80) u99 99),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R Z2556 u117 117),Z3881⟩,⟨⟨(R u71 Z364 71),Z6854,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1729,(R Z7593 u28 28),Z1729,Z1729⟩,(R u62 Z2790 62),Z5301⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z7038 u80 80),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u7 Z1986 7),(R Z7772 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5796 u43 43) u107 107)⟩,⟨⟨(R (R u20 Z991 20) u28 28),(R Z7188 u80 80),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,Z2282,Z3641,(R Z6298 u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1487 93),Z7499,(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2613,Z5004⟩,⟨⟨(R u12 Z444 12),Z6879,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1826,Z7632,Z1826,Z1826⟩,(R u57 Z2945 57),(R (R Z5663 u43 43) u107 107)⟩,⟨⟨(R u71 Z749 71),(R (R Z7075 u80 80) u99 99),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2055 u56 56),(R Z7813 u98 98),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3372,(R (R Z5850 u56 56) u120 120)⟩,⟨⟨Z1103,(R (R Z7250 u28 28) u99 99),Z1103,Z1103⟩,Z2339,Z3708,Z6406⟩⟩,⟨⟨⟨Z287,(R Z6796 u28 28),Z287,Z287⟩,⟨(R u93 Z1582 93),(R Z7526 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2662 u99 99),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u12 Z548 12),Z6895,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1863,(R Z7714 u99 99),Z1863,Z1863⟩,(R u57 Z3020 57),Z5712⟩,⟨⟨(R u65 Z853 65),Z7102,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2115 121),Z3443,Z6014⟩,⟨⟨(R u7 Z1132 7),(R (R Z7299 u80 80) u98 98),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u63 Z2404 63),Z3763,(R (R Z6542 u28 28) u99 99)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6824,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1654,Z7559,Z1654,Z1654⟩,Z2700,Z5262⟩,⟨⟨(R u93 Z631 93),Z6948,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7746 u28 28) u98 98),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3117,(R (R Z5755 u43 43) u107 107)⟩,⟨⟨(R u20 Z921 20),(R Z7136 u28 28),(R u20 Z921 20),(R u20 Z921 20)⟩,Z2166,Z3550,Z6126⟩,⟨⟨(R u71 Z1171 71),(R Z7429 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2477 u64 64),Z3859,(R Z6638 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1375 91),(R Z7479 u80 80),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R Z2581 u58 58),Z3886⟩,⟨⟨(R Z386 u80 80),(R Z6860 u98 98),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1787 u3 3) u43 43),(R Z7597 u98 98),(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R u126 Z2818 126),(R (R Z5605 u56 56) u120 120)⟩,⟨⟨(R u7 Z707 7),Z7044,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1995 7),(R Z7780 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3302 126),(R (R Z5805 u43 43) u107 107)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),(R Z7200 u80 80),(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,(R (R Z2291 u76 76) u107 107),Z3647,(R Z6334 u80 80)⟩⟩,⟨⟨⟨Z141,Z6774,Z141,Z141⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z7512 u28 28),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,Z2632,(R (R Z5012 u43 43) u107 107)⟩,⟨⟨Z473,Z6883,Z473,Z473⟩,⟨Z1830,(R (R Z7690 u28 28) u99 99),Z1830,Z1830⟩,(R u121 Z2949 121),(R (R Z5673 u43 43) u107 107)⟩,⟨⟨(R u12 Z770 12),Z7082,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z2067,(R Z7825 u99 99),Z2067,Z2067⟩,Z3380,Z5954⟩,⟨⟨Z1109,(R Z7257 u98 98),Z1109,Z1109⟩,(R (R Z2346 u110 110) u125 125),Z3715,Z6442⟩⟩,⟨⟨⟨Z291,Z6802,Z291,Z291⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z7530 u28 28),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,Z2666,Z5040⟩,⟨⟨(R u12 Z555 12),Z6899,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1867 u98 98) u99 99),Z7729,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,(R u121 (R u91 Z3059 91) 121),(R (R (R (R Z5722 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7118 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R u121 Z2128 121),Z3456,Z6034⟩,⟨⟨(R u7 Z1141 7),(R (R Z7354 u28 28) u98 98),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2448 u107 107) u127 127),Z3780,(R Z6570 u98 98)⟩⟩,⟨⟨⟨Z334,Z6834,Z334,Z334⟩,⟨(R Z1658 u80 80),(R Z7568 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R (R Z2717 u84 84) u120 120),Z5269⟩,⟨⟨(R u93 Z641 93),Z6962,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1929,(R (R Z7751 u28 28) u99 99),Z1929,Z1929⟩,Z3121,(R (R Z5765 u56 56) u120 120)⟩,⟨⟨(R u91 Z961 91),Z7141,(R u91 Z961 91),(R u91 Z961 91)⟩,(R (R Z2188 u98 98) u110 110),Z3568,Z6154⟩,⟨⟨Z1182,(R (R (R Z7445 u28 28) u80 80) u98 98),Z1182,Z1182⟩,(R (R Z2502 u80 80) u110 110),Z3863,Z6678⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6744,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z7487 u80 80),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,(R Z2586 u58 58),Z4929⟩,⟨⟨(R u65 Z415 65),(R Z6866 u99 99),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1818,Z7602,Z1818,Z1818⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z5632⟩,⟨⟨(R u7 Z716 7),(R Z7060 u98 98),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2013 71),Z7794,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3317,(R (R Z5820 u56 56) u120 120)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z7212,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2310,Z3661,Z6358⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z6783 u28 28) u80 80),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7517,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2643,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6887,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1834,(R Z7696 u28 28),Z1834,Z1834⟩,(R u121 Z2956 121),Z5693⟩,⟨⟨Z811,Z7086,Z811,Z811⟩,⟨(R Z2077 u120 120),Z7844,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3386,Z5978⟩,⟨⟨Z1121,Z7263,Z1121,Z1121⟩,(R u62 Z2358 62),Z3738,Z6498⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6807,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7535,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2674,(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u12 Z564 12),(R Z6922 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u53 Z1879 53),(R Z7737 u28 28),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5735 u56 56) u120 120)⟩,⟨⟨Z897,Z7127,Z897,Z897⟩,Z2145,Z3509,Z6066⟩,⟨⟨(R u7 Z1148 7),(R Z7398 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2452 u107 107) u127 127),Z3801,(R (R Z6602 u98 98) u99 99)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z6840 u28 28) u98 98),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u1 Z1672 1),Z7583,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u53 Z2741 53) u61 61),(R (R Z5279 u43 43) u107 107)⟩,⟨⟨Z653,(R Z6992 u28 28),Z653,Z653⟩,⟨Z1954,(R Z7760 u28 28),Z1954,Z1954⟩,(R u126 Z3200 126),Z5777⟩,⟨⟨(R u20 Z974 20),Z7158,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2256,Z3611,Z6190⟩,⟨⟨Z1222,(R (R Z7451 u28 28) u80 80),Z1222,Z1222⟩,(R u57 Z2509 57),Z3873,Z6694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z6751,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z7494 u99 99),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,Z2608,Z4985⟩,⟨⟨(R u65 Z428 65),Z6875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1822,(R Z7614 u99 99),Z1822,Z1822⟩,(R (R Z2877 u117 117) u127 127),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),(R Z7071 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2030,(R (R Z7801 u98 98) u99 99),Z2030,Z2030⟩,Z3326,(R (R Z5835 u56 56) u120 120)⟩,⟨⟨Z1082,Z7239,Z1082,Z1082⟩,(R Z2320 u61 61),Z3690,(R Z6374 u99 99)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6789 u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1553,Z7521,Z1553,Z1553⟩,Z2652,(R (R Z5023 u43 43) u107 107)⟩,⟨⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R Z6891 u28 28),(R (R (R Z519 u3 3) u27 27) u43 43),(R (R (R Z519 u3 3) u27 27) u43 43)⟩,⟨Z1838,Z7701,Z1838,Z1838⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),Z7091,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2082 u120 120),Z3427,Z5994⟩,⟨⟨Z1126,Z7290,Z1126,Z1126⟩,(R u62 Z2365 62),Z3758,Z6518⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6813,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1639,(R Z7542 u98 98),Z1639,Z1639⟩,(R u20 Z2682 20),Z5258⟩,⟨⟨Z599,(R (R Z6936 u28 28) u80 80),Z599,Z599⟩,⟨(R Z1919 u69 69),(R (R Z7742 u28 28) u98 98),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3107,(R (R Z5744 u56 56) u120 120)⟩,⟨⟨(R Z913 u84 84),(R Z7131 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2154,Z3524,Z6102⟩,⟨⟨(R u71 Z1163 71),(R Z7407 u80 80),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2461,Z3830,(R Z6618 u98 98)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6844 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1720,(R (R Z7589 u28 28) u98 98),Z1720,Z1720⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R Z675 u30 30),(R Z6998 u28 28),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R (R Z1976 u98 98) u110 110),(R Z7767 u28 28),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,(R u126 Z3206 126),(R (R Z5790 u43 43) u107 107)⟩,⟨⟨(R u20 Z982 20),Z7166,(R u20 Z982 20),(R u20 Z982 20)⟩,(R u12 Z2261 12),Z3620,Z6214⟩,⟨⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z7461 u80 80) u98 98) u99 99),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u121 Z2541 121),Z3877,Z6715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z6732,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z7470 u80 80) u99 99),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2560,Z3882⟩,⟨⟨(R u71 Z366 71),(R (R Z6856 u98 98) u99 99),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1732,(R Z7594 u28 28),Z1732,Z1732⟩,(R u62 Z2792 62),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R Z703 u110 110),Z7039,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u7 Z1987 7),(R Z7774 u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R (R Z5799 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z7191 u80 80),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,Z2285,Z3642,(R Z6306 u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),Z7500,(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,Z2619,Z5005⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z6880,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1827,Z7641,Z1827,Z1827⟩,(R u57 Z2946 57),Z5665⟩,⟨⟨(R u71 Z751 71),(R Z7077 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2057,(R Z7815 u98 98),Z2057,Z2057⟩,Z3373,(R (R Z5854 u56 56) u120 120)⟩,⟨⟨Z1105,(R Z7252 u28 28),Z1105,Z1105⟩,(R (R Z2342 u110 110) u125 125),Z3710,(R Z6418 u98 98)⟩⟩,⟨⟨⟨Z288,(R Z6798 u98 98),Z288,Z288⟩,⟨(R u91 Z1584 91),(R Z7527 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2663 u99 99),Z5034⟩,⟨⟨(R u12 Z550 12),Z6896,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1864,(R Z7716 u99 99),Z1864,Z1864⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5714 u56 56) u120 120)⟩,⟨⟨(R u65 Z856 65),Z7103,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2117 121),Z3446,Z6022⟩,⟨⟨(R u7 Z1135 7),(R (R Z7300 u80 80) u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u63 Z2411 63),Z3775,(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6829 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1655 u80 80),Z7561,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2706,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨Z632,Z6950,Z632,Z632⟩,⟨Z1924,(R (R Z7748 u28 28) u99 99),Z1924,Z1924⟩,Z3118,(R (R (R (R Z5758 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R (R Z943 u3 3) u27 27),(R Z7137 u98 98),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R (R Z2183 u98 98) u110 110),Z3563,(R Z6130 u28 28)⟩,⟨⟨(R u71 Z1172 71),(R Z7435 u80 80),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2485,Z3860,(R Z6646 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6737,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1377 91),(R Z7481 u80 80),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R Z2582 u58 58),Z4926⟩,⟨⟨Z387,(R Z6861 u98 98),Z387,Z387⟩,⟨(R Z1788 u3 3),(R Z7598 u99 99),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2821 u117 117) u120 120),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R u7 Z710 7),Z7049,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1996 7),Z7787,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3303 126),(R (R (R (R Z5808 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u93 Z1051 93),(R Z7205 u28 28),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R (R Z2292 u76 76) u107 107),Z3649,(R Z6338 u80 80)⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),(R Z6779 u80 80),(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z7513,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,Z2634,Z5013⟩,⟨⟨Z484,Z6884,Z484,Z484⟩,⟨Z1831,(R Z7692 u28 28),Z1831,Z1831⟩,(R u121 Z2951 121),(R (R (R (R Z5677 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u12 Z771 12),Z7083,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z2069,(R Z7828 u99 99),Z2069,Z2069⟩,Z3382,Z5958⟩,⟨⟨Z1110,(R Z7258 u99 99),Z1110,Z1110⟩,(R u62 Z2351 62),Z3733,Z6446⟩⟩,⟨⟨⟨Z292,Z6803,Z292,Z292⟩,⟨Z1606,(R Z7531 u98 98),Z1606,Z1606⟩,Z2668,(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u12 Z557 12),Z6900,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1868 u98 98) u99 99),(R (R Z7733 u28 28) u98 98),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,Z3071,(R (R Z5723 u43 43) u107 107)⟩,⟨⟨(R u20 Z877 20),Z7119,(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z2131 u107 107),Z3501,Z6050⟩,⟨⟨(R u7 Z1143 7),(R (R Z7355 u28 28) u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2449 u107 107),Z3782,(R Z6574 u99 99)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6835,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1659,(R Z7578 u28 28),Z1659,Z1659⟩,(R (R Z2718 u84 84) u120 120),Z5271⟩,⟨⟨(R u93 Z644 93),Z6980,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1931,(R (R Z7752 u28 28) u99 99),Z1931,Z1931⟩,Z3123,Z5768⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7143,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2242,Z3569,Z6162⟩,⟨⟨(R u20 Z1193 20),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R (R Z2503 u80 80) u110 110),Z3864,Z6682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6746,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 (R Z1389 u89 89) 91),Z7490,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,Z2590,Z4931⟩,⟨⟨(R u65 Z418 65),(R Z6867 u99 99),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1819,Z7603,Z1819,Z1819⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z5635 u56 56) u120 120)⟩,⟨⟨(R u7 Z719 7),(R Z7061 u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2018 71),(R (R Z7798 u98 98) u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318,Z5821⟩,⟨⟨Z1076,(R Z7217 u28 28),Z1076,Z1076⟩,(R Z2316 u61 61),Z3663,(R Z6362 u28 28)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R (R Z6785 u80 80) u98 98),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u126 Z1541 126),Z7518,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2644,Z5019⟩,⟨⟨(R Z491 u90 90),Z6888,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1835,(R Z7697 u98 98),Z1835,Z1835⟩,(R u121 Z2961 121),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R u1 Z814 1),(R Z7087 u98 98),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2079 u120 120),Z7845,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3388,Z5982⟩,⟨⟨Z1123,(R Z7273 u99 99),Z1123,Z1123⟩,(R u62 Z2360 62),Z3739,(R Z6502 u98 98)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z6808 u28 28),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7536,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u20 Z2675 20),Z5241⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z6924 u98 98),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1893 u5 5),(R Z7738 u28 28),(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),Z5736⟩,⟨⟨Z909,(R Z7128 u28 28),Z909,Z909⟩,Z2147,Z3512,(R Z6074 u99 99)⟩,⟨⟨(R u7 Z1149 7),(R Z7400 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2453 u107 107) u127 127),Z3803,(R Z6606 u98 98)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z6841 u28 28) u99 99),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1703 65),Z7584,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R u53 Z2743 53) u61 61),(R (R (R (R Z5282 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨Z654,(R (R Z6993 u28 28) u98 98),Z654,Z654⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z7761 u28 28),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,(R u126 Z3201 126),(R (R Z5780 u56 56) u120 120)⟩,⟨⟨(R u20 Z976 20),Z7163,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u12 Z2257 12),Z3613,(R Z6194 u28 28)⟩,⟨⟨(R (R Z1230 u84 84) u120 120),(R (R Z7453 u80 80) u98 98),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u57 (R u53 Z2512 53) 57),Z3874,Z6698⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6753,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1427 91),Z7496,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R Z2610 u98 98),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u65 Z431 65),Z6876,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1823,Z7623,Z1823,Z1823⟩,(R u57 Z2939 57),Z5653⟩,⟨⟨(R u71 Z742 71),(R (R Z7072 u28 28) u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2041,(R Z7808 u98 98),Z2041,Z2041⟩,Z3328,(R (R Z5840 u56 56) u120 120)⟩,⟨⟨Z1088,Z7244,Z1088,Z1088⟩,Z2332,Z3691,Z6386⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z6791 u80 80),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z7522 u28 28),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,Z2657,(R (R (R (R Z5026 u43 43) u56 56) u107 107) u120 120)⟩,⟨⟨(R u91 Z531 91),Z6892,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1844,Z7703,Z1844,Z1844⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5708 u43 43) u107 107)⟩,⟨⟨(R u65 Z843 65),Z7096,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2083,Z3428,(R Z5998 u98 98)⟩,⟨⟨Z1127,Z7291,Z1127,Z1127⟩,(R u62 Z2367 62),Z3759,Z6526⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6814,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1643,(R Z7544 u98 98),Z1643,Z1643⟩,(R u20 Z2686 20),(R (R Z5259 u43 43) u107 107)⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R (R Z6938 u80 80) u98 98),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z7743 u28 28) u98 98),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3114,(R (R Z5750 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7132 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2157 u58 58),Z3530,(R Z6110 u80 80)⟩,⟨⟨(R u71 Z1165 71),(R Z7408 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2463,Z3833,(R Z6622 u98 98)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6845 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1723,(R (R Z7590 u28 28) u99 99),Z1723,Z1723⟩,(R u62 (R u53 Z2780 53) 62),Z5292⟩,⟨⟨Z683,(R Z6999 u28 28),Z683,Z683⟩,⟨Z1977,(R Z7768 u28 28),Z1977,Z1977⟩,(R u126 Z3208 126),(R (R Z5791 u43 43) u107 107)⟩,⟨⟨(R u20 Z983 20),Z7168,(R u20 Z983 20),(R u20 Z983 20)⟩,(R u12 Z2262 12),Z3632,Z6218⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),(R (R Z7463 u80 80) u98 98),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,(R u121 Z2542 121),Z3878,(R Z6716 u80 80)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20358 ok20358)
