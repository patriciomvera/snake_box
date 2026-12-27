import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s33274 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408225) (lf 90117) (lf 90117)) (node (lf 14966595743) (lf 12482723892) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 828750302298767380) (lf 5033730115) (lf 5033730115)) (node (lf 128108474425509) (lf 127556637884486) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 9740205152083120300038) (lf 1026915279751708683) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 30239724216359) (lf 8265123239698251857992) (lf 30239724216359) (lf 30239724216359)) (node (lf 119310502125765) (lf 909823891819020310) (lf 119310502125765) (lf 119310502125765)) (lf 24696946768)) (node (node (lf 11879456905) (lf 15435874315) (lf 11879456905) (lf 11879456905)) (node (lf 11879702699) (lf 6125039683181291503624) (lf 11879702699) (lf 11879702699)) (node (lf 53331750412361) (lf 7305766425083811184672) (lf 53331750412361) (lf 53331750412361)) (lf 3318163)) (node (node (lf 972865490509791368) (lf 136347495333928) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1531963) (lf 7305577262904345001996) (lf 1531963) (lf 1531963)) (node (lf 122060489244874) (lf 1044939578295173158) (lf 122060489244874) (lf 122060489244874)) (lf 3457325))) (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (node (lf 106113677910173) (lf 15033172020) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953940559313576148996) (lf 7453250299084138692628) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 8191246185913173721150) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 9887580933094851559428) (lf 900819990092513334) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 22542605918217) (lf 9150593986731289870426) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 8191210135125922136086) (lf 128107668906121) (lf 128107668906121)) (lf 135255098540210)) (node (node (lf 10403111059) (lf 981870486713958428) (lf 10403111059) (lf 10403111059)) (node (lf 105564995960976) (lf 101166882029576) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794259) (lf 8191327234213792120864) (lf 1794259) (lf 1794259)) (lf 3162383)) (node (node (lf 120409073868947) (lf 125351037157416) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 828750301761896460) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 936849888971980842) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 12214517814) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 8781532965983954173972) (lf 47833655337027) (lf 47833655337027)) (node (lf 128108608659657) (lf 8781587035567761784900) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 385031) (lf 1026930675263766600) (lf 385031) (lf 385031)) (node (lf 12550758563) (lf 101166210834470) (lf 12550758563) (lf 12550758563)) (node (lf 14698504387) (lf 855780696558911514) (lf 14698504387) (lf 14698504387)) (lf 206716307161204)) (node (node (lf 47830836371475) (lf 105563585773596) (lf 47830836371475) (lf 47830836371475)) (node (lf 11363716796102272647188) (lf 127555697967112) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48934106488855) (lf 936849888569327652) (lf 48934106488855) (lf 48934106488855)) (lf 3162395)) (node (node (lf 10478164982626875817996) (lf 900814488306352172) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691405471) (lf 972874285931233292) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025179345) (lf 999903582692819006) (lf 123710025179345) (lf 123710025179345)) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 10469212171) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29139809902597) (lf 125356808634426) (lf 29139809902597) (lf 29139809902597)) (node (lf 1646665) (lf 7010456384819777716246) (lf 1646665) (lf 1646665)) (node (lf 130857051963562) (lf 1071984269562069086) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433759) (lf 14630838362) (lf 1433759) (lf 1433759)) (node (lf 103915728511141) (lf 7231790284410349322248) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989323) (lf 828752502127362080) (lf 6375989323) (lf 6375989323)) (lf 1007725)) (node (node (lf 12416458903) (lf 125354795368476) (lf 12416458903) (lf 12416458903)) (node (lf 105015642841255) (lf 7674755336560062316552) (lf 105015642841255) (lf 105015642841255)) (node (lf 16711885001) (lf 882802295128490022) (lf 16711885001) (lf 16711885001)) (lf 3162407)) (node (node (lf 846763051944411276) (lf 1116987273641639980) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421881) (lf 8191291194421656813580) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913040483) (lf 1071975470382039128) (lf 6913040483) (lf 6913040483)) (lf 3490135)))) (node (node (node (node (lf 155655) (lf 3391845) (lf 155655) (lf 155655)) (node (lf 12819095703) (lf 109956934729780) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8191075026037589147668) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 972891881070067792) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1138699) (lf 109960223064116) (lf 1138699) (lf 1138699)) (node (lf 56628540203047) (lf 125357748158536) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035271) (lf 127555161210902) (lf 128107132035271) (lf 128107132035271)) (lf 1007715)) (node (node (lf 14027202705) (lf 837755296490520604) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 7674566185375712411656) (lf 11745452199) (lf 11745452199)) (node (lf 14027448521) (lf 1044939577892519968) (lf 14027448521) (lf 14027448521)) (lf 3383707)) (node (node (lf 972878685320413320) (lf 12214255656) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 11585104749883086422042) (lf 8191020978444014092300) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 8191246172719034187814) (lf 6510321755) (lf 6510321755)) (lf 3424565))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 10805813393) (lf 15435874356) (lf 10805813393) (lf 10805813393)) (node (lf 1614019) (lf 909823891684802580) (lf 1614019) (lf 1614019)) (node (lf 128108608413863) (lf 8191291221909447508030) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 95118293082253) (lf 1026920777309929483) (lf 95118293082253) (lf 95118293082253)) (node (lf 162730472669192) (lf 126458467762266) (lf 162730472669192) (lf 162730472669192)) (node (lf 8560262138234951729288) (lf 1044943975268007958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 8121147495)) (node (node (lf 14161240211) (lf 10469408796) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 909823890879496200) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 7453250307880231714852) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 8043618171440365453450) (lf 14630469672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559213) (lf 6272631652368769122316) (lf 12953559213) (lf 12953559213)) (node (lf 122610177917086) (lf 107764488994884) (lf 122610177917086) (lf 122610177917086)) (lf 3473729))) (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8191246162823429537812) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136355080093924) (lf 8191291226307494019142) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81605370723245044590002182) (lf 13422911560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 59926403915789) (lf 972891876976427088) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027366541) (lf 891813891624452122) (lf 14027366541) (lf 14027366541)) (lf 141303956299961)) (node (node (lf 10256777044238822162438) (lf 981870486714236956) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 7969849198544423469064) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777753) (lf 7674701308757696561188) (lf 1777753) (lf 1777753)) (lf 3326235)) (node (node (lf 88521223397517) (lf 1026915279751774252) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 936849886958714892) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025113761) (lf 972885283463430212) (lf 123710025113761) (lf 123710025113761)) (lf 3457353))) (node (node (node (lf 319495) (lf 123154362794024) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 8486403099391829803072) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 7305631311597431685142) (lf 48933703852103) (lf 48933703852103)) (lf 1957999)) (node (node (lf 1187857) (lf 1026943867054456843) (lf 1187857) (lf 1187857)) (node (lf 846773498580123812) (lf 8191020976244990836744) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449862223) (lf 7305658338692754096160) (lf 7449862223) (lf 7449862223)) (lf 2105533)) (node (node (lf 14564139159) (lf 864785690750451752) (lf 14564139159) (lf 14564139159)) (node (lf 135802505322647) (lf 8191327221019652587528) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272265) (lf 127555161341990) (lf 15101272265) (lf 15101272265)) (lf 3309863)) (node (node (lf 2214846487) (lf 8412724198492798189612) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744817) (lf 8781650055176219508748) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 936853188446388286) (lf 15369789635) (lf 15369789635)) (lf 3293529)))) (node (node (node (node (lf 286739) (lf 3359079) (lf 286739) (lf 286739)) (node (lf 1318945) (lf 123151745466420) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 7305649324896429572116) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 127557845844056) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 125351036878859) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 1026943867054456918) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147913) (lf 891813891356016662) (lf 128106595147913) (lf 128106595147913)) (lf 679987)) (node (node (lf 1812111379) (lf 10469310492) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 7674584199774221926408) (lf 16040452263) (lf 16040452263)) (node (lf 14027399313) (lf 8781532972581023940640) (lf 14027399313) (lf 14027399313)) (lf 3260681)) (node (node (lf 85232590831888008332066826) (lf 1026922976333217832) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 7674521151578461880332) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 1044949473899970598) (lf 53332690034775) (lf 53332690034775)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 123705863938193) (lf 102266795671606) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369576645) (lf 936849887495585812) (lf 15369576645) (lf 15369576645)) (node (lf 131407143297191) (lf 1071984267414585406) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10537246853) (lf 1026922976333217803) (lf 10537246853) (lf 10537246853)) (node (lf 10994520702000933650442) (lf 126458870415456) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1486230763019452426) (lf 8781587010278994346006) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 7986798647)) (node (node (lf 1243008891726479364) (lf 8412535038512355262492) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12282388643) (lf 127555161096200) (lf 12282388643) (lf 12282388643)) (node (lf 14564237461) (lf 891809494249029668) (lf 14564237461) (lf 14564237461)) (lf 3227925)) (node (node (lf 18143888236557) (lf 1035953265466703912) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564735) (lf 7674593209172499939340) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 118759605272664) (lf 53332690018337) (lf 53332690018337)) (lf 3178821))) (node (node (node (lf 11074084997) (lf 85771235328007) (lf 11074084997) (lf 11074084997)) (node (lf 15235113123) (lf 7379562422871689527354) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 1044946174157078548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080077512) (lf 1044953874094030918) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433745) (lf 125353386082390) (lf 1433745) (lf 1433745)) (node (lf 11068532857727317475340) (lf 7231754255613330292744) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13557596300) (lf 127555698114586) (lf 13557596300) (lf 13557596300)) (lf 141303956054201)) (node (node (lf 12282224791) (lf 8412697168098940895260) (lf 12282224791) (lf 12282224791)) (node (lf 101717107957927) (lf 7674728314962298044424) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769417) (lf 1044943976207532068) (lf 66526963769417) (lf 66526963769417)) (lf 3490077)) (node (node (lf 103914386186381) (lf 819749695953223724) (lf 103914386186381) (lf 103914386186381)) (node (lf 864796144299262110) (lf 7674728317161321299980) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345441441) (lf 999907980739330118) (lf 141302345441441) (lf 141302345441441)) (lf 3244363))) (node (node (node (lf 1368199) (lf 136348502523944) (lf 1368199) (lf 1368199)) (node (lf 94569074278532) (lf 8412724209487914467392) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 792723704437309462) (lf 44535120437257) (lf 44535120437257)) (lf 16040911055)) (node (node (lf 2214731785) (lf 15033171979) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580074636) (lf 7010438362724686807048) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040730831) (lf 891809493980594208) (lf 16040730831) (lf 16040730831)) (lf 17248821441)) (node (node (lf 12416360585) (lf 1116987273641295912) (lf 12416360585) (lf 12416360585)) (node (lf 9076626847213796245654) (lf 5903624713299868942348) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 51133398278171) (lf 891813892429758502) (lf 51133398278171) (lf 51133398278171)) (lf 3522857)) (node (node (lf 4228112411) (lf 9150611975841031946284) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 7674521155976508391444) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504007331) (lf 891820490707484740) (lf 15504007331) (lf 15504007331)) (lf 3440987)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (node (lf 10625612834976808796176) (lf 1117012562409111604) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 7305658332095684329492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777123) (lf 7674728344649111994430) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1663115) (lf 136347495333899) (lf 1663115) (lf 1663115)) (node (lf 1035923583015338118) (lf 15435874390) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595131529) (lf 127555698081814) (lf 128106595131529) (lf 128106595131529)) (lf 2023603)) (node (node (lf 10134659219) (lf 9150359765465805717532) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 7305658325498614562824) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1728595) (lf 8781541979780278698016) (lf 1728595) (lf 1728595)) (lf 3195149)) (node (node (lf 102814874558611) (lf 1116998268757737512) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 7010456379322219577356) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 12913148743045081579550) (lf 855780697632653354) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3506491))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 2617548835) (lf 109963377180726) (lf 2617548835) (lf 2617548835)) (node (lf 1613957) (lf 1044939577087213588) (lf 1613957) (lf 1613957)) (node (lf 9076843046387410583718) (lf 7674755369545411149892) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253969) (lf 12886007872) (lf 253969) (lf 253969)) (node (lf 11611234467) (lf 136354877866086) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 7453223280784909303834) (lf 14698504387) (lf 14698504387)) (lf 16577781943)) (node (node (lf 1286293) (lf 8264979100320919928860) (lf 1286293) (lf 1286293)) (node (lf 837769598262853778) (lf 891813890416492552) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14094467220) (lf 999895885306118180) (lf 14094467220) (lf 14094467220)) (lf 3227927)) (node (node (lf 51129505521677) (lf 16643981352) (lf 51129505521677) (lf 51129505521677)) (node (lf 11732417495893667069982) (lf 101166882062348) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738600517712) (lf 891817191635730494) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 774704900767711243) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275619) (lf 8265123232001670463546) (lf 55528894275619) (lf 55528894275619)) (node (lf 8486430125394151096454) (lf 8781587009179482718228) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15973761226) (lf 1044953874765119568) (lf 15973761226) (lf 15973761226))) (node (node (lf 1695883) (lf 704523) (lf 1695883) (lf 1695883)) (node (lf 97318390292621) (lf 5534689829625983565832) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 7674737332057157451802) (lf 5436465223) (lf 5436465223)) (lf 1121531562716496056)) (node (node (lf 10134659209) (lf 8486511165991677591580) (lf 10134659209) (lf 10134659209)) (node (lf 135802505339063) (lf 7674737322161552801800) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248956297288) (lf 1044953871812329508) (lf 1549304248956297288) (lf 1549304248956297288)) (lf 3244321)) (node (node (lf 103914386137229) (lf 8412580083304722071596) (lf 103914386137229) (lf 103914386137229)) (node (lf 21475369022) (lf 8191246158425383026700) (lf 21475369022) (lf 21475369022)) (node (lf 1153045214564909216) (lf 972891880533196880) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3244369))) (node (node (node (lf 9740061023700435124228) (lf 94561490010123) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 125355869642884) (lf 126456722931776) (lf 125355869642884) (lf 125355869642884)) (node (lf 12101460469257547055112) (lf 101166882144278) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 202317522370640)) (node (node (lf 10805715085) (lf 1117018060974129252) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 8191029983444245594120) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 882806692772347936) (lf 14966972615) (lf 14966972615)) (lf 3195139)) (node (node (lf 14563942537) (lf 5771788328) (lf 14563942537) (lf 14563942537)) (node (lf 136902151184567) (lf 792714907673067532) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584816600607743361050) (lf 999900283486847014) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260715)) (node (node (lf 6375858207) (lf 1035927976698888244) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545760) (lf 7453178241490100633620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13134604257418382426180) (lf 127556503666756) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3277151))))) (node (node (node (node (node (lf 155653) (lf 3440993) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 1026926274868150324) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 7010483405318030360596) (lf 5033746499) (lf 5033746499)) (node (lf 128108474179749) (lf 1071965575314260038) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 13490004101) (lf 1116987274916986924) (lf 13490004101) (lf 13490004101)) (node (lf 56628003282983) (lf 119860189937736) (lf 56628003282983) (lf 56628003282983)) (node (lf 128106595147973) (lf 936845489583292438) (lf 128106595147973) (lf 128106595147973)) (lf 1007735)) (node (node (lf 14026940553) (lf 16644104312) (lf 14026940553) (lf 14026940553)) (node (lf 11879702695) (lf 792721504474497032) (lf 11879702695) (lf 11879702695)) (node (lf 5436465225) (lf 7674701306558673305632) (lf 5436465225) (lf 5436465225)) (lf 3350935)) (node (node (lf 972878685320429716) (lf 426024) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 34638576050203) (lf 7453151215494289850380) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060489244826) (lf 7674728331454972461094) (lf 122060489244826) (lf 122060489244826)) (lf 3522861))) (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 123705863954589) (lf 1035953265466703924) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940559313576148996) (lf 855780696156258324) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777063) (lf 1044943977952362558) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9887652990688889487364) (lf 100064618528822) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 162730472685604) (lf 123159932829786) (lf 162730472685604) (lf 162730472685604)) (node (lf 8560262142083443769540) (lf 1044939577221431318) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 991349)) (node (node (lf 12013723795) (lf 1008892084880834588) (lf 12013723795) (lf 12013723795)) (node (lf 105564995944592) (lf 855780695350951944) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728707) (lf 8781623044573571514400) (lf 1728707) (lf 1728707)) (lf 3211535)) (node (node (lf 6862900449933387776138) (lf 136347495612456) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 7010483400919983849484) (lf 12953559227) (lf 12953559227)) (node (lf 123160269373598) (lf 127555698245674) (lf 123160269373598) (lf 123160269373598)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 3391869) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 8265123229802647207990) (lf 11476967587) (lf 11476967587)) (node (lf 56629748359235) (lf 7453376399873705295892) (lf 56629748359235) (lf 56629748359235)) (node (lf 136904835915977) (lf 8191327254005001420868) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 385055) (lf 1035937874518523976) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 15570698363) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027415749) (lf 891809493577941018) (lf 14027415749) (lf 14027415749)) (lf 1693419988264583256)) (node (node (lf 47832447049751) (lf 8043681221830785957916) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387172460461588500) (lf 7231979435594699227144) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232641372183) (lf 972878685588357156) (lf 52232641372183) (lf 52232641372183)) (lf 3195163)) (node (node (lf 10478164980977407000588) (lf 94563771777068) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691372719) (lf 999895883695505420) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345490649) (lf 127556100948030) (lf 141302345490649) (lf 141302345490649)) (lf 3293511))) (node (node (node (lf 1105927) (lf 102258474024971) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 126456320278586) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 7674539171474529533974) (lf 44535120453701) (lf 44535120453701)) (lf 893029)) (node (node (lf 1695903) (lf 14630469643) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 7305577260705321746440) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 7674584212968361459744) (lf 7449731147) (lf 7449731147)) (lf 1007709)) (node (node (lf 14563942551) (lf 136349911810076) (lf 14563942551) (lf 14563942551)) (node (lf 105015642841239) (lf 7969930263337716285448) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777865) (lf 891809494383247398) (lf 1777865) (lf 1777865)) (lf 3211559)) (node (node (lf 846764701413179532) (lf 11543429164) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115691421873) (lf 1044949472155140108) (lf 106115691421873) (lf 106115691421873)) (node (lf 6778806307) (lf 130857454403694) (lf 6778806307) (lf 6778806307)) (lf 3178841)))) (node (node (node (node (lf 155659) (lf 3424613) (lf 155659) (lf 155659)) (node (lf 14966579351) (lf 981894675969933364) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 1044923084412551188) (lf 13624713411) (lf 13624713411)) (node (lf 127558718357668) (lf 999913478834339920) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 106507) (lf 9060401204) (lf 106507) (lf 106507)) (node (lf 88858040197222780681601030) (lf 126457259802696) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912455614601) (lf 1071953478404653078) (lf 114912455614601) (lf 114912455614601)) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 981870486713860124) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 792723703497785352) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 7674728328156437577760) (lf 15101206735) (lf 15101206735)) (lf 3178761)) (node (node (lf 1269787) (lf 864793387331960872) (lf 1269787) (lf 1269787)) (node (lf 105016045559979) (lf 1044916486805815308) (lf 105016045559979) (lf 105016045559979)) (node (lf 6241869853) (lf 1044943976341749798) (lf 6241869853) (lf 6241869853)) (lf 3473717))) (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 12953329821) (lf 16643981364) (lf 12953329821) (lf 12953329821)) (node (lf 15369543875) (lf 936845489449074708) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526599) (lf 8191327250706466537534) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10537279629) (lf 12214919222) (lf 10537279629) (lf 10537279629)) (node (lf 1400875) (lf 136354072559706) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769480) (lf 8781541974282720559126) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 8121147479)) (node (node (lf 7748434236364146507923) (lf 819740899860201500) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187603) (lf 936845488643768328) (lf 3557187603) (lf 3557187603)) (node (lf 14564352197) (lf 101166882258980) (lf 14564352197) (lf 14564352197)) (lf 3326223)) (node (node (lf 8043618172539877081226) (lf 1026943867054456872) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 792723703766220812) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 108864000622662) (lf 1843297) (lf 1843297)) (lf 3506497))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (node (lf 12013854883) (lf 125356540198966) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1044943975133790228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108541542600) (lf 1044949476047454278) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187979) (lf 119855827861590) (lf 1187979) (lf 1187979)) (node (lf 1351104630041640972) (lf 5460866824533992112136) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13960298692) (lf 909828290133966874) (lf 13960298692) (lf 13960298692)) (lf 136905775456441)) (node (node (lf 10256777044239291965446) (lf 1008892084881113116) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 65424633159703) (lf 8191210127429340741640) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 8191210142822503530532) (lf 53332287348809) (lf 53332287348809)) (lf 3375389)) (node (node (lf 103914654638235) (lf 1035922479140732972) (lf 103914654638235) (lf 103914654638235)) (node (lf 7084410014100092207262) (lf 972878683977744396) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 141302345490593) (lf 909835988191756358) (lf 141302345490593) (lf 141302345490593)) (lf 3490121))) (node (node (node (lf 581639) (lf 125353386082344) (lf 581639) (lf 581639)) (node (lf 88255274378863047984037892) (lf 109964048269376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 7674566193072293806102) (lf 44535120453641) (lf 44535120453641)) (lf 7449927759)) (node (node (lf 1140957193) (lf 1035951068658057312) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 1044916486537379848) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448523) (lf 7674593220167616217120) (lf 14027448523) (lf 14027448523)) (lf 2097340)) (node (node (lf 10805747849) (lf 900814488306286632) (lf 10805747849) (lf 10805747849)) (node (lf 7010591510958326464662) (lf 1044953869933281288) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950553) (lf 1071953479478394918) (lf 16711950553) (lf 16711950553)) (lf 3408169)) (node (node (lf 4228128799) (lf 9150593961442522431532) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744801) (lf 792716007721582612) (lf 141300197744801) (lf 141300197744801)) (node (lf 15369789603) (lf 972881985465417790) (lf 15369789603) (lf 15369789603)) (lf 3342681)))) (node (node (node (node (lf 548883) (lf 3408231) (lf 548883) (lf 548883)) (node (lf 53328528777233) (lf 125351037157428) (lf 53328528777233) (lf 53328528777233)) (node (lf 14161600707) (lf 7674584206371291693076) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 1071975470918910040) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155211) (lf 126452897726516) (lf 1155211) (lf 1155211)) (node (lf 100617059360931) (lf 15033172054) (lf 100617059360931) (lf 100617059360931)) (node (lf 128107132035269) (lf 936849887629803542) (lf 128107132035269) (lf 128107132035269)) (lf 111830139851395718072385586)) (node (node (lf 3422724115) (lf 774704901304713244) (lf 3422724115) (lf 3422724115)) (node (lf 16040583343) (lf 1044925282630533128) (lf 16040583343) (lf 16040583343)) (node (lf 15101206673) (lf 7674737335355692335136) (lf 15101206673) (lf 15101206673)) (lf 3293449)) (node (node (lf 85232590957989897410068490) (lf 1116994970222805032) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 6125012663782550487052) (lf 105015911276699) (lf 105015911276699)) (node (lf 105784551419033653416149022) (lf 8191327237512327004198) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391803))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 15101075617) (lf 7379562420672666271798) (lf 15101075617) (lf 15101075617)) (node (lf 13490495621) (lf 127555698065428) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266394310) (lf 7674737355146901635140) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11610988677) (lf 12482723851) (lf 11610988677) (lf 11610988677)) (node (lf 96218878664867) (lf 136354475212896) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175256455500754599946) (lf 828750302701420570) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7986667575)) (node (node (lf 1220755) (lf 9150404801462079504412) (lf 1220755) (lf 1220755)) (node (lf 12282388627) (lf 1071953477465128968) (lf 12282388627) (lf 12282388627)) (node (lf 14497235140) (lf 909823892758544420) (lf 14497235140) (lf 14497235140)) (lf 3277077)) (node (node (lf 15944730714125) (lf 1117018059967332392) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356244535) (lf 8191102043237306908684) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 122058140155998) (lf 53332689952801) (lf 53332689952801)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 100064618266635) (lf 13221568645) (lf 13221568645)) (node (lf 8338730055520019054755) (lf 105565599039546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113812943986883) (lf 7969930269934786052116) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040878251) (lf 1044957172628963398) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695889) (lf 126452897726550) (lf 1695889) (lf 1695889)) (node (lf 1351139264859242508) (lf 7305541231908302716936) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 13960249484) (lf 7969849208440028119066) (lf 13960249484) (lf 13960249484)) (lf 136904835801273)) (node (node (lf 100615985488019) (lf 9150566931048665137180) (lf 100615985488019) (lf 100615985488019)) (node (lf 101717107957911) (lf 7969876220142187741192) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346977352) (lf 7969930278730879074340) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3522845)) (node (node (lf 88521223348365) (lf 100067101294636) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144030826654) (lf 8781532961585907662860) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345375905) (lf 127556637818950) (lf 141302345375905) (lf 141302345375905)) (lf 3342667))) (node (node (node (lf 1630343) (lf 1105960) (lf 1630343) (lf 1630343)) (node (lf 125355869642914) (lf 123158187999296) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 792724803948953622) (lf 48933166948361) (lf 48933166948361)) (lf 16040911023)) (node (node (lf 5435957257) (lf 15033524320) (lf 5435957257) (lf 5435957257)) (node (lf 1433647) (lf 7305586267904576503816) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 936845490254381088) (lf 13893198023) (lf 13893198023)) (lf 141303889002688)) (node (node (lf 14563844233) (lf 11543085096) (lf 14563844233) (lf 14563844233)) (node (lf 9076653869361651826838) (lf 6051198665889813790732) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 909828290939273254) (lf 52232909840411) (lf 52232909840411)) (lf 3162411)) (node (node (lf 6375596059) (lf 125355869110316) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 8191029990041315360788) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859779) (lf 936856486981271620) (lf 1859779) (lf 1859779)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3309935) (lf 1138821) (lf 1138821)) (node (lf 10625756950164884652048) (lf 14630469684) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 7674593213570546450452) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 7969876249829001691198) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155085) (lf 1105972) (lf 1155085) (lf 1155085)) (node (lf 1035927981061849222) (lf 16643981398) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107668971721) (lf 7305766419586253045782) (lf 128107668971721) (lf 128107668971721)) (lf 1859795)) (node (node (lf 10403094675) (lf 94568469331996) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961004) (lf 7674593206973476683784) (lf 105564995961004) (lf 105564995961004)) (node (lf 6107619411) (lf 7969930276531855818784) (lf 6107619411) (lf 6107619411)) (lf 3244301)) (node (node (lf 120407060603027) (lf 12885426216) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 7453178237092054122508) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025195727) (lf 891809494651682858) (lf 123710025195727) (lf 123710025195727)) (lf 3244351))) (node (node (node (lf 872488965) (lf 3539321) (lf 872488965) (lf 872488965)) (node (lf 2885984291) (lf 1008906378532274230) (lf 2885984291) (lf 2885984291)) (node (lf 15369543813) (lf 7305793440084505690132) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 7969930296323065118788) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385041) (lf 12885426187) (lf 385041) (lf 385041)) (node (lf 12550774955) (lf 96768030105636) (lf 12550774955) (lf 12550774955)) (node (lf 1663171) (lf 828753601236353050) (lf 1663171) (lf 1663171)) (lf 136356019617974)) (node (node (lf 1220741) (lf 9150422815860589019164) (lf 1220741) (lf 1220741)) (node (lf 29140480991253) (lf 936849886690279432) (lf 29140480991253) (lf 29140480991253)) (node (lf 14497120404) (lf 127555161325604) (lf 14497120404) (lf 14497120404)) (lf 3277079)) (node (node (lf 51129237020685) (lf 819749693805723692) (lf 51129237020685) (lf 51129237020685)) (node (lf 11732412989545260630046) (lf 855780695619387404) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944728738600517664) (lf 909831590145245246) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162439))) (node (node (node (lf 11074183301) (lf 85770967367708) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 119859250413626) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035937878814244998) (lf 8191327227616722354196) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15973761194) (lf 8781623070961850581072) (lf 15973761194) (lf 15973761194))) (node (node (lf 1302663) (lf 1138774) (lf 1302663) (lf 1302663)) (node (lf 103915460059301) (lf 5903624711100845686792) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 1044943975536443418) (lf 6376005711) (lf 6376005711)) (lf 1153058409375531192)) (node (node (lf 12416376981) (lf 9150593952646429409308) (lf 12416376981) (lf 12416376981)) (node (lf 101717107859607) (lf 7969885227341442498568) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272265) (lf 1044957170347261988) (lf 15101272265) (lf 15101272265)) (lf 3277089)) (node (node (lf 720662262378037388) (lf 105564659515436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926223028256) (lf 1044943974596919308) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564843680) (lf 127557308907600) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3260753))) (node (node (node (lf 9740205138888510980100) (lf 819749693805658123) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (node (lf 12101460473106039095304) (lf 855780696290476054) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 24696963180)) (node (node (lf 11879456909) (lf 1117018059967332363) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 792718205939564552) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 891813892027105312) (lf 16040714439) (lf 16040714439)) (lf 3227907)) (node (node (lf 14564139169) (lf 119852807651368) (lf 14564139169) (lf 14564139169)) (node (lf 16711622839) (lf 828743704692031500) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 127555698212902) (lf 122610245066907) (lf 122610245066907)) (lf 3309867)) (node (node (lf 10805829787) (lf 12214255668) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933327044768) (lf 7674539170375017906196) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 13134604257418382426148) (lf 936857586492899398) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 1116998268757737524) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 7305631310497920057364) (lf 5570617411) (lf 5570617411)) (node (lf 127558718603460) (lf 936859785516154954) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 13490069641) (lf 11543085067) (lf 13490069641) (lf 13490069641)) (node (lf 56628540153895) (lf 8486511190180933402696) (lf 56628540153895) (lf 56628540153895)) (node (lf 110514274869385) (lf 972874286602321942) (lf 110514274869385) (lf 110514274869385)) (lf 974947)) (node (node (lf 11879587985) (lf 16643981323) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 7231844327605877866504) (lf 12819243183) (lf 12819243183)) (node (lf 6510223433) (lf 7969849211738563002400) (lf 6510223433) (lf 6510223433)) (lf 3449251)) (node (node (lf 972878684649324680) (lf 100061329932328) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11585104751532957909034) (lf 7674512144379207122956) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122060489179290) (lf 7674737338654227218470) (lf 122060489179290) (lf 122060489179290)) (lf 3375413))) (node (node (node (lf 1204359) (lf 3539313) (lf 1204359) (lf 1204359)) (node (lf 12953329823) (lf 1117018059967332404) (lf 12953329823) (lf 12953329823)) (node (lf 1459221259681832964) (lf 882802293920530452) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 135805324288199) (lf 7969903271426765963326) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 9887652997285959254020) (lf 1008906381149601846) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1333088032240467976) (lf 9150612001129799385178) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7969930299079227113608) (lf 7674728322658879438870) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 958565)) (node (node (lf 14161207443) (lf 1035913683047710748) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 882802293115224072) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 792724804888477732) (lf 1728659) (lf 1728659)) (lf 3244303)) (node (node (lf 8043492070650799079562) (lf 704552) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 7674566187574735667212) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926708908190) (lf 7674737340853250474026) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 12013838499) (lf 119858981978166) (lf 12013838499) (lf 12013838499)) (node (lf 47834058006599) (lf 7674737328758622568468) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835899593) (lf 1044953873959813188) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 647199) (lf 1117002667811340360) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 107764488511556) (lf 1417261) (lf 1417261)) (node (lf 14027415693) (lf 972874286870757402) (lf 14027415693) (lf 14027415693)) (lf 206716307144792)) (node (node (lf 10256632915856606773254) (lf 8265042150715703230492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 7305766411889671651336) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 999900283352629284) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244315)) (node (node (lf 10478164982626875768844) (lf 981879282806980652) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691372703) (lf 127555161128972) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025179297) (lf 891820490170613828) (lf 123710025179297) (lf 123710025179297)) (lf 3342663))) (node (node (node (lf 73735) (lf 109960223064104) (lf 73735) (lf 73735)) (node (lf 55528088969221) (lf 136351925076026) (lf 55528088969221) (lf 55528088969221)) (node (lf 48933166964805) (lf 6125039690877872898070) (lf 48933166964805) (lf 48933166964805)) (lf 892973)) (node (node (lf 1695919) (lf 14630871130) (lf 1695919) (lf 1695919)) (node (lf 103915728511117) (lf 7674512142180183867400) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 8191093047033168429088) (lf 6375989319) (lf 6375989319)) (lf 893021)) (node (node (lf 12416376969) (lf 94561490010152) (lf 12416376969) (lf 12416376969)) (node (lf 100617327796375) (lf 8191291192222633558024) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040025) (lf 936845490657034278) (lf 2040025) (lf 2040025)) (lf 3227943)) (node (node (lf 1302559) (lf 8265123224305089069100) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8781587004781436207116) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 882809992917844030) (lf 15504023779) (lf 15504023779)) (lf 3227993)))) (node (node (node (node (lf 286731) (lf 3457381) (lf 286731) (lf 286731)) (node (lf 14966841503) (lf 1008916274136809524) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 8781370836397368541204) (lf 14161584323) (lf 14161584323)) (node (lf 1892455) (lf 127557308973136) (lf 1892455) (lf 1892455))) (node (node (lf 221195) (lf 119855827861556) (lf 221195) (lf 221195)) (node (lf 88859811084653856798556166) (lf 136352864600136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107668906183) (lf 855785094336987158) (lf 128107668906183) (lf 128107668906183)) (lf 811091)) (node (node (lf 1204243) (lf 1008892084880736284) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 828752500516749320) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573321) (lf 7969876233336327274528) (lf 123709085573321) (lf 123709085573321)) (lf 3211529)) (node (node (lf 50031738724379) (lf 102260353220648) (lf 50031738724379) (lf 50031738724379)) (node (lf 105016045559963) (lf 8781316788803793485836) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321693) (lf 7969930279830390702118) (lf 6510321693) (lf 6510321693)) (lf 3522869))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 15100813469) (lf 8264979114614571089974) (lf 15100813469) (lf 15100813469)) (node (lf 15369543875) (lf 127555161194516) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526567) (lf 1044953873557159998) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11611021453) (lf 102263641784378) (lf 11611021453) (lf 11611021453)) (node (lf 90067113590792198824411146) (lf 9150612004428334268512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443753096) (lf 7969930271034297679894) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8121147447)) (node (node (lf 1220629) (lf 8043600157037493141532) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 972874285662797832) (lf 3959873587) (lf 3959873587)) (node (lf 14564352149) (lf 855780697230000164) (lf 14564352149) (lf 14564352149)) (lf 3178773)) (node (node (lf 1286173) (lf 1117015860944044072) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 7674584201973245181964) (lf 12684992669) (lf 12684992669)) (node (lf 53332690051105) (lf 111063023878218) (lf 53332690051105) (lf 53332690051105)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 15235080355) (lf 126456051843126) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 8781541973183208931348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425608) (lf 8781587036667273412678) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187975) (lf 123154362794070) (lf 1187975) (lf 1187975)) (node (lf 1351139264859291684) (lf 792710509358055432) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 114362766885004) (lf 936849887898239002) (lf 114362766885004) (lf 114362766885004)) (lf 141303956185305)) (node (node (lf 84023517546408279781031942) (lf 1026906483659030556) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 1044939576281907208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 7674737337554715590692) (lf 66526963769431) (lf 66526963769431)) (lf 3391773)) (node (node (lf 86322065875085) (lf 1116987273641361452) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327662) (lf 127555697999884) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 141302345441489) (lf 936857585956028486) (lf 141302345441489) (lf 141302345441489)) (lf 3162443))) (node (node (node (lf 1122439) (lf 126452897726504) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 12885606464) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 1044923084546768918) (lf 48933166964745) (lf 48933166964745)) (lf 7449927727)) (node (node (lf 2214731789) (lf 1117015861950873696) (lf 2214731789) (lf 2214731789)) (node (lf 846773498580123788) (lf 792716006916276232) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448519) (lf 855780696961564704) (lf 14027448519) (lf 14027448519)) (lf 17249018081)) (node (node (lf 12416458901) (lf 1008900880973791272) (lf 12416458901) (lf 12416458901)) (node (lf 9076653869361651925158) (lf 5534689831825006821388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885001) (lf 855785095410728998) (lf 16711885001) (lf 16711885001)) (lf 3424553)) (node (node (lf 6375612447) (lf 123156845821996) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 7231799298206673846292) (lf 106115557171377) (lf 106115557171377)) (node (lf 1892579) (lf 999903583229689918) (lf 1892579) (lf 1892579)) (lf 3359067)))) (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 53330676293661) (lf 704564) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 792724803814735892) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 127558248497246) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1269899) (lf 136347495333895) (lf 1269899) (lf 1269899)) (node (lf 127005875298467) (lf 1035953265466703958) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912455598217) (lf 972878684648833046) (lf 114912455598217) (lf 114912455598217)) (lf 2023651)) (node (node (lf 5570207763) (lf 8043555121041219354652) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783085) (lf 792724803009429512) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709085524113) (lf 8191246169420499304480) (lf 123709085524113) (lf 123709085524113)) (lf 3326217)) (node (node (lf 87421711769747) (lf 12482723880) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 6272586616372495335436) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756454942) (lf 1044957170481479718) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3440955))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 8265006124671624773776) (lf 8412580088802280210486) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15369576645) (lf 7305766418486741418004) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394278) (lf 7969885260326791331908) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11611119757) (lf 900825487650652224) (lf 11611119757) (lf 11611119757)) (node (lf 11745468587) (lf 126459138850916) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 7010483408616565243930) (lf 14698537163) (lf 14698537163)) (lf 16712130791)) (node (node (lf 10537312403) (lf 100066027552796) (lf 10537312403) (lf 10537312403)) (node (lf 12550824099) (lf 855785093397463048) (lf 12550824099) (lf 12550824099)) (node (lf 14497235092) (lf 936845490522816548) (lf 14497235092) (lf 14497235092)) (lf 3162391)) (node (node (lf 18143888187405) (lf 15301640232) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211743) (lf 828755799320117260) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332555735073) (lf 15570763952) (lf 53332555735073) (lf 53332555735073)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 9060401163) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 109963645616186) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 8191291198819703324692) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040681643) (lf 8781650087062056714310) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302667) (lf 136348502523990) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 7674476113383164837896) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 8191210137324945391642) (lf 1695823) (lf 1695823)) (lf 1153058410315186392)) (node (node (lf 819742003734659206) (lf 119857237147676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 1044942874816839688) (lf 105015777091751) (lf 105015777091751)) (node (lf 1549304248956297302) (lf 8191291207615796346916) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 3178785)) (node (node (lf 103914654638229) (lf 9150422824656682041388) (lf 103914654638229) (lf 103914654638229)) (node (lf 860289795624386718) (lf 7674737324360576057356) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1153045214564909264) (lf 1071965574777389126) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3178833))) (node (node (node (lf 1122313) (lf 327691) (lf 1122313) (lf 1122313)) (node (lf 1026915284114751620) (lf 9150611986836148224064) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 828753600967917590) (lf 48933703852041) (lf 48933703852041)) (lf 131407076245678)) (node (node (lf 5436088337) (lf 1035953267681312868) (lf 5436088337) (lf 5436088337)) (node (lf 3154468903) (lf 7674521149379438624776) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 972874287273410592) (lf 14966972619) (lf 14966972619)) (lf 3162371)) (node (node (lf 14564139157) (lf 105557411659816) (lf 14564139157) (lf 14564139157)) (node (lf 9076653868811560468630) (lf 6124985642184786214924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 936849888703545382) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3195179)) (node (node (lf 4228112407) (lf 136350985551916) (lf 4228112407) (lf 4228112407)) (node (lf 141300197630113) (lf 828747003763834900) (lf 141300197630113) (lf 141300197630113)) (node (lf 1859747) (lf 972885284000301124) (lf 1859747) (lf 1859747)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (node (lf 10625756967207516225552) (lf 1026943867054456884) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1459221259681833026) (lf 8191102047635353419796) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 128108608643239) (lf 7674737351848366751806) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 24740957888517) (lf 425995) (lf 24740957888517) (lf 24740957888517)) (node (lf 1035927981531652230) (lf 8412724223781565628506) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311039013001) (lf 7674701301061115166742) (lf 119311039013001) (lf 119311039013001)) (lf 1859763)) (node (node (lf 12013707411) (lf 837755296490618908) (lf 12013707411) (lf 12013707411)) (node (lf 97318457409680) (lf 792727002032717832) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839151171) (lf 8191291205416773091360) (lf 5839151171) (lf 5839151171)) (lf 3260685)) (node (node (lf 120409073885339) (lf 13422362664) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 8191048000041778364428) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195679) (lf 972874287944499242) (lf 123710025195679) (lf 123710025195679)) (lf 3277119))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 1026920777310191670) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 7674728321559367811092) (lf 15369543813) (lf 15369543813)) (node (lf 9076870067985174806694) (lf 8191291225207982391364) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 109960223178824) (lf 647185) (lf 647185)) (node (lf 11745452195) (lf 127554355683364) (lf 11745452195) (lf 11745452195)) (node (lf 1794251) (lf 792727003240677402) (lf 1794251) (lf 1794251)) (lf 2039929)) (node (node (lf 10537312389) (lf 102265050841116) (lf 10537312389) (lf 10537312389)) (node (lf 1387172460461703204) (lf 972878683709308936) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232775721031) (lf 855785095276511268) (lf 52232775721031) (lf 52232775721031)) (lf 3293463)) (node (node (lf 10477894764999764770828) (lf 837764092583641132) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691405495) (lf 882802293383659532) (lf 106115691405495) (lf 106115691405495)) (node (lf 12986944728738332016672) (lf 936853187909517374) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3211591))) (node (node (node (lf 13221666949) (lf 1026906483658555403) (lf 13221666949) (lf 13221666949)) (node (lf 24741763391493) (lf 9150593969139103825978) (lf 24741763391493) (lf 24741763391493)) (node (lf 1035941177416278150) (lf 1044953870738587668) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15973564586) (lf 8781650092559614853200) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433735) (lf 1026940568519524363) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 828743704423596040) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8191327230915257237530) (lf 7449747535) (lf 7449747535)) (lf 1007707)) (node (node (lf 14563860629) (lf 123155772080156) (lf 14563860629) (lf 14563860629)) (node (lf 135802102669479) (lf 8191246156226359771144) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950553) (lf 828755801064947750) (lf 16711950553) (lf 16711950553)) (lf 3326241)) (node (node (lf 846764701413228692) (lf 109962706092076) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926223028256) (lf 8191264172823892541452) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214162190496) (lf 999917876343980120) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 837764092583575563) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 25841275035683) (lf 1008916274136924232) (lf 25841275035683) (lf 25841275035683)) (node (lf 12101460473106039078920) (lf 882802294054748182) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 202317522370640)) (node (node (lf 14026940557) (lf 15301927012) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 7305604282303086018568) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 936849888300892192) (lf 16040845519) (lf 16040845519)) (lf 3260675)) (node (node (lf 14564139145) (lf 123151745187880) (lf 14564139145) (lf 14564139145)) (node (lf 16711688377) (lf 7010429357724455305228) (lf 16711688377) (lf 16711688377)) (node (lf 122610245001371) (lf 1071957877524906022) (lf 122610245001371) (lf 122610245001371)) (lf 3391789)) (node (node (lf 10805829783) (lf 981886979388424244) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 8191048004439824875540) (lf 1597507) (lf 1597507)) (node (lf 13134604253569890156580) (lf 972886383511928902) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342687))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 12885426228) (lf 14966579355) (lf 14966579355)) (node (lf 6644359235) (lf 7674566191972782178324) (lf 6644359235) (lf 6644359235)) (node (lf 127558718603428) (lf 127556906319946) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 900799099506311300) (lf 100064618266676) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 30239724199971) (lf 123158724870216) (lf 30239724199971) (lf 30239724199971)) (node (lf 119311039013063) (lf 999895884366594070) (lf 119311039013063) (lf 119311039013063)) (lf 974899)) (node (node (lf 14027071633) (lf 16644137080) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 7305631303900850290696) (lf 16040468655) (lf 16040468655)) (node (lf 12396644407632502259728) (lf 8191210140623480274976) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3482023)) (node (node (lf 972878685320429704) (lf 1116992771199516712) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11585104751532957909018) (lf 7969660049559096819724) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410617757850) (lf 7969885243834116915238) (lf 120410617757850) (lf 120410617757850)) (lf 3391797))) (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 15100813471) (lf 15301640244) (lf 15100813471) (lf 15100813471)) (node (lf 13490495683) (lf 891809493175287828) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288167) (lf 7969930293024530235454) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 95117487743109) (lf 1026920779659116598) (lf 95117487743109) (lf 95117487743109)) (node (lf 162730472685576) (lf 125358956118106) (lf 162730472685576) (lf 162730472685576)) (node (lf 8560226109437932765320) (lf 7969885235038023893014) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 958517)) (node (node (lf 12013756563) (lf 1116978477548339228) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 891809492369981448) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 828753601907441700) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 8043618172539944263818) (lf 1008926169741606952) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 8191075021639542636556) (lf 12685107357) (lf 12685107357)) (node (lf 123160269275294) (lf 104465954111550) (lf 123160269275294) (lf 123160269275294)) (lf 3440961))) (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (node (lf 15235063971) (lf 8412724203990356328502) (lf 15235063971) (lf 15235063971)) (node (lf 56630687899719) (lf 7969885233938512265236) (lf 56630687899719) (lf 56630687899719)) (node (lf 1117020816129425608) (lf 7969930297422576746566) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647215) (lf 13422878792) (lf 647215) (lf 647215)) (node (lf 24741897609229) (lf 107764488560708) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624713357) (lf 127555161243674) (lf 13624713357) (lf 13624713357)) (lf 141303956300009)) (node (node (lf 10256777031044682629126) (lf 109961632350236) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 30239992635415) (lf 7674701293364533772296) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 127555698196516) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277083)) (node (node (lf 88521223397525) (lf 1008900880973856812) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309487) (lf 891813890684928012) (lf 105015911309487) (lf 105015911309487)) (node (lf 141302345490641) (lf 936856486444400708) (lf 141302345490641) (lf 141302345490641)) (lf 3424585))) (node (node (node (lf 188423) (lf 9060401192) (lf 188423) (lf 188423)) (node (lf 29140078338053) (lf 8043681241621995257920) (lf 29140078338053) (lf 29140078338053)) (node (lf 40136939708425) (lf 792721505414021142) (lf 40136939708425) (lf 40136939708425)) (lf 7315693613)) (node (node (lf 7600842271574581133446) (lf 1026943869403299936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915460010125) (lf 7969660047360073564168) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 828753601639006240) (lf 7449731143) (lf 7449731143)) (lf 1711434936395595868)) (node (node (lf 14563860617) (lf 837764092583575592) (lf 14563860617) (lf 14563860617)) (node (lf 105015642742935) (lf 1044949471886704648) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930377) (lf 972874287676063782) (lf 136904298930377) (lf 136904298930377)) (lf 3260711)) (node (node (lf 2214846491) (lf 119858310889516) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 8191327223218675843084) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876195) (lf 891817192172601406) (lf 1876195) (lf 1876195)) (lf 3277145)))) (node (node (node (node (lf 548875) (lf 3539301) (lf 548875) (lf 548875)) (node (lf 8191210140627843104918) (lf 13422362676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 792723704303091732) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365639) (lf 999917876880851032) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 352267) (lf 125353386082356) (lf 352267) (lf 352267)) (node (lf 88859811120682653817520134) (lf 14630469718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125705) (lf 882806692101259286) (lf 119310502125705) (lf 119310502125705)) (lf 811059)) (node (node (lf 1543675923) (lf 1116978477548240924) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 7231862342004387381256) (lf 12819226791) (lf 12819226791)) (node (lf 15101206729) (lf 8191237162221244547104) (lf 15101206729) (lf 15101206729)) (lf 3227913)) (node (node (lf 85231410240267290920763402) (lf 1008908577555300392) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399583387) (lf 792716007184711692) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826911) (lf 8191291208715307974694) (lf 1826911) (lf 1826911)) (lf 3359031))) (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 106113677893777) (lf 8412553067204515938358) (lf 106113677893777) (lf 106113677893777)) (node (lf 1646789) (lf 891813891221798932) (lf 1646789) (lf 1646789)) (node (lf 135805726941383) (lf 1044957172092092478) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 95118293049477) (lf 981886979388424203) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994466657705893576714) (lf 125359358771296) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 8191291199919214952470) (lf 1663051) (lf 1663051)) (lf 7986798679)) (node (node (lf 10182836931262867980292) (lf 8264961085922410414108) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 999895883427069960) (lf 12550856883) (lf 12550856883)) (node (lf 14161584277) (lf 882802294994272292) (lf 14161584277) (lf 14161584277)) (lf 3195157)) (node (node (lf 18143888236565) (lf 15033172008) (lf 18143888236565) (lf 18143888236565)) (node (lf 864795044787617948) (lf 828753600296828940) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690018385) (lf 114361558761552) (lf 53332690018385) (lf 53332690018385)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 136351656640566) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 8191264177221939052564) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355080093896) (lf 8191327255104513048646) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1302673) (lf 123151745466379) (lf 1302673) (lf 1302673)) (node (lf 1351139264859291660) (lf 828739306377019400) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 13960298636) (lf 999900282681540634) (lf 13960298636) (lf 13960298636)) (lf 141303956185273)) (node (node (lf 12282159251) (lf 10469687324) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503578646) (lf 7305793433487435923464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 7969885242734605287460) (lf 66526426882121) (lf 66526426882121)) (lf 3440925)) (node (node (lf 103914386186389) (lf 11543150636) (lf 103914386186389) (lf 103914386186389)) (node (lf 864796144299327646) (lf 8191210129628363997196) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709622460577) (lf 972886382975057990) (lf 123709622460577) (lf 123709622460577)) (lf 3195211))) (node (node (node (lf 1237127) (lf 126453166161960) (lf 1237127) (lf 1237127)) (node (lf 125905692565637) (lf 119859653066816) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 6125057705276382412822) (lf 48933703852101) (lf 48933703852101)) (lf 1648378493358686254)) (node (node (lf 5435957261) (lf 15033491552) (lf 5435957261) (lf 5435957261)) (node (lf 846771849111306380) (lf 828744803935240200) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966989007) (lf 882802294725836832) (lf 14966989007) (lf 14966989007)) (lf 17249018049)) (node (node (lf 14563942549) (lf 1026915279751708712) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651925142) (lf 5682263784414951669772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 882806693175001126) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 2080595991) (lf 8486529189186280128556) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 7305586274501646270484) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007363) (lf 127556101013566) (lf 15504007363) (lf 15504007363)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260783) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 1008926169741606964) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 828753600833699860) (lf 14161633475) (lf 14161633475)) (node (lf 13208400238163494748198) (lf 7305793463174249873470) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1400971) (lf 136348502523956) (lf 1400971) (lf 1400971)) (node (lf 819750800901554310) (lf 15301640278) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107668906181) (lf 999900282413105174) (lf 128107668906181) (lf 128107668906181)) (lf 2023635)) (node (node (lf 1812127763) (lf 8264916049926136627228) (lf 1812127763) (lf 1812127763)) (node (lf 106114751766673) (lf 828753600028393480) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229322158224) (lf 1044943975939096608) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3178765)) (node (node (lf 102815008792731) (lf 1026926274868150312) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 828747003226963980) (lf 102816351084699) (lf 102816351084699)) (node (lf 12913153249393488019486) (lf 101166882308138) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3473723))) (node (node (node (lf 7158066364012550996100) (lf 3473785) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1335331) (lf 105565330604086) (lf 1335331) (lf 1335331)) (node (lf 1876165) (lf 8191210134026410508308) (lf 1876165) (lf 1876165)) (node (lf 8781695141208057757862) (lf 1044943978355015748) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 6346382602072256233604) (lf 1008911878707740736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102815948431523) (lf 136354743648356) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695947) (lf 7674566195271317061658) (lf 1695947) (lf 1695947)) (lf 16712130743)) (node (node (lf 10537312389) (lf 8043618171436002656284) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 882806691161735176) (lf 12550824083) (lf 12550824083)) (node (lf 118761350267028) (lf 972874287541846052) (lf 118761350267028) (lf 118761350267028)) (lf 3211543)) (node (node (lf 51129505521685) (lf 15435874344) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576148527) (lf 8191120057635816423436) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332287299617) (lf 130854233178222) (lf 53332287299617) (lf 53332287299617)) (lf 3260741))) (node (node (node (lf 11074117765) (lf 123154362793995) (lf 11074117765) (lf 11074117765)) (node (lf 29139809902627) (lf 12482953274) (lf 29139809902627) (lf 29139809902627)) (node (lf 927851487757353094) (lf 1044949472692011028) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15235375275) (lf 8191327260602071187536) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433739) (lf 1106006) (lf 1433739) (lf 1433739)) (node (lf 103915728511147) (lf 7969624018563054534664) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 7674728324857902694426) (lf 5436465227) (lf 5436465227)) (lf 1153058410315055288)) (node (node (lf 10805764245) (lf 8412724189696705167388) (lf 10805764245) (lf 10805764245)) (node (lf 105015777091735) (lf 7453376393276635529224) (lf 105015777091735) (lf 105015777091735)) (node (lf 1549304248486510664) (lf 8191327236412815376420) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3211553)) (node (node (lf 103914654638221) (lf 102266124582956) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 7969885229540465754124) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 936859784979284042) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3211601))) (node (node (node (lf 40134926016521) (lf 1138728) (lf 40134926016521) (lf 40134926016521)) (node (lf 125355399856260) (lf 125357211287616) (lf 125355399856260) (lf 125355399856260)) (node (lf 12101460473106039095364) (lf 8191102048734865047574) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 7449976913)) (node (node (lf 9731940489) (lf 1117018059967332359) (lf 9731940489) (lf 9731940489)) (node (lf 4228243499) (lf 7969669054559328321544) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 127555161292832) (lf 16040714443) (lf 16040714443)) (lf 3187075)) (node (node (lf 12416458889) (lf 109955995041832) (lf 12416458889) (lf 12416458889)) (node (lf 12953526455) (lf 6272559594774731063308) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 972878685722574886) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244331)) (node (node (lf 6375596055) (lf 837769590141796404) (lf 6375596055) (lf 6375596055)) (node (lf 7121298999747529801888) (lf 7010456383720266088468) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876069) (lf 999906881764573252) (lf 1876069) (lf 1876069)) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (node (lf 10805829789) (lf 1117015860944044084) (lf 10805829789) (lf 10805829789)) (node (lf 1459205866317692932) (lf 1044926382947483668) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 135805726957799) (lf 7969885257028256448574) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 80999653353768227677749252) (lf 1138740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 8486511200076538052698) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035209) (lf 7969849206241004863510) (lf 128107132035209) (lf 128107132035209)) (lf 1728691)) (node (node (lf 14161191059) (lf 85767678754844) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 7305676339897124077576) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5839151123) (lf 8781587015776552484896) (lf 5839151123) (lf 5839151123)) (lf 3326221)) (node (node (lf 120407194820755) (lf 123151745466408) (lf 120407194820755) (lf 120407194820755)) (node (lf 846779546229620890) (lf 792721504742932492) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123160269373646) (lf 127555161374762) (lf 123160269373646) (lf 123160269373646)) (lf 3309887))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 3422871587) (lf 1116992771199778870) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 8191237155624174780436) (lf 1630279) (lf 1630279)) (node (lf 136904835916005) (lf 1044949475913236548) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 385035) (lf 1008916276754251848) (lf 385035) (lf 385035)) (node (lf 12550791339) (lf 101166210785318) (lf 12550791339) (lf 12550791339)) (node (lf 14698537163) (lf 7453250302382673575962) (lf 14698537163) (lf 14698537163)) (lf 1693419988264583256)) (node (node (lf 1237015) (lf 7379562406379015110684) (lf 1237015) (lf 1237015)) (node (lf 1387172460461703188) (lf 999900281473581064) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232775720983) (lf 891813892295540772) (lf 52232775720983) (lf 52232775720983)) (lf 3326231)) (node (node (lf 10478164982626875818004) (lf 864785690750517292) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691405487) (lf 891809492638416908) (lf 106115691405487) (lf 106115691405487)) (node (lf 12986944727638820388896) (lf 972881984928546878) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3227975))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 13221798021) (lf 13221798021)) (node (lf 55528357437477) (lf 123157785346106) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035941177349128326) (lf 1044957169273520148) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15168258218) (lf 1044957173836922968) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695879) (lf 14630469639) (lf 1695879) (lf 1695879)) (node (lf 103915460059277) (lf 7010429355525432049672) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 792723705108398112) (lf 5302214727) (lf 5302214727)) (lf 1007675)) (node (node (lf 10805764233) (lf 9150611967044938924060) (lf 10805764233) (lf 10805764233)) (node (lf 135802102669463) (lf 1044943974328483848) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843417) (lf 101166882275366) (lf 1843417) (lf 1843417)) (lf 3309861)) (node (node (lf 846764701413228684) (lf 1026915279752052780) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 21475368992) (lf 7969930265536739541004) (lf 21475368992) (lf 21475368992)) (node (lf 1859683) (lf 127557845778520) (lf 1859683) (lf 1859683)) (lf 3359063))) (node (node (node (lf 9740205152082650513412) (lf 981879282806915083) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 30239321546787) (lf 13422477384) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455614661) (lf 891809493309505558) (lf 114912455614661) (lf 114912455614661)) (lf 24696963152)) (node (node (lf 10805715081) (lf 15301640203) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 7674539163777948139528) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 127555698163744) (lf 1712209) (lf 1712209)) (lf 3285391)) (node (node (lf 828750302433935496) (lf 125351036878888) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 136352328261814) (lf 7231790286609372577804) (lf 136352328261814) (lf 136352328261814)) (node (lf 120410684874907) (lf 7674701309857208188966) (lf 120410684874907) (lf 120410684874907)) (lf 3440941)) (node (node (lf 12819112095) (lf 1035930175722176564) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 1044919785877618708) (lf 4765294659) (lf 4765294659)) (node (lf 13134604257418382180388) (lf 999907981276201030) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p33274 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24437b8fc09fc720947f0c7af0f5a0f7a7efc7430f793e3e7c7821c9fbb100c2594fdb82123f5a7ecc7bd0f9f20fc3e74fd7812e0c040734fbd80ca3ef279ec0651fad1efe0648f3d028d1c8606487210e4a20f4416870b0f7e3f5e03d800708913f56038830301cd3f4e23885069f9307c40468fc89fa3034c072831c9f9f13bc2d44fcd89de17042d24fcb86921da27e4c11706923d8a7e3c03b01453f1606983208eef1c3c3bb4fc189ae01942018fc09f8701947e0c46b08953efe2e785169f7b001c03d472b8e5603227ddc065028d3ee61a282969f6f1c3c3ec4fb5885618227d9c721019109e613c828c9f63121c28b4faf80ca0a8401f80789e93079406780e107723c961eb83208ed301947a487fb0ed20a2c00880051e493d2603287130e7a3d223cec8190f393eb616283189e5b005c0648f2d0df11dee3fd877a8f6b20b43da4fab84ee3ea612182ec8f8b1e843e247038e0603227d3c05705ba3e9612182708e471c8c0644e978192141c74b87209f473e0c1ef4fa19eca086279bc2411e6d3e7e03280eb013e01ec7cec70f0e353e6e08b8144855b0e0c1564f998b12146c2c885769f2f16445574f1780e23c5a7cac30507a13e360708f8c9f27023c1564f91825a15240c04793908a1e4a39ac735107a1cb40984f8f9e7e1d623bcc8190ef13e3606783209f1704141904f898fba1e8438f445780e613b420484569f0f0c0c1904f5d812603ec1718f5c9f0b08cc2ee4f8390661e9a7c0c5ab0b3d3dfe18182969efb1b047bdc6e7106221144214f79886e18227bbc78b0edf208c3b74f758abe14d278bc3031e2d200e40185ba8fdf21143f74f738c7e181a419c83510651ca639480c88f231a9c194833e8e131c243c84f7186520cf27b7c20507a9074e07c81d29edb13c4073470181ee1c027b5c24104e13c6606780d51e311dd615780c91e5a1dd23b9c83d0ee53da611e861105213d9e41687649ecb1d64387c82d0e1d3d8e03380c91e7a05327b0c84f0f213d7e353833d1dfe1b0238cc83f0e313d7602b80b69e9f023c034823d1e9e0abc3b18f5b907e1dd27acc0691e9d1d860f381b101920284381c721107a1c5a380c093009a02da37bc7c501921c0c39542658ec21da437b87010e161f0c1324f578e4a0322132c26500f93d56064844b0e4a3d4e41687be9ea31da43fd87c29e9f08f41464f4d8806150c2284f4b822e1bfa7a4c079000605127a3c0511d513d1604c8f4389d6039a7a0cf3d01911bfe37f80c89e7f20b439c4f3d8e7220b439246ff8dfe1c9a132c0070895074e04981d31e31098641e873484bb0974132826113913cee033803f01e23ce603c8f1b81923c6c3854f37861e01c41aa82969e6b20643a3473b84c62a4237fc6ff0e760512790cf210ec13cce0f781449e63190413b4f2f907a1d823a1c83f0e851eee41e87ba9e5b20fc3914f2b87ce0f42794c7550435069e04a81a69e4f033c18c47678e7620643b34f25828a01e4791c7351e4320f43854f1f907e1cba78ec7010ed109e63b480c90e021ca2139c273003e09e20d5c095024206aa78dc83d0e413c6602a80b69e2f090414b48218cf61c1e38388209e2b1aac4f14f1380e6102422d4f11804200d41384e8f80a63a3a420c8410dcd3c3e21a85329e1b02540d54f0b89f216a21e7c37b0dad0f361e780e107993c262a885051db53bb677687909e0f092c12686a09e0b1584781c6430da93c0605584d29dff20c43c3c8450f0d3bf62908efb885e14ca382c8330e0a1e9c1ec4ef98d5e111c2a24ef78a4214d277ac6b70dde0de436b47a39d7200da384c7090f453bce3d1878f909e1e3a778c21507b53bbe09c81dc8f131e241ed87050f4d3bb642787849d770cfc3f9c6e71d761e223f6c327050a0d323a5c7ed109e1d2a3ccc7f3100e1e62775c84f0fd91f7e42787de9dd31d3c773c8350f113b9618582c29dc710dc2654ee18d2a3b7e2ae86ed0da93b7625e84ca9db71afc2dc8803906620d44014245848a090c1cf4ed989f23aba76bc6ed0db53b561d2839e9da7033c06985a09da313e410585a09d9f0ea43754ecd88d22d7a765c07308ad3b263e08ec790321cea762c4591d87186c31286a09d83036406f80369d7f1a942ff8ebd8dce202c75dc835108d3ae612282470d413ade03984f308ad3ad603986d50d6a117a759c4fd01cd3ac662d8bf30a823122757c2010b413ab635a86d89d57033406d82349d5301b424f80869d4f1724752c4ef0a2d3a8e1908ea181c208d274fc6510c961ad43504e9d80da04040434e9b80da12640434e99820a0fc41904e97907a1f5274ac3070ce9174e2e986ea9d27171c3754e918de21baa2d1c4ed00e611fc20484588b3f168c071859e9d0f13b47434e8f80da040c24a80869d1b08042e48e8b89de1692744c4ed0916115a743c48b0a2d3a1637383d9108621143d24e83875a1baa740c3ab0dd539fe2ba86e70fda213c4204e7d84920b0a73dc6a30d8217ec73cc831101321144044e77859a1456373878110462122286c50d0a2a039a73ac6ed06f639ce2b586d69ce304a40d24e6f8d361a5c31c863306220a5a736c6a30aa21b12361c6a30d5a1b0a735c5230a4a00da734c6650d010e1636f832d07660e12733c24906120a7a732c5890dba164428d85749cc7199416646bf8d461afa23bc44708ed) (ReplayFast.packedGroup 6 0x212c764814ca163010c03380ed215a210c857c2610e2d42b60da809ea15717b432c50a98082119c22590a79fca01ea852d0a31b9e11cc6e250a388ce11b46e45081808e4202850c2030242068a84fc57b1ce142762b485d6a137027c824821aa133040474dc0531d35425e0fa83490289425607780450145424e0d181a702521602848c109063940262fa9008a11f15bc2d0508d89de169a315c033023a047c22f862b0c5e1a82845c56f0b5142262908586882b105420986a0a10f0c141f2907e87eb421c1f7c3f507de1baa843c0b506454216276845887c70f8c1f486eaa107121c765428b84723ebc790828aa103096c097507f82120c8283ec10520c541ee2418458a0f3136c3e6507780de0824073507587da1baa839c03b08e201ec838cf9d014141be77983d8a0db179c302505d87a20f4c1d3905ca0d716244145069860e0c62833c307063941961828f8aa0c70f9c190506187060bdc3a0877320c200441585061870607c40c7437385ca0dca82fc3d320bb0cbc1cf505b87ca0c1419043c18782039a7f4c305041a3fa282cc20d1d65415e33a90558bda197a829c5b70a0d41461ff8448a09f04640aa500f841201bc807504d80663b2a825c21b0142412638c8756a08f13f480a504589f2117a759c3131d65410e27c845ca083179c32f503f8bda18e281ecfb70a0d40ee204903989f23b2a754c1031d5140de01d8078a06b06cc098503389da3b2a818c33d205f1e1c3d283d8a05b16dc10d502b89063b2a814c62108bd409e0a3876705210dce07c8372a04b180c3698650a047161c2d4502181a2033c1e842e785ce1baa80fc4091d95407623a8080a037051c130872ca033150c0a64f298f9a3ca280bc5c10a2d40561898674904f209c10d50138812117a801c38107953fb6306845e9fd7102422c472f807a1cba7eec3ff08953f4e276845e9f93198c4034fc78faa141a413cf690eb11f863f088269f871cbc03d4fbb8c0609ca7d9c77b055d3e7e38d8f698e6204c2207c40f081a1a827a8c0791e463cca7a7c31307a5211e42388050b710dce2e9851686d70dac34c83729e9b3d44225472580e21c92381c08b0e0509e603482788ec303b43b04ec580e63b1237bc4df0ded099603582649e7707a479d42ad811e0ab2766c0f31fa53a8e0488fdc8b3313a42cc484f85f63f22426c06b1ed1212e2708f4c9093022c7cf4845820a3a8a421c1e9200520fe0398fec907b01cc7f5483583d23eea416c4d91f85208e0458fc690370bd47a7481980b609c240ac4751d9901f6032807c80f3019403c407f80ca01fa03dc06500f5020603280808aeb1b742ba45fd8d4a17f20c7c08d031d0a2e034828a8147022c05140a581160292157c08f055d06460468190832702340c9444d80d61132225c06b0895027e045809e89630244258444980d61122228c06b08a1113e035844e851f01a4147429180d20a42146c06905190536033814c828f019c0a3414980ce05220a5c0670295051603381448143022c05043418d4e0d0219fc6a7067d0d0e3538342867b1a9c19e42b1811e0ac2259c09109651b0635186c08af31b742bc45778dba15da1c4c6df07110e1e36f83868d8b1a8c36245ff8d4a17fa2fcc6a50bf117ee35285fa8f8f20d43e3476d906a1db2405c8351015201e42288428efb21143be474d908a1d3237dc82d0df51f9641687e48e6320b439847cd907a3eca37ac83d0de91ebe41e87cc8f5b1ebc3d6478d8f5e1e323c1c7af0f051dc63d787708ea71ebc3a94805900e20123f0c8070fc11f2e40387ca8ea3201c3a84811904620523e4c8230f912036411880c8dfb213c37e47fd909e20423d0c7a10ff91fae3d087ea8fbb1e843ee47b98f421ee23fdc7fb10351d7e3fd875e8ff320643fc47e790321f9a3adc8190eb51be641f86f88f6720fc3d946e7909a1b9a423c84b0dcd210e42186e6905721243734829908e1b9a349c82b0d25209e41486928dfb209c34940178dfa005a37dc6fb002d1be637c80168deb1bd400b4fa181e201947d04f33822e019c799500b83ce402a7bfc0711efd3dc63538f709f331b747cc4f058d6a3c12772c0971dc9404602f8e9a9d1301cc7444e8782063a1a753c1071d4d0a5e0388296853f01c414f429b80e20a6a14cc07105310a76038829c8587025c1614e7d812e39f222cc07308b105560378154816f024c05b408780da021a738c0951ce1069604a81a4834702540d141a9812a06a222dc07308b51176039845c9d6f104475b4e9d80a23a727a3c1031e8d399e0388e66a01f0c4c7b6472f8e1a20fc39781309f433e8403c500d858a09c2805c08d022206bc0c750098be600da803c78b0f03208c3c04ecf8de23b3a7cdc1f100d20d247cd445f80e6117a3cfc2010b511e6e2e282010b4d1de61d2839c8e8f1de43a347658ff61e7a1fdc765105a1e6a1fbc3fb0dd20fda3e9c7a10fa51d0641e8740a00b13c42675003821e0512800c2ef1fff03ec1904ffd82123fee1bb83209ff302541038fe89fef090413a4ff5819e034c2d44ff380da0144043472789f218f2064c72701913fc60b283749fdf15a42ee4fed8922021a7f5c10909da039a7f4c1091f7313bc07347038e06028a39cc30706411cce40c87328e4b019406480650e4a20b439c8fb902893f9e0478f629fcb1eec38546f780ca)) (q (ReplayFast.packedGroup 6 0x40c245acc651cc20374066807300da22d4234847506422c9a45ac8c3116a222445f88a1118216dc1938263067a33a63c388f58f4a0f7a461c07300da23ac40a88a1050a230c35a91de91d718fc47a850511d531be1ff90a898cb398427f86bd01ba0334039807100da00640138c650956191413b8321162a31dc26c920700e201bc0798ce918de15042ab87e71e7933a6038806f007e31cc03d85410e221f9c2ab4c7780e601c46b14c659cc2481c06f80db00e601c445f85b718ca35c46c4920919d1319606f80db00e201bc45e854118ea31dc63292098b4205b477b520780e601c4036846908ea2c628f0c5210b4135960388d6491eb18fc32291e0914f229c14288f4910f221c1428892a40b0a845965203a27a48068c4833ca3ff0ffc20f51fd87fe47da8fdc3211bb147ce1d8837491d7229414288ea9cc3394c730837d0aca47cc8fcce5701ba47d683f8ddca3e701bc8f98caf23ea01bc06e907f190d47de38687b3083d47d61be8e60a3e739841be807311ae1504724807301ba47c683f8dd0a3df191413b4e618aca394c73051ed80de01cc06f80cd0a2e395c6578e4908da150445e4e6180de01cc0388e0f1c1637fc64b8d790a82398435a86b723d7234c451828510cd398606e86d70dde41fc6d94e5381be036c2d34d959b2a394c3088e60a21b0eb488651e9821e1efa8f3c0dd019a0c828f2c0711abd478e1508d2aa3c3228414288c2a3bf01cc03891dd8bca18e28edc019004e09da8ecc0df019a145a79ec7110f8211ac79e51d78caa195c319426584ca0a32779cef307b5475634d869f04a5474e1ff84650891474611c91cf85fa0a32014c021005200bc01a8e6b0a6d47363da87d0a39713ec22c51c98c5245822bdc57b1e19471e7838296a38b0e9c37551c38ae6064a8e0c1ef022e05328dfc06703ee1ca28dec0cd0196102c02e8036a3770bd414851b9824a05528dbc0f7010d46d621e805b0c11073e0e79104a21f0e8c88751b380de01b41198180a36301c414c802d01cd1d2e41888090bf107063a581c09fa712a47e984aca35f158477d43418d1e0d028d6c6870d8146ae25e84d0a33317948cc51a9875a02d417651a78abe3bda82ac099012e41528c0c6a72301469658b8d6f08ce35c28d1c80f0ee20a8a8d0c80b103d467e0968340a33b20a4773833ca3371bbc2b286d69b4f10d42544c7998f2357c1a48da6a33319043025197813202542c24bf598022fd40d88b7aa32b20c43605193867e1e3441d86bea3230fcc83a518f8126006c04b802d04ee0bba8c6c55b0a65462e2fd9189901a1e2a8c3c327067d4616049809503c1460e0498095027207827afc3271ebd2eee1638bbaa3031fcc7b8517f8132025c06c80d722fb415c32e517b81b2035404c80950b4e16127bec6a31ef945e604c80952111186630c86a0904320844155169905620342fc4cb585da035c06583209807006c01682768cfb20ac383867c97471b7c4034b99973245a460181b317452e665cc8cb497ef1e345fb51778a2e133a8bac3291d7545ce01d807b1f3a208a8b8c093012a08b40ef516f81ae032c18e516d8dba201a8b5c6a30d7e20c440488070d1217ea5fbc83b0d812e665fb81b5173145a60d781b116f9459e1848249053145967918144a2c70c0c8b0468d8d0a1a342a242c98d4e1e1c40382c90685093e12782510d4145861208298a2bf01a411c86f4a0f7102483d515d820a0fc418c515b89c6100c3088450a2b318442275157822e1efa8aac09109c21f328a9c2fb03f23d5a687c0f31a69343668685af0b6e343a686ce430b6634328a8c205072a068a8a7c10503fe039a8a6c10522970804073514989f611728a3c3010639451618082d52287090c161514199f636ac6f381ff060a0f9c1e5513f979a010c619513d8cc6442273cc5ff1cf21b0289dc67b22731c1c41b50a7a14e112289bc10701f22e1289ac573096544ce79a871d0141063e0f78117031d44c60248130a25f025c18580e6a25b0c3c14b4fc388e63f0a895c10f022e2dba894c1271e19449e37c870c8f7f019c3df47778eee3e4a892c05f2247180c13b512180be00da88fc23b058e3e4a88ec5ef0d721a8288dc317075202b4176511981ca034c14c801f010d445e101812102a943e627990f89e8307a47a0814aa22b08141ca830b0795444e1ca8ee4a2230ec4155839886470f441c9905c86370c8c068831aa21f0ef41978398a21b02d40f1510b8ad63b5a884c5e10bf5441e37786eaa20b046c0d151038a1e1772880c42f0a7521063318840a1ff14cc34d8604a1fb148429950fb89fa19d287cc41108b143de05a82f0a1eb1a9c41550f390561c1c34050f18b1216ea877c5210a7143b6045808f059d1e563ca8ee70f2143ae15d8ed4a1d3179c32c50e7897a161a872c4bd0b01438e40085b8a1c306742c150df86160f4286ec7b30fad436e2f585e9006d43062c690c0a1b312f486bc5210b0143560ce90d38a42160a868c6950c1108c67c183da844708c411180e6a19f04e429a50cd874a1baa865c2bb0cb543261d186eaa18f0aec1cc50c586520e22861cf7b0d7d4306046808b042a07027b7c30b072a3dba85fc01d04e142f620484811d95412610c9049013d42ee02d8276a1731c643de50b788963f9403e50b585fe2eea7dcc201020e3ee2859c0670a86) (ReplayFast.packedGroup 6 0x3c401d8faf0e1a1c6441180a1058a0b1c0d681b11b360ebc1c78cc295d3171c0398ae91bfd171e06e80730de2304c60e85c723e1307603991e71b9a11d46e74c138de20374235846d1826171c60dd1e71bb1304e8fa8e5687172b6c2a2840500e601b41c58b2f1826302437891e7164d304e5978c13181201b437891e71659304e597806d08d2302437891e7165530260b685dc965f01cc0368b39167a11a459d438b880a151456d8b2f00de01b42e4838b030d2ff657e83a503452c8e5af846516a90e2e2a2840515b62cbc1c58b2283b3033400c81d897e70fb483f4b2381be036c29985210b512c0e013843721750e2e26484c30a8a101456d8b2f0b92171c06d807300e201bc036838b21923a4c1f083ed039e2c8c5938b15165a2c0c5768b29159a2bec2a084df01da213a1c5c4050992130c2a28adb165e172406e907f1d260e2c5f94bf797ee461a1c5c07300e201bc0368063164e2c545968b0315da2ca456681e90a82024426f80ed23d62c8c1c6838b15f62c7417a915697e710142a28adb165e130c74980db039e037c2979022965f0374039806d16d22cfc5ae846916ca2ba4378907f165d2ba60b685d895cf0374066831c95b7157c2a2486999fa11ac67d48579be617046fb454590ae101429884050a8a215c434846101be03340368adb166e118c90f4adb90ae05d420248698a6211ac23080df019a01cc28b81752431215e2a2846101be036c42b846b0b4e47b242bc0df01b601b443485a716d1151656d840510ae151423080df019a01cc0ba839124352b6e202885700e601b40ba8b3891cf118432848578a8a037c06d807310d2393c346d1e10a6515162de840500e601b4013854509fe14c4346886910ad15162de840501be033423085170a892336343833e90d316f4191886911d91516039807100da009c6c28b590a621512434c54f1199215e5ad85458a3a489c43485448d1b01cc0388d87240e36122a2cd4f08ea353228ece4b08ea3942202c5bd080a01cc0368ae315b631146258c2f08ea311c369854511da215c23880f3095601c460c8063086e233428e88e68a8b10140398adb15ce311228ec6ab0d7e20c441788090fbe1a342a285fd0a3a147c01f8239224e3eba573c07300da2b8c23a855f188d2b6e0368073080a31240378ad90b8217240c04ad988c24762202c46101be033456c846b08da101462e8c57202e317a202cad90b7a118420291d908ce11ac61e8adb23b6304a56dc071183621a61508868880b2b64233846d08d6101456d855f18a52b6e06f80db0b82101e77b85a8880b01c4037806318b6315460e8bf3187e173c2e68c09098610145fe8d890a561602202c11703d203c426184c9189e2e2426f834b836248421a3c61105fa3d5c7a984510026101c2028f6306960d1c35f86fd105d2b660368ae900de2b6456e85bd1ca62b6c0bd8ae708d2150457285c91199394e036806f042206042af806d1ca62ba22dec46101be033403685ab0a0a16f485b851715c948763e08f531d8e3d5c0058146a16f16ac19190b70a0a16f423080df019a01b490e921f8a2e2cea90ec1750b7a01b406f80cd08c2141428b8b629f43179430347cb8f9620e2446c6510c9e17943044761811a1d822ded21f0b7a05d490e45bda446487c2828461004e489423692290d8a20c441c8787100a16f42dc85890b1a3e8412a9227068643f4446522b8f9e1d8a8fdc2fb1f953e8606f80dd019a01c40378517195a36346a981e9007e0a847d083d723f548a6912846d08ce488c90f850508c20c8c06f80cd00e2009c28b8d8d1c76489c6a982a110e1489e30190baa44b0c8c85b850508c2037c0668073244d488e90f921d24464892913c5171c8d489619190b700e605d47285223a43e4874233846d244605d4722522388da487c282846101be033429885171cb1487e282846101be033490f851718ad18ee3c383428c6f18ec34a8636a43f141423080df019a01cc90f85171889487e282846108ce476461e84370646194290ec50508c2037c066921d0a2e30c290ec505243e141423080df019a487419190b6a44338442368e00a43f1184039853123b2486290ec5171c11486e28b92199bf6485e2338df2a3cb478c8f25215801e11420ecc1d9016d476e30191daa427180c1718274a423022c01d80a10e361c5c3878f3f0f9a01e41408144a41f06d445a520d84c20512905c4bd0cb148261728318a3d70d2417d8f40a16f15442a588d4a15302d42695031874e0f42730c1ef22ad362606d8025034a47147864c6581ba036c1f083d295c320c4475c7870679230e1318f70918309a433385fe916b3e7c05048a787222ce2443c06d1681219e0368aea90cb005400290b68647159419144ab80e612ac2358471187512ae039806d15c6118c570439188d611c46f843239ca60c8c730807300e201b400c802716d2364c727846b07220a847078d571cbe0dec4758276872313fc039806d07210c8e73084ff00e601b4191886910ce152c1c8c865085e1292191c07300e201bc19186ef1dea0df47298d790dae37fc64b86b511810c8e25586b701ba036c038806f00da0dec0c3836b06e23aac1e88391064512ae73084ff00e601b400c802718ca22d425586450c8609dc44388a704c6033406e832100e601bc6988c71118315048f548bf864e))) (q (q (ReplayFast.packedGroup 6 0x3d4036807300de2bcc0f4810f028e3cfc3ac87371eb601c458c80db004a023c17a823d0f7e3e4c28083810436068c0d78afc90b706d442d48cb819a006416e80b6915b023c11e86f890b703b4050440780e601b40eb817b16b5075e036807300de152409680db004a101c56e8ad303ae2bf40d281c90301075e036807300de2bcc096840715ba2b4c2a4810f01be033400c81ef028e1cdc3a181d7016e2b8c42d88cb0a76063426388ad16ae0e948e186eb16ba172c7574ae380da01bc7c841d780da01cc0378af3021e07bc0a387371e3e1d0c56e8ad30a9204b40d68131032201245a784c716ae15cc5ae818101be036c0eb86eb0b96168256ec06d00e601bc579810f15ba2bf40f7901b15a92b76021806d00e601bc579810f01ba036c01281a5035a04c4396873104c21c6c0a380b903d2027c58382c522ba2c9a203c5491ded0d1e0ec806d00e601bc579834716b614fc2038b5c95ab010c81a4ad18e621d120e5c0db004a072c1c681a2880f04b406f80db080d0d1e2af834687c301b4039806f15e607a408780711632037406d806315a2086c3ac87571e7e1d0c4219097068a2d141f083cb07020e348058afc95a301cc03681b515a6036c066807300da009400c81ad035e2ff405b4ac7836a412a3e5c6970a6911e602183ed81da483a1a3c46101be033428b834686971a6c29c434780da01cc5ac8b3900de2bcc1a38b5b02f62c1c1a585b311dd0d2e039806d00de2bcc1a381d9025a037c06d8b5d064614142d088ed0a421aac29c841b0d7e1f2c23c43478a7e152c2a7832311d9076623080df019a0fb428b81d9069601cc036834716722cdc2318b3a868f0d2c0ec8346958b01cc0368b051612118c583486780e601b45af8b5508c62d9a1a3c867068d239e56a846315a12356592846316550fb62af83ec89571734375434780da12ac57241d987da157c56c834708e207641f680731bf605d4622486782ea0fb242ac5cf23b10d1e039834b03b237c41f6817518750766235846703b20d2c1f6846101be0334039886711ce486428b80711ade2b1c562854303ee13942a480630b9e33e42b580f110aa23541a386c5227219fa473c3ed0696119c0ba8aeb1849219e0378c8f02ea2fb223ec5cf19f10d2e1f6853103b22b8c2728add07da163c06e80db019a01c403188e717de30440fb854308fa219c62b8c1f098613242e785cd18a22e2c60586eb012203ac1a591eb17fe30b461c838d23220c7c8869092982b1ef43e4c7cf096111f60ec8ae307da2b744738bef1822150c20d85490da6305423e87c9106e1b1446a4c1587da2b740ec8ae311ce2fbc5758c1516f213246154c1598221b4c5758c2b098603ac23086510c9e180c306807100c630546148c0f10963f947d74c1181ba01bc5f885cd0dd62fcc5f54bef91ce2b7423091d918562bae8c891e691cf10dc571846b15ba01b457583ed0da6239a571cadd07da07640398c4f18ba3114039806d15c6312c62f86d300de2fbc0fb84db01e601c460c846100c6310c7ab870f0ca2180c7d78c1098bf01c40398c1905f6309c61a83e523cd310e039808b01222e042638c4298bb14c41f64c4f87da30be2af8ad8869703c41a54c018f1a0d0a56ecadd08c20fb406f80cd0a6230bc7df8c00985f01bc036821102fd2b761f6807300da14c456e8c2f08d630c2624cc49167211cc6f84c4988da119459b4b038d561afa1a5c11706950fb61f6806f160631242368c8503b231242a188d698930fb4039806f18fe07641f680731b9e14fc46b4b2f8d823bfc19f4b0387da01b459681d907da01cc0368b270a7a235a574d07f07e70fcc28b4adb81ba03348ec907f07e73b3c18e43ed83b20fcc56d85c707da479a56dc6e90b1e118406f80dd019a145c2ec83ef20fd0fce23080df019a01bc03683f30b8e145c2e981868b8f01cc59785c708da11ac70445c79bfa11d46fd43f38dd60fcc8f345459c6e11cc728440588ce11b4722438b88da11ac72c41d981ba10142a28adb0716171c574846b08da07645818e0918133a642ee4b0388da171c037806d0dd631240c380dd17e507661c58ae908da11ac202854515b6171c5818adb07162ba40ec90a28b7b08f413c41d995b60e2c574846d1bbe151456d838b15d211b4604806f190a10142a28adb07162ba42368c490b7a036c03880271ace33d491380f103d234dc7d7870b0e221dcc3ad821b043a0f5c0ec83a5039e33140d884c9178107660d680711ace07641d78bc1070206c4662838f1b3a0bd488f4c498b9205b47074c478cce09a41a18c1da31217fa604c5c70dd52c0e6048e0895d310142a28adb0716171c0398ae9160611d46048dfa960701cc6048dfc95d32b6c0398ae916063942609c2f51eb12c0e1c58adb00e62ba42a28dfd0b8e03746094ae98a8a101456d838b15d21724037806d030e0e2c2398545080a2b6c57485c90b8e01cc0378c1d1a2e32a471b80f103d2311c375806f00e632a40388d8b18ca388c17d8fcb05422c0c6a84c4780e6374c06e80cd1ff530fe150828a983b0e2c2a28adb0b8e03740398c139826429483a907e982715142028adb07162ba42e485c7004e489c26486eb01b601cc038806f182643241f083ed039e36e46b18c7f19e22efc6988cc3069203c401d82a11ea1304e039807123ce358c6788bbf1a62) (ReplayFast.packedGroup 6 0x476c6c14281836a022c078803d00c6006401385bf00f20a0439b8719201a027a140c1e901e200f40878843106a0a0413f8441088a3cb2221c10f088603c423580df01b601c45d88bad1f5e1c2c130828b0b4e2f82221c46b0886171e5758d64888703c4235803d021e018c22185c395d634d22dfc1b50e5d110e04584428a0311ac28044438472110c7d78441224d14065758cf2888708e4150808b01d63ebc38582611e5e457c0a3844301860a321f7c1d9014604b41f7846d08d614042df91b3183516fe0ec812d00de01b40c081d9025a14048d985c90b56028c1f7810f0b7e028c235846d23f116fe0fb84e50a860a2c39f87a10b2d140605183ef08da11ac0c78ad915d637621f7c3ef014611f62a088d687df0764096806f00da06040368b2d0eee063a1f0c3df0b7e20143d5418f814607640368019004e063c1f08b3b08c6221c59b8b2107de010c0238acf24262c321f7c06d031e07640378aef07c2171c05183ef0a862c8423e87371e3e2b74036806f15de043c0388b1701b6033409881ad0abe08d41f3836b166a0d2445143ef95ba063c03683e116760fbc2e3447d95ba063c03680a307c22cec2e381d900de2bbc087828b07df2cfc2e282878a0a23ba13ec0430116043c0f4885b01da1c6c38b8f3f0df61f341438144831f063c07580a308d6119c13e8daf1b5213245dc427d831e03c407580a308ce11b423080df019a09f428b83ef099211f46fa43ef9742173c5e5427d80e6063c078886901ba03341f78320831f028c235807300e2063c13e92191aea38347d791db1a8109f6051846708c2037c06e80cd04fa2ba46d443eb9d9e145a13ec1d9007a063c03c846104fa2b6c8ed91e484fb09f42618e0684fb028c0c781d900e235ec6da8faf1a8e01bc64c810f00e6488401e807908c2018c04884df080609f439b885519fe210c0f485c305023d5a13ec06f193201c46bd80dd019a018c37c88ad04fe09f46d186ff05aa07a40fa831919fe0f9c6f741cb89be100c258418f8e16098438680a308d60764038806f031e2b741f085c7192635d408790971bd214040e585c50516382a0e5c1d9014611ac38c803d01b600942638bc9014206b40d98eab199a0fac0e5450183b2028c235806f1926043c0388d750e1a3c7c385803d00c63814048840322be22b46a08da1026206b446584ce87c32b7423080df019a3efc03681d9025a0f760378184851707dc0ebc543028d063e3858261014611ac233846d03b201bc6fa8df3191e043c0c785cf10ae33e42a18834831f028c233846b15b237ca051c46101be033403981d707c2028c145818f07220f720c7c0730146063c70043dd9f7e37ea0e5d0c90345063e14580730146075c0388d7107c2118400c802710aa37ec079818f0e163ebc8918d3e831f028c0eb81d900de01cc648810f08c20f8414588551bf603cc1ee85c51bfe07dc26d85010762174410880cd003209843a08145068a45041c086eb03960e9c1d28cc9016e063c0d98bc687bb028c0398dab0146075c0ec806f00e63244087846107c20a2c42a8dfb01e60f746ff81f709b6140406e80cd20c514060378073192201c46b8806306d6379c17d834910a61bfa1eec0a300e611841f0806f19220a2c42a8dfb0a9201c46b8858f0646141447683dd07620d241b588a487bb01cc6d582111bce0f9c45b83dd1f061b12145c1d900de028c036812d0309028e1f081d703b201cc3bb8af3160e373c23a8dcd1ba601cc2648bbf01d601c46b180a30e1a3ebc8ed8d30814703ac039806f18fe01c46b1803d004a1c6405080a323b606b40d985011a62330c1638b051b360a2c8a883491b712c1e0bd83e095e70f840eb81d900e62c1c0bd8af2960f04b423088550a752bf671b84711c952bce579847508e638ca579ce3508e2391a3bbc3f123cd140e0fa91fa87c301cc1f08cfb15d633c21f0c07300de0f842818afd0eee07a463f477780e637340eb81d901e200f4282821b0eb21cc4039806f18fe043c098472f821e1cba281c3e103ae076407880db019a01cc0388025003206b40da81af0a0636145ea8cd9016e068c162838115e63d7416c8d4d1b4a3ebc11c82f50eed2bce0398dcc8a0701cc037850319222bac63f450380e601c42818d7115d6358a281c1d9035a2bcc0da80730a062f1c5758bbe8a07075c0ec850315fb2bac56e45038a0611c403984c71b89140e58280db004a068c1c08073160e140c57e4b078122372a582c073004a0bec17a8db922a2366a57ec0cd003202dc16281e9021e03c401e807300c61f3439186ff0e163d6c03c850104fe232c7c98d9a95e706bc0398cc915d6330a571c55f0bb92b760ec812d00de01b40bf4ad38b8206021f0c46101be03341f085168b873cfc087884304fe1bea280c07318ee101e1508d3087c30764096806f00da157c0c0434781ba03348c8831883af01cc03681d901ba033459c834703ae2d6c2038b070a02170c5ac83e101da2b4c59384ab232248221f0c5ab07c212aa2e1c5ab00da01cc0378af303d2043c0a38f3f0eb21cfc3d080db004a03d410d83e1035a06bc57e81a50ade1bac2e18b5d09b6164a280c06d00e601bc57981d916720d1c2038b0703d2043c0a38f3f0eb211848ec8b5901ea141410d81ad036a2b4c0368073019a006405b82c50a022c7c16c8b268a03)) (q (ReplayFast.packedGroup 6 0x18d48f8c4fb1d9539f673e8538a3db3ae413851b78aca46da8f5c56d1d59479612d9016a3c308548d981c4a3b700dc19a8868a3b309a445f51cf9cf620c434788eaa3871a1c90051bb80aa02da8dbc1390a7546ce353874f0ea63b9c373868b067d44268c49108837f16340df519b84d2098c4b65199827214e28bac4c70a75456635c85f10d412a86134826312e1256e02a80fb016d254e4a98aa10b16256a4a9c5890b1a254a50bc69b0d2e4562491c43909a5248649089230b16285a490c5890b1a24828afc6ab151d242e2c4890aa2bb1aa43558a98a2b30a5431e51578d3a0e624d5c25b1355454e20d8b56a29f287c2c68926a2830cbc1e38398a24f1ae4434511f8a42441e02f805b0a71438e19786b70d412c1e1bb8b068e0b1c1436050dd865e0e82861c667100d3dee13188be92d309a413189688d7f3dec35f50b78456078a856c78d215942ce40587a6a15b1a1c19e50a381f202da7d1c1a51f460e7284fc6a72339426e1318972a0eb007c7bf47fd8ffa20ba839c5e10d5239ea37ec3270d621bf24fcc6a913f106e60dc83dea0c746241a1505f8d720dc2825c21107bd412635486c0a06b08cc2ec501b84d2405e193833c98033004373500d87460cbc1de839a9f5f0ec41ec4fa3834a417a7c8c32f07920e627c1c399040a069275ecebd0bf53dee41887ef1cc93dae27585169eb31ad431e4a2f8f220cfc1938a2e9e83038c1e94f3d8752441a77fc6a30d4a2892462c063118d223603188c48c1722343054efb8ac63bea62ec6ab18b93bc6185820507a13ba63f790e29d67040c0434e938316431273ec12d067d394e28880e69c6f1bb43754dd79f461afa6e5c21f01cd369636f86a722e9368e21891989b430dbc6c8c203024206926c5c1070a2d2b8657086c49b130ec477848cd900e20a44188ee7119a1b026c3c63f0bca353a6c1c2150389359628286789a9f1ad43194d419dce0d0a69fc785067933f667491868fff3bac3ff4cfb86863b9c3f8486590ca061a309c4470c2533e63558a1499e718f431a86431d95336621886089993017c26944338866134a21dc43b04de1822662c1fb01cd330e0338f40995b0ddc1b54ca98cc61b9a444c0631111324e1808320991f3ba41a141bf842a06fa63bc1fb046931967bd86c498bf1ab44fd4c5d8a9a430a628c0ed2135313e105815484fb03b413e4c4b81e63cf25ddcbbb1a59310e0349152987303c410d4b0583ee42ca315c4fb0c551bde07986f695ab198c58248cb89fe232a456c093115915160888ad4880b10142a24c2f83e6470a614c4e722b1307e07780a098370c148a74c19808642b2608c0ef20e50ab617b82ac9817137c751459983f21662426c2f91099212e035884a909300ec4244aeb84962baa13ac05f04e9215e26b88568eef081c3bb4bff840e171a221c0fb0885216e021885a97fb0df48cd4bef841a3d3a421c067108520fe080883e904703ac411457b840e15ea2dfc61d0b7d013602691b697db081c84f4be3861239f25e8c61104c92f2e046808f21892ec627e830d01cd2eb627c90bc96af04b429c4b1f8dba238a58cc26905a12c3612082968a2b14541674b07865e0db2582c2630bf52bf629986970dad2bde12f866722112bce181829c95df00c400e82768e431c84000800f214d2bae1a8829a95cf090414d4add8cc617e256dc5e70c0d2b66063844e959f1a0489c86c4958f1a7c1b84ac59e4601ea476c0511ed511361ff844c90cb413c0c4426590ca0992473c23d2375235608481050bad232e2358afc902b1ae42f286328a3b0404190438b87162d9c40a8b6a87170e2c28e48b78cc617fc8d0867a8af704a42bd48ad80da03dc75948a5809a127c8db427585aa180c12182749147081c882488781de137438148698d42103c433c5f1006d215e20084b290ab0f541e983a3073d214e31091ca8f4304a42bf8f0c880f101c6b1477789ea15f42d2474b8be612ec32c472f84120f4a2e8c2bb05d116fe34a869b1e0e1116181829888870b641f7c059016d0a0620f90dd0a0d063e35485e10e961b02051c611239d018e0c78063014601bc140846d08c211ac6568adb19090a06037806d08c22bdc2348af515b62bb20c7c55f00de018c0c780a308c20fbc23591d905010fbe036806300de063c5758aec87db1c5c143c7af09610a065758c8284fb010c563406387de157c03141d98e0a1b12031c0a303b2063c1f782810b7e0a1c031806d15d62caa031c17b0abe018c03684c908862b32031c10f00e201b4021806307da2c02031c46101be0334036806304fa145c584427d8086022c08781e901da09f442d44418b82423a13ec71b0e323cfc2228147018e110413e45c78afa06922e1c4ab0a2d16fe1f78c2f0b7d111639b84450e4516fe051828100da16fc46a4445888a051a2dfc28107de063c0bd80a303b211840368443158a219c0f486d315ce479c44682c507ae0b8c4738043036a03b482445019d921142221c0dd068f464483f4281850230bc1f74281814611ac0ec83ef031e05ec2af85010502171c078846708d60d1c2e185bf0885170e7d785c28b7f11ac01e810f0e16098441a8441098e2bac6eb8d350122457a1a3c46b0b7e376c17183468b7f119c23591db08872bac6e3428188ce11ac221828117a2476c5f1428188d6119c03882811b22) (q (ReplayFast.packedGroup 6 0x4c6e1bb822b07ed4c662c588068f33017c96945778f3215da98bc57319753d0e0fd8095020e3d0a00bc4010096005a795c1ff1e554c56783829aa5e700f408881af01e20644979807a95d72bac22f9257006a0d7414d531383ee14fc96852ad89ca474a8c9c4d90a82474a857c4df0806112280cc47f20753f0e08881e70321094616182510cb13aae0908bfe9b1300f47e14cfd83ee4062477c3ff08ca107a470c85b215e210a463c5e70cb5226e131920286470c8c42fc0630ac6231a2a3c5ed21950c8e2a3806f00da0604108885f1206226c191485f91ae23bc2a6885e91373bdc956485f960620e44028ef7255a43c44704547a612226c2a388d71d5604b4477807100de04e442f8cfd12061aac8c98b03064a0c9c41d88ab0f5a0ddc1ba8d89117133f64778bfd06f622e4455821519f93aae477807300de1534481832302da14fc29e85b118d1151e46b930911de01bc03685470a9a240c5fe81391d56061a2a3c8d701be036c2d3854700e601bc64b8e0f0a8237fa2a3c07300de37f42a18c948a3f043c28f8546a623139c11c80a2917b018c45e530f86520e1a984c0632612231a986c60d18dd4c2e2338e3ea6131a5c77d5139a2721b021b8c07100de1a7434a8370869b0cb41d9834ca60f01cc038806f0d724bbc34e8374a18f0e94863434b86961822982d0cb0576455a981c631255d487605a84d0915b083445645d1874a174260cc0ed18313bfe3538efe9ceb1adc73a4f4985fe3d2237fc0670dfd0fd607e83f49e9b019c90e40a38c223d3405150a783d24b42625c471008201ea41acc4b08d63b1c41a80130006429a730c08d1cc133a66748790a6031b84164c2c911e9430e35290c2a5ff0c5c18a80e6846308c436052fd860e453281ac55f20694bee049809909a14be604a80990b0d41762028b6a82571a5c34c812a80470e9c04a809701aa035c82e8022a5ef17a42168604a5eb1a7434a836ea5e71d0c38652f1841a0f42977c6b90c714b1691092c4a5db14842928f0ca58b39ac9628036a5d717ac1368606a5d307ec78652c986663c3253dd2c914f54b9e01b8199244947ce8f98704a5cb04e4116855f0bb2076c2bd8534a5c710dc26952118b124842970c6df14014b7e36e86df14b54b7604a8097073d366637481e297772eec6cc52d381324b4a96dc20d073536766ce8bc1058e34da96cc3b313f54a660cd9298a5af0c04183865aa5ab017c3024f2781c23c9a60fc045183d42fe01890bea5a7102c01b52d1821e051a967c55f0a751e263c4833ca59b0c3c14c41c9839207340c452cb8a863982964ca650766293a963cb2b1b8e119c6e652c5a55604d41d392c3833204ac0b181dca5831ae495886a0a57f00f403d52bd931226541d9899aa577096c15152b986e2049435052b786da4ac619892b0a53701c406e929aa56b082c0c352b393da279c2c889e2a5630ccc01b52af86220a62956c8ef11c2164446b52ab9cd600dc09a8534a553078c0f0821f1e194a9e05a84cea54b1a7c1b651e39abe478c59052a38672103a390c06b0e414a8608e811f0d41372e1148dcaa53f07fc1e8529d86f60db2516c329064e28b294dc06f01b60f441b552998a52160a8aed15d0d8122fe1d988bea52f04d40ee49f7850a27da1f4c3e90bce0aec32f80990cb60eb405a843b235212ec177830704da0c840668105006e06640ef52958de643321f4cecf0576179c32f865b09ee4a541f4869901320eb405a843b235212ec17792211d2a477c32086030a2e134a1e0c3bf07810fa61d68399238a0fa48d45295875a02a418b82ec983b307419e5293833a161a948c523251f10a42994eef874e3bba946c0d1019e0f4a945c30507a54a263558704a50f13fc34045678d6a159a942c269141d159e37685671e05440e376856722053fbe2878fee8a17144c28580e68953106c2544c5d8d463172888d11107b14a0e2a490cea33b1a948ce5281885246628e1d1c30bf549fe34d852323e9219e2f78866a4fb10a429c527b8b6a0f7a93cc41b0a7549de2578574a4eb1df43d24f899f12141a939c7af0e2d49c605881e2a4df202c89e509b84d2426a92cc26924b149b65fe869724c9426e84d89cea4d7201c47a52698ada2a0a933c69f24cb04e4931c5650a69498612d89b09fc73f8c340525fa3421a0292ec2850c29496e21792089ca71424729519d84d24672844c19d211149661939202a4af105422f52558622471a929c505159d494638387a8a49f3c7c3de524d80b20782925c25b135149261bd86d8a48f0d541cc524582da1b5a921c2410c71490641b88110c2948fe27f858f0b7148f61888296a4770c9c75d52398d160cf291bc3270d5a0d328bbc0930132032c06c9176804702540119224a46b48841cc52339d9618da918c6f323893ba62c48ee8a45f15345044ee99f321644774522d89ea169a914ca1b0b222852913c1ff03b931963518c64a44b0e6c1ce80972441488e04a80970739341e9118e290b6e341a911c5b10b5e340a682cd051c4e16cc7155221866a0cdc01b521f85f630fa75dc6a71d75486e2828e68a4331344909c0fd0a2d28ee35586ad147548462c88ee91cc93d2e0338f4aa41f18fc36c52098272158c29d50b7827242da903c5490a7539f628c86911cf9480634b852b0da92c1e1de8b06a3f3096c19e51f58c72) (ReplayFast.packedGroup 6 0x1244314911908b150ee00d809901962e0c5c58087093e2e142488367170150e63068674a86f01b408080e6a86b2dc4041834500ca01d4074818906b60ddc1ab8b7516fa0bec0f587cd187e023c5b9943396ee50c616a831aa85b023c17b8f568107020c95b942d285f05845bd542789b2135c26e8b8117062e349fb9326a56f05a45bd408382ce020a7edc2f516f23f6c5bb408382be020ca138b84810b1054744408382ca01bc26c84d709ba2e045c18b8d013210449938eb7010a1ae43188083256d50b626a818906be0d4ca138b851716136426e8b81171a188492b5427a84e50ae0848b78a84f054403793e903120d7c1a9942717021054819942989122e2aa13c4d509be139c5c18b8d0132039ca12c30716f1508e2088e88810b135404c84d909b613745c08b89171a1044765808520b1506e1508b7b06b62dd2890c40f22410d9ea0e8b7901ea100c26b806d0202506c5c4942303d607a40f38b7d16da2dbc0b38095170e41648298b8d0fb23d4c2258611222e0d9c5ba542382024fec07a806b09ae02442db90530faa1f6c3e6875b05e63c96792821ca83703d426b85b30a0e1f647a9941aa84319d45c6541f81a2034c33a541d88d24feaa0dd0af0a8614f45b68167170d50661f28b7aa82f05545b6541589ba2e32a09d413003e5054043541381a6504ca0ac4911715504e01a8ecaa823474c7478b7ea81f3e2ca06c3f116f5502e079807ca81305dc5bd540786b62dea83ad075010d50161aa8b7aa8073ccc5b75401890a4f122dec08f0b794ffe1a293fd96ee44545b753fb970e4fe60be8b7a97a311ac5e853f78c422e2a9faceb717053f2e7e58b6ca7e70e9c0f153f1a7d62dea9f7d16716ed4fb60b28169159611b45c353eb82c22dc40f3911716dd4fa60b28b7aa7cf18441ff84e708a1186630f861899cb120c4294bf5875a02a40f14b5397ea2d4c2358e3a97eb118c2338b62974316dc2d78ce494f3337c2db8d3494c72e845fa4a4d94f2298c1d98a4ca7cb292c53b83b314c14f8e4ed89d30766275a9e9c3a527a54c0e27d93030c6200d422f53e183d215040a553df821e1bfa8b9c0eb22e54f7627d845ea7b7459c8b182ee87c316341f053d98f7e3d349ebc01308914f566a38d7b05422d029e9ced5040a0e629e8c2270bad4f3e11385d8a2f716948bd80e6a79b049c0d1499794ae29041d98a6c92eb25d44b48996a7971b7c52a53c988d6118c5aa53c782024f160298086a787195426753c1812602549a153bf87464b729dec02f08bd4eee34c869d0c654ee619792dc963b025c04a832f1da92b3658e8acd058e2c2a9dbc1b104354ed67a9844aa767025c04a8fde8ef3025c04a87789fbf0e8c1ce484b90963f7c61753b186420baa9d7c56122014eb601a803306710d2e21b834aa75700cc29393a98b0e4cc42c053a7874a0b64182839f040a039a52cc6e526dd24e649c8a590b1a24da49cc58b0b1224e29d2c9550b1a2a8a9d1c22b027244329d0c3a527420adc91a53a1806e0684912539f896a166c2c0539d812e0264820539b8bd609b47bc5399a2ce16fc32d53978b1a201a9cac6630cf54e4e16c8700a7230c4c32d4f9d89ee4052411cf9d104528262828a08a71f058c1b7519b901223ae475868f0bf93d7e2be8eae943b043c0a4423f847208fc19e428f84720a8414749e992c2098c48849c78d5a3d7a4bec97d143a097c4e349aba33626ac4f44e798cc639e239dc73b133d4e36347833ca7171eec3f153898cc6470a7f2cfe5215d4dde3339376a70f0aec88753858f761ec29c1c1f525a14e060798c4aa6ff1ab411848ef809223ba9bec6b906e94dee2f6865aa4bb1ac492e52bb9eee4aea950d2a1006d4de62c388a30b014dde13491c2a6e31a8431e8f0726e14dd615b8ed48cfb19a433e53738cd219e29b8c30f06c20a5a9b7c26323854db62f2936b886e18129b4c6dd10514d9e21b8532a5fb13f497e525fa4be17fa96dc20725b5449e9589126a6cb2cc46b482a11a754d8e01a802d004e007c1d392349db71aac2c88eda904f043c0f48826a39b100425891cd08414d8602e853299670aec1ce83990d3a049c5ff865e97434d846598ba0a6c306d45d04b93836a06bc5c952a58d2e4a92896c24106ce44b25e8c4e717a14d7e1f88738a6bb07ac07a872aa6b71ac4142834ca6b313b422e53578baa041c2ec503fa07e19d29aad0330042021a5d0cba1035e2e5a659c1b319654d4e4d9898104d225c29a8c25b04be289289cd1390d014d3e01f807aa69b0a7414c835d1e0d4d2e3788e80a693045c0a350bb9d7242ea9a3c673057a196a9a2cff501cd4d0e1d581dea683093c161533f840a0e54849533d8ade069299dc34902954ce62a0855288ff11fc22b53378806137c2255335807601ea999c6f10abe06242ec81810a6a0ddc1c3c20b23710cb61968386a663081c0d1532f811e02345ca52a3806a00cc9514f8f83d23e3c0a247b99ae20d246f3471f8f721c7a996c0510c0a09da995c3ad1c6d40b637685dc9a0f03d48164d059a0e34127b9c5e51ee50c261248309052d4ca60808f86a64f13cc208845ea64b122c043505388d2414a991c4e90cdd4c862af8aaea39f0c4414e51c3a39e1a148e151cfa39e1b02878c59121e145ae33186a522d61a143418ebca63f164c0c887430fed4c7611283c507ed))))) (q (q (q (ReplayFast.packedGroup 6 0x2024c5d0bd16fd1eae32a8b768ee7054c5ba806903ca3ce40468b6f040608147e58b7c855b0d245be424d8caa2e0a112cb7128122b2a0ebc1e5041208141068b6d2256075c5c441c584120814a018b6c82a707140a98acb280e464a0a9c153038a07f45b880f104062dbc1048b7d049a033c07080790e161dcc15694070389054e0e280e101b6035401f804116e62dfc1208299052e1ae41b28153224107161268b6d044a2e343d5898b15d607124c6c6290531262e5b6824d03ca038456581c501e23ff45c3899f02963b1c388808100f211b401f8b8b170247245b94225844a1eae9fc898c844b08945b682111ffa0602112c0cf16e22dec9af8b78838b2dc40ff8b7d03f62dbc07081c5052e51c41a28b8d1e661cf43b28f48838b2dc40ff8b7d03f62dbc12680e301c2036c06a824b04922ddc1d08383044e372c112898f1212262c2c681c50ea31d443d583de9ffb3ff45c694710482518a7fecacb28d63ff401f945b16e53ff61268aeb01e207947fe8079001645927fec065049a07940788aeb1ea23ce45b782ff040a2df24cfcacb049a03845c3853f0a822e245c0820704024c0c5b78b7117162e3407891c915d63d4401f8b72931b464ca04818306a20d744c6841528792636a048183170e2db48c9834516e209345c0854127c21cfc3e2898d171213942d8941127a2267a4c6cb8123260d741a88355049a2634124916728e218342f68b8d1ffa18ca4c6c20716de2df44c68b76a327093407082970612092ca098b771702464c5b68b7b02fa2e1c2a0941b041a081c5be8b6f131b0e841c1898ca837093418480e1052e092c067801f28262e048c98b6d010e2dec0be8b870a8250245b88b890b62267ca3285d6a3272ddc10482030416059c5be8b6f07422e245c383830a7a2632126d19316da4fa41265193a836464c126543f8e7e1f14227541b81c20a5c01a824d283650f6a1e8b8aa837038414e93e71702038414b801f019e0934043830916ee023c0f28b8d09ce0be45c5846128122dc4250849f170e2e142a080f527b1464e8c9860d1716188c3148b8d17023ff60678e9b16fe0d14a048b7101c2506c5c28b7b1ffa2de2a0dc4e707fe03d4231945d08962df43e08205041a3b1c8958cfd1711464e06780e105320a7400f8035068a021c5c5940916e2128474d943d093e2e1c5bf8b81170a4f847649192849b07940708acb28ee45848b3829d16e6518c5bb834528362e3404782f916f22db45bd947506aa41fc1268b8516e250fc07981fb22561bfaa3bcb8b159601940f280cf01c2183431186290c4e2e345c084e728ee2db4104820303fa2df45b78b7105fe02340788c6f0e462dfc7ad9479055b0a5c184823716ee0ab4162831d16f151e606d80d5052a506c1b2815322422dcaa3bc0cf01c22de4190947596f62de41f883e5049a2dc2a39cec9029551c607093e70531518e5c5946316f1165e29e92ad0b2e51be3fc87c0a8db104c29c546b89ce13742718b81170a2e0ca34c4871d6d3d267a48b78a8cf150c2274aeb868a0c245bb82f9011e038414b824116e6007c14e81e5019e2dec5758087282605f42308b81170e139c2a093d901ea2e14a32c49f17152bae5658f3b1716139c3148b80849b2e2c56580f116fa0794070806515d60d14586829706120a745b9824d04962ddc30686290c4e188c3508b81171a139ca168c6f0e1e2dfc9a7846d0a562e1a575cb8b159603c45be80e328b62de45bd9463171a51745c0862915d5518e06780e10c46419c190916728c30ea4177545d83ca0bfc273945d0a862e241038b6f2256517e04686fea8bb3d34661808f001e2ddc228860d22cd516e5c58acb01e2038412091c922c22e043068623171a139c637912516fd516616a831ca7bb0d1414b48558c522e2a0a0c24916ee023c1208b7316da4f7418785431712083411b860d28b221545c18141285750ac5c24855852a0924125830f041a3fd42be8854a8b32dcc5b68541170e150c5c48237005a009c07384ef09ea2e145c181410df34fe45654141880601ac01f8fc10dee1ef40a086f8a7bb09245bb824116e600d4016802705f22e348fd90591712150c5c0863127b947ee17c8b8d16f24f9c8fd545784120552a2acffb0611514e17f8b79171a04242788fd4a8a30c245bb544f8a8205145c381e902f62dc27fdc10106063fec5bd544d8482448aa25c30322c60a74a0d8b72a8930d94a23ce6b0d41511626b840109611406280814aa04f07d40338349001a3d5c7b18f6700220a42006c00b001a409aa20c2f306060c145ba8b7d047a0d248e0c2910ece4702146c23b05ea0a841464f219e4201f28fdc109170a50fc0748101159604245c2810516e247ec5ba80d1288a2e04a208298a88b04145b88101159607a4047806502122e14074846b106a150c9a78b890e161c3c3e6942d05f22df4a21d0471719510601a80d308bd50fe26b84d927eb2e0c9938b80a3f7023c0f482f5054230fc79d91fb068a136c26e8b7b16fa2e245c68bef87ca2fba9f3c6231715408e106865520454cee7478b7f0206021c9fa8b8127ce2dec5bc87c1210e3b1c99d8b7ca7eb2de45bd810102ee2dc45c5802127ea3a245c253f5a7ea135c04880f509223a6c0438b7f0042214c5c6943d16ea01a417e8b7b02fa05945c38b6d0b6e11bc0f48e96a87b) (ReplayFast.packedGroup 6 0x165e2d981ed170213645c584a10b2e2e1a253cb7f17020ffc26c806b0132118411280bf09ea3d345c68f6d16e2129c0368101286e3f547eb830516ea2ddc5be861103d64ed4a1644a781323d345c68b8116fe13fc56584a71f361834308939916e93e6e26c822518dd3db65c084d916fe089405f9409020a2b2c7ea8b750c2231ba7a6cb8116fe0c1c7a6940f16e13d3605f84f5060e50dc56584d9044a4c3426c806b044a19548238b7716fa023c0f582f710a53d2627d80bf060e50dc00d883f17151dcea048b71093e042405f806d28763c8c5c6808700423d245ba877320662e023b9d40916e21dcc5c481ed27d22db42a1933a9e93042424f932920ea0ddc5bd4f23860e3db274cc0f100f530a63348b7b1d320c049bd4bf397e607e40f68b7d16e250648324bf388d60894273806b05f2023c06487cd0e563b1c38587c518522fcc3088b7522c62bcc5b98345007e01f4a258b6d0a864f5c67e4bf3811e0be4273806b044a1cac3e287cd0e1611ac5f94c2980d6089439587c50f9a1c2c235860d17e73ef44164ac58af64dc24c7c2f9055d262e306898b16ea0c0c190831d07530ea49ed498b8c1a18445c684fd1d291dce9fd810309de075c5c0940916e201b405f8b792876039c7ea8fe9060e2dd45be8b8d03d64fa45b6854126750ab67a6844883af40e40108b8b1d52104420484cc838b02fc179943716f1054e78e88e6817f054c56580bf08c20ab45c280cf16f605f45c393c508de2dfa0a9c0bf055a2e140eb8b8101c611d4238898b170d02fe1568b85044a075c5c0815316ea02fc26e84db09ae2e345c48b8304160834103841116da2df45b78349038a2b2c7998ec717161c4467286f998962dfa0e2c2ad170a02fc26b8b8303ae2e040e28b8704cb123c75b41c582a62dd41568b85017e136c5c4820d16fa082c5b6834904022dc4103912b044a16dc5628f8e817f0ab45c281e504ca2dc405f8b7d041208141068b6d22562e242d981c5170e14fc1dc8146838b1dcc37c40bf855a2e1411281c50ee62b2c05f826516e2054c5ba806903ca0bec064875b131e2db41058b890b660874562c0cf01c20f5c1908b78931f054c5ba8069055a2e1411280bf03ca0bec7ab8f6706920a4400886fe817f0ab45c2822503ae2e040a98b7501c6024404680bf17062dbc2088203040a081c5b68b7d1712409c29f8ecb091e2e1a3b9c2ad170a08940a98b750ee60234000800b16de080c1028b6d16fa2b1484b4773971609945b882ad170a08940eb8b8102a62dd40718773171a188483d8b7f131e0bec5be820d1712312c2d9903c931f038c0eb8b810ee62e34310907b16fe0ab45c2822502a62dd403481e510a73d5c427c70f18951dce1568b85044a075c5c0815316ea01a40f280e305fa3d5c3878c4b16fe1d96204902a84cb0ab45c2822502a62dd40f281fd03f607fc4278b6c844b03cc07a8224838b18340eb8b81055a2e140e28acb28122dc41328485091e2dfc5c385b703ae2e0499382ad170a2e0c200850705131f243eb426583ae2e04071845c838b09940a98b7505f60a241418b7d131e0712132c60d03ae2e04071826516fe41ec5c54265855a2e140a98b7500d207940208c4b0ee61c2c14282610f9a02340058b6f028a080c5b641d7855a2e140a98b7500d2079407180e109b2075c5b682090406082c0fe8b7d16de2e245b882fb011a03d47ab8f530eca2b2c235885304ca14f45c38bf3171a50e422583ff1716125c5bf4bf3855a2e143b28acb08d6054c5ba806903ae2db40fe8b7101ea13641018b6f011a07941048b7d05f63d5c3878f530c222ba603d8007089509960a98b7503ae2db41048b7d05f607941018b6f011a0ab45c281fd16e203d40348765159611ac26c8f571ea62ba4132861117e62e32132c26508960a841ff8b7316f62e2c8128b7e97e7038c070943890a7054c5ba81d716da08245be82fb03ca080c5b7808d055a2e140fe8b7101ea01a43b28acb08d613647ab8f5301c60384429476583ae2db43b2816715d12bae231905095d30ab45c281d716da07f45b8820b171216cc5c385d708d214f453e4765855a2e1426c81d716da080c5b7808d03ca054c5ba806903fa2dc407a820916fa0bec7ab8f5304162e2407180e108c21d945c3853d10a7113c61485c38c1a50820ebc2ad170a13640a98b7503ca170c5b880f503ae150c5c4820d040e213e5be8b6f22560bec1a4945e8ecb12845c541d7855a2e142e18b7109b203d441a8acb03ae4fea2e1c2ad170a13640a98b75281207ec10081ff15962dbc5c48b7d01e6150c42741d7855a2e1426c815316ea15040eb8b71281207ec0ff8acb16de2df4079884e83af15041568b8508d216dc0eb83b98e7e1fac2a942ad87722e2a0ebc15316ea4f840eb82ac87730ee45658b79093e038c06780e115d10ee61dc8b7d16f6421c5bc43b99716054c5ba81e501c6033c07082fb07722db4101820b03fa2dbc5c48b71011a03c45bc876510a61d542e1485382a62dd403481e522aa1f345c184e909ca2e345c084890822214a3b2c3d720fd170e10e85ab0b62145c24d8b868773054c5ba834903ca038c06780e107723e6c0a58b6f040e2e245bc853f0a862dec5f98b871702121c2e143b982a62dd41a482fb03ca038439e876516f241fc1eb83b8933f0b54848498f9e46)) (q (ReplayFast.packedGroup 6 0x13c43958b8317122e143e284030a861d24224419396f2111407280c5170204ac5ba861100d22db40f7810d017e0c041828b7716fa08f4a208383069241d42a0884d102e2e245c38763044a1d0c5c28441032511160628b8102562dd4308806916da0434012802b017e111437c80e9044a0c3c0738b8516f20d2427784eb16fa2dec5c48b8307ca400c42546f996f201a45b6812b16ea205c5bd834916fa111405f8594888b03145c084e702562dd4308806916da07bc0468317021a0d1437f830f818a2e040348b6d021a009401580bf01d208940738b8509de13ac5c48b05170504ae018812b088a2de2095c03102560c3c1b7d405052d04ae034818b025600c45c586f9044a2e145bc8f7f06061dcc83f833306de2b2c1f880f116e11be65c58623171a187437c8817818a2e04273806916da02340f78767821a0c5c37f46f9868a0c2432d412589da2e12062c06916da03140928b7516f60d245be8345017e0ac45bc859587ca0f4a158c30516f1049642a8124825301a45b68025005602fc09441258066049422f41299fd204245be8fd506922dd2092c06916da0c5c08684d509f213cc2768b8917062e140fb8091044a1efc2768b85044a01a45b6806709aa13e45c481f7062e13cc5c180910f9a1c2c019853f08b62e1c240848f16fe312c56540c5818a13e45c4806916da13540fb84ed170a0894086831709e62e0c04886fe818b00cc0628eca800b01ec0028290818b0ac456580c51d8e1c440948b79017a0492158c48b170a2de40928f49282904a65c5848909061be45c240c5825203140928b78825301a45b6810d028904960348b6d00ce0c5c019812906060c141808b7516fa2ddc0fa808f024a3d5c1128b8528523b2a109c76711cd04a60348b6d062e04340198025005602fc073943701d204145658b7103d2051437f8ec7011a00043888b6f00f6049c09484611d8a2e2a0f8c30300624f72092cf671fda239a034c21300d250945c6406983e2084c0908b6f011a0494091831716f20c0c158859527d22b2c5c580691d862e02034cb7500d2139c39180f118522dc22cac2b104262de41818b7500d204845b781f1011a0c5c772872327d22dec56580f11e990ac60908b6f04262de41828b7d06022ddc1c1830316ea08f418b82b083e3084c072812116de009401581e703e22dc45be8c1b16f1084e0158025017e1654073821316fa2de45bd835707ca4a323fcc35716f516668438b7a8b2b034c1098b7d16f250641904213985e2dd4034812116de023418b81f1042614342ca84d509f613f427b872b17022e245c187d30ae63a8a2cac213024a048c2ca861917150ac67ad82b08b2b19d4109450d804a00ac05f80e9044a039c2788b84842704845b781f1185e2dd418b810d004a00ac05f8b8d0a1a03a411280e7170a13b427784eb17022e245c186110ae6166429e8b870426205c9914213844a2e142778b8909d62e0c2b980bd1e6a1fe40c885950426058c5b84599a2b651bc2cc450d971a14340908b6f011a0c5c0f88c2f16ea01a4772872b0fa61ca43fd80331e562e247c7861117022e2c993845b22ca2e0c2418b850ae6215c5bf4f8f862e4c8a795cee5006641145c08b7b185e2dd4308806902422dbc046831703e23d5c3878f5302ca4fb45748aca9dcb139c27193f48a1b2e346178b7500d204840198025005602fc77284d509d213742738b89170a2e042d3850d20653b963068b8d16de07c404683170cdf1ca43fd866e985f501c61743179dca2e3418b93e7062e0bcc01882989dcb0c5c1798031052e0bfc5be9405062d30be01882968e9311aca0e8aca862f2dd417a8b7705f62df418b83951e560bf45c680bf0e922e2481185290b511d265ba82f516ee0bf45c6865517060bec5be8317072a2dbc1c08b79017e00ac1798f2b286e2b2c0128c1b16e2031c08680330ae630bc3a287490e1e1f4c259800708062e048f884611d310c5e5ba8b79017e00ac1798f2b05f62df401280e705ea2ddc0188ee5062e437a795c02516ea3f6c5c282f516ee2de417d8b7d05fa2e3405d82f3021a02fc27e8b8923920f5479583d1068a0ccc5b883d707ca194c2d992b906d23e3c5b651c985fa2e3427b8b8309f62e0420184fd17120bd45bb82fb16fa031c0868381072a2dbc2b98c2f0e921f4c2594fdb85fa2e3405f84f11fb547060fc93eb06ae2df28c9c1f703da2db4a178b7090a7019426d822510a50a2601a845f264e116c5c184f9171213545c5848d0922120c5c38acb16fe16bc20082891d9944ae3348237006a007c30685f122560d1435c82950c6a2dd441f82fd05222b2c797870b22ca2e141128c4b16fe120c75b84cea2cb1224819512b806202fc0aa50978c922e2a50bc331142e456283ac2fd0a8618448e0506589ba139c2718b8517022e0c04c883ca05707d43878067044a50b45bb870b0f76002c00987cd05f62dd45bc94551596459c3068631105a2e02812c1f500ce08947e58ffd0e161c3c3dd8261028a002c0098fbd171a4c0c5c084d9105a50b430693ee9ffb08946258b7f081e01ec230846b17022e2c314845a9f9707d403382250002001c001803f028a2dcc39f8f3f22c61f14306882d170218c45c68fbd89ba0bfc7ab4f9b80d22ddc047870b0f9a2dec7b6cb7d03ea2db40f58f4d82c22dc24cfc301133d) (ReplayFast.packedGroup 6 0x2e3407282f3060a0c043088b8120f62dfc020812b0c9643e4820412b97160714565846109122e1411284dd1f363a64095407d824a2dd43068b8b017e0c542868b85075201f45c0807303e22ddc04782f504d62e2427c93bd01cd09ae2418b7f038a2b2c8c9885283e32e2c2418073038a000405f82d51fae018422982891d8101f61d48461024a2dd418a850d170a0894162860d038a2b2c30884d913162e345c481f1212e09ac5bb865505aa2e0c5b982a1007e01f438587bb215e14f42b68b8684d72e2411281c51596019404782f5047a50645be81f90ee907c65c284d9087e118411282c51716071456585f704d62dcc30182d516fe12945bb83ff011e50645be8c431ea62dec0f88448875304945ba83150a1a2e14162860d17160714565864b0bee0ea45c0861108d62e341358b7305aa3a5427b904084d70a8411c803f281609ac3af871287532e2c306864b017e43e41d4859709f62e322cbc66921d10ea603983a901cd14363068b8b017e05345c68611170213b441e8489075300bc22c41258c1a0c0c8b19167024a2e1483f946106390496306916716ee02fc1d48b8d060646c40928b81038a2b2c5f9898b17110ea6181906707520c82092c303068e0492253c28f007e3c821f3c3e716e107160e28b8a888b2de45b98441860251621b7c31d058a263a1b3c4d903d211a42a08367001e4f620e2c1c516f10d9e234836e83af1244314911908b90716a048b712876075c5c681c516f5075e2228b8528122dc405f8f4908822e041b38b82838b50245b8943b038a42645bf8445170a50245b884911702165c1b38b89094e2e0a0e2d09916fe4fa45b6817d170e07142a0853f1702075c5c441c5888a2e145c3846f28122dc42db84dd044a4fa45b681e914fa175c0eb8b8106ce0ffc1568b8309ea0712222c77316f1110627b8307286d0dbe0f4854105590d7626c84631fb90d1e5c5828913190c5e5798109170a0ac65bd834506b60d541ae835116da40945be427f8bce1822109cb7703d650b20a6c14d16f107c62a1816916d9064e18886232361054e2048ce4829b0c1c1a38b7a825750345b8412986060dba062c1ed22a901a60068b8909ca2e042708b8308221354841813f030100960848f22801b135405f85a7027e2b4a000c0bf005600940628b8102562dbc00084e709ca137c26c8b8d17122e0c5c28777284a142a000c00100d22dc2000c02b004a00045c6800d17124bf45bc4069825200045c68193001a2e240f8821300d22db418b810d03d21efa000c00d171204a40f8821302562dbc0628b8100d22db418b810d004a00ac05f8b791ff22e140008b7103d220d4565943709ea2e0c04887be800304a40068b8916f2084c0348b6d00022dd40f88317018a2e0430884408253084c0008b75018a2e040348b6d062e04a413f8b8d0c22409c1588b7c82530394109800116ea00345c480c5170201a45b6810d017208945c28b7902520c1c180814d171a2ddc39e861102a509fe109800116ea01a45b68317021a0c4c1868b7d16ee07d41a48fe6842700045ba800d171203145c0806916da02fc2a08b8704fe08940f88b8516f203942e08129060e0c042d08b8d16ee1844473922b042509fe0628b8100d22db42a08b8700022dd40068b8902562dbc0868025005609fc0f4814316e250242e2844515960c3c5c68b830c22100c2868fb9170a20b43e08ec7289e2dea286c0e50f3509fe3908b7d05621be40348b6d00022dd42868b7b068a1c845be80c5170200345c4812b16de019c18b80bf0e463d6c39285bd04fe2de41f2911507962ddc1c08f93058a0c6a2dec00116ea04ac5b783170b7a09e45bb8239072a2dcc8a28b788e4b183430894428e4301a45b6800116ea0d24286c50d00d22db418b810d0dfe1be60068b8902562dbc012802b017e02445c184f50afa4d12286c00d171204ac5b780bf01ca14340488b830b2b15f42d4450d80d21d9c5b6400180020c0c5bc421382562dbc0628b810ade15f46058b82800300045658031052e3fec5bc400180d22db4109800d171207c418b810d0062000439281f516fa00c41b7444589fa1e6a187c4f51ebd00060628b8108d600345c4812b16de02fc0488001170601ec27a857d0e2a16843ee824d8b56141a109c00d171207c40958b6f018a2e040348b6d062e0434012802b006202fc5c28fb909de2dc407381e902062b2c1098541170e17042d0857d170602443924213818a2e040348b6d062e04343df87210122119c5c184c316fd07c6012802b017e03a411280e709de2e12006c00d16ea00c40f8821316f20c0c187860d0531084e0628b81021a01a45b681f103ee150c18b88d91ec507c60068b7503e22de2006c06916da00341a4844516f900365bc80c5170209345c68611042601a45b681f70a860c5c086830f001a3d8a222cb79018a2e041268b8d0c22084c05f83450b2a2dea109c0c5170201a45b6810d06020c145bb8b7d0692084c67e4441a04e2df45bd83e51f1509365bc806916da07dc0628b810a860c5c08683070a1a1efc0c9c08f012209345bb412b96f2064c5c6812b16ea01a45b681ef011a03145c08317021a009401580bf060e143422080e702122e1426c8b7b25961bfc5c4834506922fbc5be444183262e340348b6d03de02340628b8100ce0c5c26a84f709fa))) (q (q (ReplayFast.packedGroup 6 0x514c5bc8b850562092a008c003018e0202006c07d020a2de2001c07d00060034a139136801b000c0e2800d00fa042c041806916d90036001800d170201f406980d1017e04248328b8509ae2e345c1841120522e2a006c08316da01f40e284d909ca2e1489b800d1711000e008800316ea0206a02808316da01f407480d1038a2b2c14b829d16f22e2c08481050c522e145b88b81028220d2001cb79000600440418b6d00fa03a40e28acb020a2dc40f4876916f60d141f28081011e02349fe408181062db403e810516e207a40848b8501d2034c0e28acb00ca1f3479c870b0082020480e821316fd000e008808316da01f407480d3038a2b2c03282a116f22e2c5b98b7b021204141f28b8516e207a40f887cd1eae1c2c7a98c4b04f22dfc00380030dfe0a144168765170107c60418b6d00fa04145b881e9011e02349ff81f084f301f407480d3038a2b2c625807b16fe11d4109c46b170e42f45c0401181062db403e80e901a60714565806516fa07d45bc8109170a084c5ba8349187e2e2c0088b7284272de41098b7d049707145658f1716e600fc03e831701062db40848b8503ea03a40328f7f06122e2c1258b770c4e50b43878ffc844b034414b4213842608945ba42758b8a0c3a112c225285601f2112c22516f109ae1209120844b07141588aca84270d140418b6d16fa07d403e80e901a607145658065187e2dcc5c58b7902122e14008c1f10f9a3d5c37f870b1ece000c0088c4b00f60a445bf846b0c1a41ec5c041f180fa04245c2808316da03a40e28acb011e002c5bb814504ea3b1c5bf87111895020e5bc8001017e055404187f916f9020e03e81f11702000405f815501060d1406980d104262dd411286110b85089603e80e9038a2b2c17d8c3f16e604145b881eb00ca31bc5bf8b8b04ea0c545bb4213800202fca03815483e34adc03e942b000202fc0aa807d01a607140f88b8d16f204140c4835f06a64fdc92b41f196f207145658b8708ea000405f815500fa03a406980cd019604140c4835f06a650d492b84150e1644ac01b803900f5064e2308eb6829b170475241258b920c3a051c241224901f65bc8b8b014604945c2807d16ea0c0c314834680fb04945c28b79014601cc05f819300fa137426b8b8d17060c1c04c80e680fb064c5bc80a300e602fc03e8b8d060e45fc073407d96f201f40a68b7705ea04945c28225038a2b2c03281f1011e19ba0f8cb7b16f2416c7b64193829a2ddc11e82f5038a2b2c5bd8125170a08945bc80a300ca039426a84f909f62e245c68193238207dc5b64193811e1ca43bd836e829b0714565814d054211120a6c125170a08945bc80a300e601f405f8b7b03263f5c0a684d509f213cc27d8b7317122e0c5c682390122474417e8f1d042609e20c9cb7b024a2e141128b79014601cc03e8b8b038a2b2c03280bf16ee023c17a8c131ece3c740f8819301ce135427c87291712084e8e091bf16d9064e04c819310dd07c65bb808f044a07145658065060e0c145c68b7d1eda3ef20c9c61b0c4219820a6c44116f104965bc80bf1716028c276812516ea07c40398fd716ee08f42448517029a2e3403e831b058a064c3b18f5b131d064e18d81c515960a344738b73068a0b845bd8e3706fd049618186292361028e0f88453024a2e040e28acb03262e0c2618b7f08ce2e0409281931706130c5bf83ff029a2e34273807d038a2b2c032844b01463d4c2cc826b06422df45b8830101e2084a135cb81024a05345c684e7171609ac03e81c515960a842cc831b16e62dec5be82e10ba6145c24d849302c22e1c5bf8b6d0a820ffc1a481f50a01064e5c08125029a2e34273826b00fa07145658403032603c45b8828708961ef47ad832106360c041628b77047a263a051c4e701464c4411e8b73133e2dda143c1c51596118423685170b9e2e1a0c9c091024a05345c682fd1702139c0e28acb00ca1664190831b16f60c041628f6d16ee1ca411e8fb2824b09ac5c0807d017e2e141438b8303262ddc04b8fd71faa2dd41f3806f16da071456581250dee0bec144412583d207d40924193970201f40e28acb170a0a1c5c18fc10f863c741f8819316ea0bd447383a90dee0d149f88b6c83270aac143826b171602fc2df81930cc10fc61438b8317022e141f884539f0e2dd21f8c07d038a2b2c7e087bd1eb608f417a86f70e722dec5c68f6d131e0c147d6428797022e1426c81c5159608941358065000202fc04c8fd516ea0a1c1f38b7706421ce45bd8305171a2df47b6942d1ece21341a28349282d0f9e05f91e71fad0a1e13580bf01323f545ba8b8100fa0a1c5c6830701ce01bc5b687ab075313640e28acb044a01945bd83e516fa3db41a48315a85a3d9c473428789b20714565846b044a01f403282fd050e0a845b98b7b07e20f945b88b7d03d611045bb8f9b285a3d4c5744289a8322df2143c1c5159608945e8426b81ca0c840f8d19116f504ae143870a824b0f9c5be407d824a2dd4306807d0e722e343088b81025643e40f88b850b4613420f8cb8b00fa1ce45c6812516ea18445c0860d025643e45c181c5159607c47898b7e83e3138c0208471239a17dc325412b971601f439c8b8d0912120c5bf860d264e2e1426e8225038a2b2c5c184010962213c3e8407d824a2dd43068b8b038a2b2c03e9067063a) (ReplayFast.packedGroup 6 0xda832d0370482418e02882770bca4cb2798c2411e61416e0f48144a09f42c461341ff83fe08d240ac241102a09da81bc051048210d413b503589ce50fa818c2c511d940ae0288276a04b004c2115023a0fe03947c34e918c8a3a4280ec5e7200f33f43d5500384f213dc8654ffd80ae09da17ac6df14c90abe11e82f5055d3fee17b82ae95d3034c5744ff98bea0ae432d4fed874a0aec1764fe7a17242525d8c09717613f7629f8b509fb7135c07a80c51f8d3f66102839327993f5606780e30a2d32ce659893c9f97178413185fc9f87164453f4fc18be617d460e4fb99dba48fc8724c6d83da07dc6364225844a021a7d9c06d009e4a827d6d09b1306097c13189ce9f373b245a84f8f807a03c403c4f878212145a7bfcc0b1fb242ba7bbcf770551228e2bd88a30a693db629e853f19353d9e34c869d0c693d8e26783ef09953d7e131910911853d4620a863c9e9b4d9c34d8f789e93158c8804f398ac63bf2795c4310c9d3c8e36e86df13f93c86352866317453bce1d9906f26b53bb6779935a834f081c0d34ee5a30e3bb46724ec3a5ae41fa751c6ad165d3a564a2858b1501233635188cc9d2310c48364e35881214ca719c0ff1fe5378e04982ea9b13198c3b34cfd8ce642aa2bbccfd0eb10cb62bb832c99fb3cfc5a84cb399662502679c0eb206d297696c8a00927729742c6893a99cb0ecc1964cb3876624d2625d2af06e9195e32b86a098870bec17b8d5c987f048ca2b4c2f8d5a2902614c41b0a713076099813b006d304e0a7912696a7079c5a94bf38cca19ea5f7c1e725e52f46272946686cf03d41b34b8d83d2052a25cc4b927552e2e1d28cb2971308cc99947f382121fca5c3c6f120692bae26c8aea970b04248344b838be24d1a5c0c0eb26692dfe29e92ac96fb06bc7e145bf86ee4c72011c02f0045071e0e385be96f7022c99741ab840606aa5bcc3a725cd2dde35a8cf29633199c58c4b758cca2b3a011c01b00452dce198915896b33adc22b84ce8f47016c3d14b5381da4eda5a8c1ef26912d3e3258f590ca12b1e34b8ac686df0dbc5a9846d08d211945a8436f86de2d3c239846f16b12d3e7198475169d0dbe1b78e34914f229c6fd4b718aba1bb42ea45bd8d2a1a742de4b038a1e10c426546b3967a3d1c70443e1842a0f821e7c565079d185e35984470bc20a1430b480390062c0a5b7c6b51b0e47747d0831116192db617e829096b714147044b058ac23bf2574c0cf0b4d2b4e3e2835c95970dec40b4a098a4249924cfc29504a5263e2ae8534931b157473a898ba372413c29a486f884e14ca42ac55f219d214e89d86c0909f3adc265484d8bca3de2425c5e124b920d6332882886df0dbc72348178c8647aa3ffc5dd1d1e06023fcc26924051fce27885168f57197c32c830d0ce91dd604787748ef70b041294773a0c644f23b4c26320c62b521c1cd5d070635b23b3c2630ec51c7e022841f0e3e02823b1c6a710561b9c406878d0ec50d06333826906811d96333826910121e1c3b1d38d0bf51d7e0f8869b21cd1ce60f181db074e4bb2143c739075613f474882868e93198c55b47398626083439c84fd07a206742d4474789b220d23a1c1e904351ce60ef934320611a4e2f086af0d251ca61948c1c8e4b148425e93790a7107162f381f104fe46ac02b82dd03891c8631191ce8e27068c0d482070b01105620a8eca8df31bc486446f789ca16c429e84492716154a361c7bd0e1a112405e807a8cf30ecc535459389c216c42c9466f82223622313c4e12269186e0ef805503b9174e41486890bf1170e08d81a48b7f046c0fd81a48b7b105422d45bb8b761ffc2ba45a3941228422ccc65f098e0bba2cbc03505860c343a5456d8bea07c20c8c04501da06c489981908a1b0aec1d282ee868320243c383410bf5140621c853889c71a2473d4453a7860baa222c09909ea452a03ec07d1789110628784d287f319dc6f143f18cc62aba1f3c3a307f10f9619792c887534abc32d436f96a611c45ad43538cc6178433c91a10bf109ae038826a868f0b2c18bd00706790c5633488c685af1fcc8f2428d874e0a3216ac74703210ac69bd86690cf50a36870929325b648b2144c69723320a2451088311012106c21b8aaf0cc617fc13189ae85131ae4524869725061b0a143c20d0b4d09e615d865e849746ac2148213806e17d416081f1897a197a0e2c0b701fa3b720a0c4cb09a204a607e80b6817f02c421c84d081071a7434a836c80fb367c1638d3a80d303d483c40118cea13dc32f400d81f60b648a34003896e42aa000c001068a01a45ba808316da000c03e8b791e2e2dcc8fd945080032de40348b750006020c5b6807d02822df40008b7723f62dcc1208128800305045be806916ea00440418b6d038a2b2c006807d01d2000412480bf16de3d4401c803f16e60b54138414180fa04245c2806916ea00440418b6d038a2b2c00180c7018603a417f8fcb171a01e4385902b241902fe8a88bf5222501a65bd808316da0714565800d00fa03a40348b73007e000c17d8b7d16f20f9417a8b770022000418d82d7171602041a28f5116de078c8a8408186fe1b4c0c0406980060bec5be8b7907ca0bd4a19401180060714565801116ea0bec17a82a116f22df45bb8b7316f60f94a1840118006031c03e80cb038a2b2c05f801116fa)) (q (ReplayFast.packedGroup 6 0x32c06891610d7200a4316862304ee511c97b92b080530904028814f044a021c06891610c1a040c07480d3019e3a74719804d00da205430e80a3289a011401480c70186052c63e8ad3171d052e26c8469068a0d9c2a082ad089e3d4c3ec85070a9216ac0a58ba715a63432061c6b90c1a0d14074827118d6342c5d28d1f0a820ffc232808b09ce0ab47aa8e611a3a340c65b9371018615ea138c6b90c1a0d1407480d3019e0d8413880c306ca15049f0873f0f8a1134273921519851136720846508990d963068cb11722329404584651ba207ac0f38c9d158a318a138c5490bae09c429e84e514fa233c2328cc319490d861a285ab0b62052c138ccaf1cba2f842a084e70116330a0a5c5490d19031e028814f010e040c0638e9d1b99031e0a7804d1d3a2efc028814f010e03448b08241044a205402280291d3a38cc0638c69029616dc13840298a9201440a78241044a021ca2680cb005109c663f815904fa309a0a5c0c7029e3a740a581eb18fe44b46dc414b80a2053c04380d122c201b40658241044a205430e86b91c66512463440c7829e3a747198cf100a2053c1208225068a23840638c4d02e2380a063c14f00a2021c0748241044a0d140518e9d11c207a4033808b09ba1f3438b8c2700a2053c1208225010e03448b08815289a05c447682c5212a37c2022c14b008a05c40b98dfc808b052c0a7804d008a2f5c0be8bc6808b09c40a580c7014601440a7808701a2458403680cb0482089440a861d0d720d140748e33011601146028d19021e137437f81f503ee34041b08d14808b09c40a580c700ce01440a78241044a021c0689161102a5134051834501d207a44708c4d1876137402290310e0509c60a580c700a2053c0438241044a0d140818e33009a2f547238d1302e6311481890b08297031c028814f009a0904112808701a2458440a944d068a040c71983650d66052c0be8d1b17be314c13882c52161052e028814f010e03448b08241044a20540268103289a0d945e48051029e021c068916100da032c1208225102a38cc0748103068a1ae430e80a3289a031c1b286b30116052c6038d1f021e139c37f81f71a060d8468e414b8116053c719824100a208941a28087020603a40268b9f09ce40c40a54b9f83d21bfc0878c308d6701d40b881730d650d9606380a300a2053c04380d122c20904112860d01d23a74719804d06c90d861b0906f1fe92b4e1ae8bd10f7a17dc38c8ff7058a42521b2c05106ca05cc6f08cf5178237240f4808b08c637421b2c34504ee17dc1b28001173e2ef4569884286cb13640458bd119de30940f493de818f01440a7808701a245841208225102a18340818e9d1c6601341b280c718ce2e3c6418c8502e609dc5f58603036a31f460f90b906b92f460228463082f0ffc1ae938508410d960638ca702fa3242063c14f1d3a05940b38db0814701440a78241044a0d1474e8e33009a028c47682c5018e0d9463f81671b9d0d966e78cf1177e05cc82740c7829e3a740518051010e03448b0806d0196090411288150c3a1ae408180d3019e38cc2a483650cb2031ca2392b1098216a42eb841705fe36e220bce4d20f239521b2c549029e028c028808701a2458403680cb0482089440a861d0d721964063944706ca32ac17f8c9a818f0904028814f044a021c06891610d7238cc8968f3706c2105c0c140c381960cbca2340a391da030c028814f010e03448b08241044a20543068345020638cc02682c518f6028c063814b17a2348c0b98277181a180c0878d1115a605125e8c14f009a38cc0288087020609041128345058a052c06891610c1a2f440b881731c252f461a282770c062f44858884317a62b4e569873e97a300046208fe706b9052e72d8d1f17ca05cc8588c58818f031c06183450a82052c39f87c5089e474c23491231c81028e63d8051029e021c06891610482089440a80c30c1a0d140818e9d184615045e8846908ca028c6e34c2398f601440a78241044a0b141a28e9d1c6601346118051029e021c065824100da03448b08225102a187435c908698470bfc85a8ced1b7e42c40b98c2298f7053c74e903505fe36f463d912d02ce36fa63dc051029e021c068916100da032c1208225102a187435c8e9d18f6421e73593709b7b40d417f8051029e021c06891610482089440a82c50c3a1ae474e8e330a9236f463d8f3706c2060c20b86589b7b0bfc061814f00a2021c0818e9d1c6601348968159216a36f46768c230b6e010c0da8c50a06b053c74e8c8b02ca36da7d9c54117a340d40a542ad83ee150ca398bd0801f4f6400782ac9a0707a40fa8d029737022c0488b9a9e9702347a5441781321a8420b8fb2a10750fc0a34fdb8b663f6a83dc4e7089d1136726844d1c8141e629f85af152530be3558c2ea0cb156c29d50379cd614e2798cdbf0a8236e26e8c3ff1ea914de2a0853f1ba10a6614c85430a7e387a14cce210a8238aa0a7d03704823cc429b9063048201440368ae70532053c13b80d721b64cb229bcf31206e09048328ae7259a14dc0b890788a6f3cc48328ae704824b3481b907902fa4cb434d8536a0f34bd499650659e6241927aac06b09ce3d52798c24100a23cc48f78241255e459c4638648805301b40ac814f005200da83ac04908453cc60288f30a0df1a84834c5290a4e) (q (ReplayFast.packedGroup 6 0x10e429d45ef8be217ba657c5a7040e161a655d3c5030117be34d85ef177a14d2653c5231c6932961748ffd05d932869b08534993f13b420a4c9d823606a264bc32f077a36848064c958b1620a21f3c3bd07cd109e2138bbc99270a549774c918bda2e2a646c3c501cd32161d2930499070aec4394c7b875a31e605a81de98d72a34634ca89141e198c9b7899c94a302d44bb4a338ce219cc073467998ce28cc633867914a1319e52a83b31471223644690aa98c716347be41c1838215e262cc41b025a481a4a1c5891285313645085349883177c56e4c3b81a23a82613c1b3109130962af823495a7065c56949779dee14d429292a892d725dc134896a9847162476d4c1d8b121d8a60dd04b2219304e2c48a0a981b0eb405a92a8980b0ae432f4873875a21ca5f5d00105d12f969d6841497c31a6c34f8f5097ab4bb40ee4bd3840a489a5e8d2e50272157c116853b099217725e4d1891f95006600c9036976300645d840a38032028a5e3c01920d12f0600c8fc08f4700643d14bbd803230725d3c0191825111600c844490cf00644334ba580323d125cfc01922411e6600c8798804b00640124b9180324e9a5c7c01927412e2e00c92c09713006486d4b79803245ea5afc01924692b4e00c92fe958b00647a14a7d80324bf24d5c01916f125f600c8dca9207006496248fd80324b4a1e0c019078123e600c92aa8a17006428548ed80324ac2470c0191ca5235e00c922091a7006491248d18032476a434c01910d1233e00c8fd6919700648a648c5803244ba45ec0191835088e00c82229173006482c48ab80323fa2073c01901cd00de00c8036914300647354897803239ba449c7032195223675b863c9117424c2c24889803202d488690a9243a3d0c0f045bf84c6178419386fd1a7d0c7607080cf063a16fa439c0b505dd21c63318f7c90bf10a421c82128d130aec8ab827881b71b7454193cb10be148406d85e707ba1a24371c43703891a2600c83a7033a4224260922487bb10f48da853881b71b74541852110be23249e58a89097a43948739089031606845c5894713ba092c04d80db07ba1c0c02a85008497006412584392355036e36e8a830a421b8c370868910e2152477b8533025a106c0e180db0bf121c654686e3250a45aa1eed0e7097a197c90582bf07ba13f435a867490bf1b7454193cb10be1484436c86b072a439a435c4bd03e219742f6904690bf1b7454193cb0f73439486a869b0f7120563458683165d1f2e40e8bf28f7312f40f8933f0b09084e00c90e70342084a3a7c6a10e07006480444a987be49445f9432385560c52119c6dd1cfd037600c8093006e39ac947406f80323fb415d82790cba1a749e9802480c70414649401980c600641be806300de0c8a036c12d165d018e119888d046622f411986ab0646006403680dd17120ddc096806311122fdc450447d9aae2da41508d92846708cc19144498dba3df2119c019031f1bc41198fee80df15ac03740dd8abe01be00c806f00da08cc0c340db90161d3a066c2a118e501ce76f855d0f9501c626c8448804f0ecc1ec401981b601cc036870306f6231423e87b910be0064438886b10da198c32484a9031d0066013801901b61c0c3dc827708fa0dec06e80cd00e201b4190864926c91ee698487b901b61c0c1bd89028f7323143dc847d0e0622e4038806f00da21cc4498815111620c441d87ad07be0f6410883b106ea1a743c3833f112e04b424b8180912f0cf412a860891171b0435588d290e722e4824883b0f5a2314381807100de0f641d883750d3e158c78747b98f72231223ec8c50e061ae423e864123bd11f606d870308fa0dec45c887311f21c1435588d090e721cc06d870308fa0dec45c888b112e098c1ec87a5111f20243c3938d15a9222e45c887308fa198c9b79289111511f643980710e061ae4039806f07624df434e863d0cd22314983864101b60dec23e8897111e222c33188aa88fb1c0c039806f0762009c00c88c5260e190413b80dd019a0c84191856911fa098c6988c7108fa34da455c6ab10a52056038806f064a1a1c8f947038e06231214cc2991941200e2a688028f7301cc03685631b4d1c0e38180db06fe440c1914717864e3a8a381c0db02da05ec8804371875a43da1b2c5431909037e05c807a81b7037c46280db019a01bc036856306ca061c09c823481bf235c1b886ab00da01bc4628569030e084438b80df0e0601cc0378c91192a14f464b40df81be036c79c85a88e0701bc038836b0e0622aa38bc8b9076208c21b8c37112051c0e381807300e21ee41a485411aed1c0e0378703191a15046f5437180e201bc38b8ac706e2438c94d470380e601c403787028e2f0374066832101b601c403783d318f222aa381c7b919351bfe2f092408d67162c5d1468d8532327a316c2c1073d187602e924c8bd31484738444da1422c1c88b43dd8d420e5c9a042ad855a2d9c9858e4a879f1a7434c869f0c7249549dd43678ca218e21b2c06d07b90d8632c865f061a4d02156c8cb27922d7a138cd2b0da634da112c6b7079d075e07f8179278a14ea0a7c5e91e223ed20a5c5eb0482181a063c04f010d030e4d5897c814702546624051a4522882022cbcd036a33fa014c0510482053c04380d101a6458401481d7203e418a014c06d00a209040a78225010e) (ReplayFast.packedGroup 6 0x462446051598d824ddc62f51579d1e39560b8853a855b0ab40be8e54971745e42908b8a984b23f461248a7914e17728a6c6dd13cd44ce8998374a2970a541ba4bd597aa14e273fc69b1cfe14e28a2d10f201a459c6c8836a8c7b3b2c31e513d856e33b24cfc331133d0a4e14980109b4f235c47c88a1006e14c46d34cf38dbe2652508ca110aa248ba445c4bd241609e43d584fd01c6222a2ccc3a505761662411c82319e544ee4cb8679088e2932508ca110a9e283289bc20701cd07f60c4818503fa055289ad3c501fe060a7b1c4bd24161eaca0f84f11ec53cae56d827f0d7a3caa82fc295133e417c952815121bd44ce8b39246a25f24442c589a8a25b089c9e7820b0ffd449e89386a0a257025c04980cb01ae4ec2893c2531141449687c91cb0cb9101e2038b26911b17b44465123896e039a166c2cd24ea0f62305c42b0c154486257904090431a8c41050098cca198c4b746418c82402275ec25f1d79446634d8658a06f0ecc74244a3a64e128a14dc29b206e052a4abc8a11ee925464a889569fcf19944104b6ba58e2dac7f351158a16133a889d26f10512a5635586a9152944263428ebca1ff177c16150f789fa1eaa7a1cf4309951d7e672875f0709438620d87248ebf0aac0c5875ea1b70e7c10285c284a33d8c068941f04a118d62f6865b17c618d285cc39907a608161cc8205073d0a7e072829ea16f02cc01b50b58cca198c4f8509b80aa04a25ebc5350d2e49fa56bcbd715ad425e0fe898a8ca717d4329506fa136425c837509b9c2e2d0c2368e1a90cb4ad4432509788e611945a24d1ba11a346a84ac2351b153dae7b584d08ca71c0c3298097200142268cb8bc70b05421e0ce85270982161a7a0c0e51e81165e2f9859720d13b0652f8a7307662922329c7030ca6035c760505da0ba2ac283cc6dd148938a65a58e2108d638a2161c65f0586196275ec6a51d7941be5a484671c3d3e5e405868f0bf534567cb8aa687ef34541fb4ec18be640047608674a0d312ec32f5063a5f61c0a2ddc51b0b7541765548591153141665598aab0b222a6a829c4bb208138d604980990196036471a504fa2ee1c0a5efcfd11f0d2f5e5eb8bdea0970c0c8e34405880a41725b5c47108d637125aacb6b16aa11cc2378b6696ab2d5423a8e3e9c8b13b428b4b6b9c8a39642388b6a97af11d42358bd6a08f3adc8a490e8a06f0c2439088c6a04f409c58b4fc18a664e744504c4998923f0281aceb723e21982818c02108b5409e6b8846b1ae90046008865aa0133adc31090e885870c3416150018cb6197404c87029ffb359c9028d369fef349c5d782c71ab93fc66d58da908ce2c82312c62508293fbe5418fc3150d3fa601e803b00013f9e5928463164d2c8e078821c880b101459148a789de176244bc69b0d2e225a1c8c8a70722485c59d4fd7968238342358e009f833f046fa43918722118c59b4fcb813213327e0cb3d08ce37f23fec7fd0d813ace7fa85d68447088c30d4a9f9252162c50d49a782723aca4acc9590b162a7a486c90d0b16269a521d11d10ce2e2a497c92f0b16290a7dad39d06963de4099813b17113e1661786c09ecf1b0441888331012174a65ac097012632d25fac34b086e4e6c13780189607013458b4a9d84aa271a114c22917e9255e54e858b12ad10c62b48da308622c0c2878441264e1c042524f0f8d7a193a1dac6f31d050d3e09c83a525ba3c3c5de4143876a050c1a74f55876633940d7937e9ea34e747a2d39b19624d9a7a1d32709493cde1d28f0f866a0adc1cf93d30b853bf63748edb874e2f42759c22d22193a8e131901696eb14145ba4ea186e2018c4394e7f827a04d45c44e6f86963de409e8135273a2e224dfd0a911fa4a9a4b4c96912ea097c4df4e6b88b6396e209853289c71a0c2714c238a9a308a686c0f51cb51d1e0788746884f45e42134c3f8de23432344c3a50d112e6e0468b9a86c70d8c61f4e618a4649f22e9c6a50ba516ee2c485ba9723024c5c841f383e64c7a5b7c63f16dd1a4e352869289c71b84271459383da164a034c1ed00d1397617d9026894f0a84253424ba2f2092a37ec6a70df9396e26c9052802f024400b4b8f8dbe46023bcc779171d2d7e9118b5e9cab37e470084631c192f8634b8be080c302c40304e538b16279a726c93d0b16296a720d3a50b12162c4ae4e358a2e13324a8c5890b1a2542709cc2f1ef92536548858d1299380e37482e89bc315a43788f849ba309146e5c2051e9d371e21784d29b7f1a7c34c91c71ecd21be2b185350ac621bc5de49f98d5a27e244bd243112d36f62b190fc9b73156c77e4da7875a4b0a6d0cf0723e9340e6818ef69b27132429c81750a65355e5e3819f0b0d34fe02b805b03c525f64be81e2887b10b421e4c25978e16022edc8a10bb510f62f2843d19d9176e5de8f748bab038c27e85d5184a176a5f3cbe719ba06c469043a9a2ce0ea21e2c377078a05441b54d23886e43fa68fc303269908d606980e30469109e2b18ef7084e43f268ec40b1779346e5748f629a330eac85b4d1582ae0daa128c2510cb9344e0c181871a23013c7594d0d8abe3e12685c1b319b9340e29093789a0314843504cf183020d5c0c44cef994200da676c8a1171533167f8836c87930f1c1e480e6998710248f84cb7996214d42998429177932c629188a1177a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bb4739463d84c6097c4e043d190e60dc420d830120fe42a21b6c2250aca1adc36c864b0bde290c3748bfd24c614ec34f85250a4624bc0a88a49003e0a541b6863d07a244f47d18229064246a2524c5250d3e22845cf805900a60bc417780630311290e2b285ef0a4243f477b90cf16e6438c68e93788c3b04f430e8538946f12ec90e48f9a52223e421c813d0a750f9e19783bd271e0f9a518c3ab045604da4fec32f218d04a602b812893d33adc5ac84d093cb475429949dba1ca482c0f890e715d2081c5d849d397423552030c43900c125a687284bd0dc125262af8448918306bc7cc434190120d048a988c092830cbc521493d8bee25a249bca330cb524d60268ff30206134a497d135030924b615b9362923b081c2ca44a38946132a266ce87099908a609c82288c7b0394189863c85bb3f7c21484bb05ba134248bd2f9273e039a437c0971bc502c60588cc8886702c42194823857221ca40dc2c12171205651980028dc343dc32c46b3897600da0efc0b5075a3a844398371221a077c15a82b920fe046c19084cf237a134a323c027051206b435e85f706fe191c16283ad016a04e492d81e1222e194464c8bcd186644fc0878f9f0149191e2fb82890d7a0dfc013925b0ca20c6c6da45979682208c5e643bf8bda1aca1c2c199252d0d9e160801086c312dc27884ca8513009c9d1802704560a22156c4eb1b150a2614486f1004e47145e84289804e0eac09b93c1077e0a242b8852325010a26617802707561af42fb8597070a20dc383881503c6191c2f682ad085e131c63490ab0cbe47c45f182890d2e0d9a144c5ed215619a41b082890dc23592156c027075620542fb8bd50a76038c2cb86bd24b631a47ea8ecb0ca20ab2323c027075620540ee81e3070a20c440486bd0d76191c20d84c718820d843d580e325d9191e01383ab102a165c2fb8bd50a761af492d8c690c8e116c7ea82ac902b04e401343d591421d3a1dfc02727820eac09c925b1a3204dc0ee8bd301560efc1ea8199209e1aca1eac027075604e45e981dd1a320f549768539098e33f21dfc027075604e40ee8f6f026e496c40a8199077e413c0084815804e0eac09c81dd1ede2f4c68c83d525da0c4c29c84c70cb90e1636286c10d5a0e1227bc4f71fd91d7e3a5865b058200da359ca330d6504de09b92708d67196c32c82bf224515c64f489aa889312f4681438594921534520424b8cce3af20d0c1a1027604a4125434d9c4618446c042af8ac632c443742139cc21484280821282870ebc3754027925e009c0a186ad055e4ddc4e3871704aa04b416a891b0dc22fdc40a91a71ca50b561d282bb0ba214347ef80930166235c5af8f4117210abe35686c110661a9433182af139e1ee450d8a9f26d10abe36088370e0e20c44048bf313ca39a433484bd09fe482c1a684ca8287009c4fd9377126a274c33187b920f229142c58e12804f24bc16a8027055e1ab438b86c1025a20c43c98143070a3d543318ba31c9a16348d38a5e870b1ab436088310e2e04b43528a530dbe198c3598c6314de469c5394143925e1ab4360882f0f1e20c43c989c704c61c5c19382c5196648dc4a0893d0dbe1d7c1c28ce51036178437e81430ae21122157c027055e20c47c242af855e24d45188a450b163c82157cf850f0e20ec3d682af14621e440968f210b1a469c524434d88363102157c2af125e32cc1ec42af925e28da013c92f18be1b04418883b10661e4c3d689fb140e0abc96f80270d4a27f448e866319290b5649789170d8220c43c9892d26ee274c38b89db12363d544eb42af8ebe28020a1c93712920e14672834d02860abc08882d49dbb143478a80b311ad316615d90b893d30b045af49178d5a245c62f49e58d824ddc4188a9f13c9217e290885f1db927969bb90c30dba286a438c2c121b51b8637086e510e124be4978ecf13ca27a43dc8e410cc64dbc8b08c58889324d44aa86ad0cc611224f4c92f1d9e27944f4866326de2e8c2c689ae974731647b390e125bd27a62fb893513d2271a4f2c6a51252317c510858d0d82198c4188ba314021ee48b68a1a925f24bc4f28bf7a6ee27b448d86630b1a20524f2c92f0d4a288449489cf22b219942c68831272e3d9c36e841b143646ac76e909b21dd24be49786f926ee275c4e9891b0dbe1ab44388bf70b1604b48d389e6925f1be4496cc5f14021b7c360887110622a7c4048521097a1c949d4841b006243fc56e4917a6ee274a3dcc4bd04f21a2434d87b887830aec863900322360f02486c92f0b1a24b2485c90d0b1a242a48ac9150b12162c48b491593ca163448a492d8b1224b28b1c2bb0a8e19cc85c51618dba26a28a6c3350ef541a63358614884f14845b984269e2b3ebc86348159ece106c40a812d21de4ddc8a68f1498b33d9c40a8c5918c93c569bb8f151ef940761d88c849ecf1a8c7b386850d0645a2466c32f1a012236334888c902b2054466477b8bea1dea7e0c4371f8121b600e886c91130eb4444499f8be2267a7efc5f320d1175606985d492fb46144be4a51875a29420e0c58b0381037602a80dc9aaf1b94980486d81aa355a2dfc6a70b7d1ee643687b89e9707bc7a54d1f81ca40720ebc16b03ad06460f38190972303ec5c84ad39a3e0dd227bc2bb0d123f7c64284f715a544263348c8489c7138c8848f7ca2b7) (ReplayFast.packedGroup 6 0x171e2e38c169d2715040ac8c748f37170c65d4625986e32b43128d7119d2034c64b879b19cd325e5d78b1700762f3c6ba84d9187603a46a5871b0fa21f6428385ab1da615bc07480cf10b602846058c968c4b33a40698d7b091a18948214ce999d235e45e78d750b6638a2719d0af0b2212ca714cce71b1704146af4d878a6235ba6a5cc3b1a731c3c5c04d0b9bc61f5c3e7944499d333546bc8c41179e35d426d8c3b01d240f46744cfd8fba141a674cc3b170133565d78cad81f6357a61dcbcf1aea034c2308c3b1aee11bc2348d6f203e35c264bcc1718f3171c6b94c3b9876034c63c90bd1add31e65e78d7508e2310661b8b1698772f3c8138c378202357a613c72303d22fd60b38c74979f04246af43f387e635ea0a9c47308da35bc6bd81531ae1171e0d681b11976046c2e34b7197fe32ea583c6551af92b5e6cd815d18e92a861ca8d5c8297052c91e48418d4a210253dd0b315ed29268d18af6946f07841558e9287131e443c28f6106520eb443982ab071233a40c5821118f128c63698dce8337066c29490e692ef1adc94e43d18bf617e412a83d092d3082c8464939863634ea466c6b50da9208e25b900521d110ae42281350856179c21d939d04de208c01b442b885628da422d39d17e9206e0f587cc8b330fa42cc481587622d7a405c521174110ce4708433137d1f2e15591210af11e7e0788f288e4f29ec32393e48d1b415451940cd819a3ff214cc2990d191bfe20086270d6749cc05043bd8d521bfc824435f8ade167a0f9c57303e508be11780e681071c9c1d1910f05820cbc62083bd195a1c9c88782c1065e4efc80683bd02421e7c34b869506be25a4524808314621aca3cfc7270746443c160832f18822c1a3bdc77b26a5020e1de83a3221e0b04197872718820ddc04192a5270e1b843d585811fa24c6c5244727a21e0ef435c872706ee325c98d800d1a3104f609e88a08ce72a84339477b8ce64d4455089cc8e4f17b435c88cc8ce726cc9a889f08c171af430545d58d461752330c20d118918f635a920e8bab1b9c8568f7c8b33179c21d83a50f720aec865827920a62d7c46b8f9d21d60f049e991631ce232421f3c6b70dde0de41f38ef48a17179c2cc827e8623179431f86b523ea2c3407283111d96361a229c285257647921b6c7650f9508d61318e630efe3b9c40591f90d1e2b52113d3af0a42089c2cf85250baa4ba42b28f991f0a148c34f869b0d2e18f45288235187610546c5929f06da142c0b0817708a634549f28e291511114e11a8d8b108a0b14330825505d60c242298b768cc308d46c5884525be167c33080511fde198c1b7876308361ca449c466198764a7c69c8e330cc238a461b8b4b179e309c66a46618cf232cc76089970a963ac46858ad686db0dec1b6463d8a42089c2cf85d51f3209cc33083cd0e4e19cc31e86791fde352a339c2271f0a19cc0838d8b1faa2052393c3cd0636167c68a93e51b8119ce330850b1f3209cc2b282270baa3e14291869f0d361a5c33986e90daa32dc26784b71f3d19ce0bb85650d3e1a5c4bb8235082a0e2c36786ea8cc33e6413985d50aca3e1434f869b06f6417c65b45d5844e15947cc8f850a4217541bd881703ae0db429d86730a4a1a6c21c86610ebd19ce18d859f1fde36ca2eac5d51f0a1594292869b0a7610e43af45d59f0a3e642b2869f0a7632dc33986e9074a175490046738ce6206a330c52308c247c434f8cb708c219cc3388f8b1b163fb41c585d584e6188c3bd450b8aca14940eb81fc844f14847c292cf044e3a3434b86ed045a39d434d879f09ea175439383090cc1089e1138b71098633f42854fc58cc64f927d1c69f0d2e452a7cfcf9f0c46092432d4f9f96ee4f0c1294f999f0a1594135c5230d2e1a6c748863f23ea149434f853b04d63dca7c2c099012e1a6c32f41d583aa0eba7b6c0ff1d353d8e1d282bb1f4509be137826d006d2b4e7f4807a94071a5434e8ad325e90e8646b83a093b314dc6e7497580d6024426f8f56927b24f44ba8a0304b62762180c2ef05e20c0428e496b8dd20c6c7c688cf05dd25069dc89408c7b18f44b54d159a2a2a5a202cb55210a101235fc54d0d7d3d5633191129117222c7b14f41a1d61a7413c4ebd84da0b745de8bf49d4302c413b4d1fa082347c8a14c018d4e096c6004bc99792230a5f2cbe51d953a1e3538c009ce704e477e822d03c5394e09c92ce9c9b156c88043f38c4245221d4c0e3019e038483f849b07e50a4e8b382930751384e18492329bc7135c7664db98f5e215a6cdc2610f76150c27293d705153606020807b270203c46754c879bba14de29b8c870a7a31fa066c4070a8231c40668aec85333db414c4d65856a0bba6aac541132d34760728fc499cb407c6fe4cc988b637f2030c13d00c132c62788674992b14b429784a48e4f13f43934c699ae213946bc4c63856e267a031c2ef00c60bc2620d167259a0e62216c533085a2ef22f5c5eb04da18225fec69b087622825fbc55f0bb62284216853297c704e421b92ce96d7213c5b54bd5a64e4d6478984ca97a71adc4974aa58b1636e45524bd184aa09fa5d1c5e700212e8625e93a8973f148488f91ec97230b1c6cd45bd8b7a3c4c30245bb8b2216ea5acc6491a75294e18d86511a7526b64d6858d121d29268a286b9192d290e79c8952925f)) (q (ReplayFast.packedGroup 6 0x35ec9a785591a4e1af4301842f0ca1051e079803b1aee11a426c824d022d04366b8803b1aee11a47498a7f093235ea003c03b1aee10240038b17090a056463a85c7021a35d43f58a7e821b001c58b84091d11001e003847f1ae9001e0038baf021a03a601d8d7708ea2e0438a87dd0e221d6c0758139022e16ac28384db09ae35e46b98bff013232ec6af8b5301d2339a003c03b1aee13242638d751ae6135c0a38b1701e611d420e87d90fae1c3c3e7807b000e12c20a3c05d01421214043410d881200ec6bb80a1021a046408d8c75197607bc1d48baf19d2171c0a3873f0fba10749e28b16883b13246ba803b1aee045c2d580f308ea16821d4c40919d2046463a811b197607bc08f811d021a00ec6bb81170b56171c0a38f3f1d8e1d643888b5319ce05ac58b8b8108ea05ce6ba8d7b09da3b1201dcd87109e028408b8173162e14c45d7803b01d6022c0328a0d0b5610746ba85cf0b8213b46738d7903da25a46b984e108021bfc65d809514fa2c8c2e187d307521caa2e1c3d71ae604e4259856f0b863c9c6af4a7d81d600ec37f8cbb012a07b403280a10eaa45541d4c2f31af6039c1d48d5e8dff06c437f4969941a25a475b441d92d21072427c531175e05cc58b82c5109e11848b9484f909e35cc75b8a0c909f213c6ba8173162e135c53e484f858a045c09c8173162e14c45d7803b141a16ac2e785c10b9a121c6738d7903da314486681b119763adc819811b08261c4a298c0a1022e04e48dd85311aea12ac1728d5e8a63045c50684ff0ab614c44274a0d82e62c5c6b88a0d1aea136453ec9451b0d28366c381170b9e339c2e08d7902e62c5c0788d7108ce010403d8ad70e1525a62ad8116928b045c2d593811f6e3b323cdce8f162d16862638c790a0d155e242903a887f2e04075907086c70bcc073407f962e01fc5c08db527aa3d745d741bd81ea1f643878b81269e2ebc6938f5d1abd031e0638b16822f04b408b8d750b4235dc1b1843f1ae21e6c63a87eb12d22c5c0798557081229f409c8187141a251410885c70aa61f8c3f382610e222d445c0934f191e06f22e3c53f0b8d29f621f8d710aae102408b8d750b4235dc1b185af0b8f40e46bc455792d22c5c08b8d750b4235dc1b1843f1ae235bc87e85c727021c543ee8de30aad25a61b180a1018d1fae050846f08ea35bc58b805d010d1e6e2d08d77022e35d43cd847502b22c5a3cdc5a11aee045c6ba8363087e35c43f58d790b5e04e475b879a8fd740ec87e8ed08f3735cc6bc90d71502364498b443f8b4235dc08b8d7508d20d8c53f854118ea055c67385b7150d0d8e2d08d77022e35d46bd842f1ade43f421f8d71094a3a4c1b1443f89222c5c9c087150fba171c6f18d73264e18846be84dd1d990d8e2d0842f21fa35bc6bd84611aee045c6ba83631ae2124458b93810e221f9c2e3855286c710bc6b784610b4235dc08b8d75087e2bac25287c10fce154c2db83628b8f16dc2d78ce71db235e22d0c563022e35d42988d6f083b10740b98b1700824e0438687b323fe107c6b884010aaf3adc6b9441d88e205cc58b436b9ae611c4020816fa70210048fb411782de045c6b8929103cb45946bd411782de4a446bb85c719ce25a46b790fd08ca0ffc37b879b1af214242d081e5041a081c105836b197631d408b8541028e1cdc39f87b30fd61074323855692d3171c673816f1aee130c6b9840314fa056458b846d0dee25a46bc47db88da1f6a53ec5c702de35ec0c388cba132357a2e3c16f1aee171c26484c3175e35cc0b58157162e31d423685410fb73f945c045c79aee35bc87e8e8d038e055c6bc8cbb18ea14fc7cd8b7e82df05bc2e38ce68f3740cc6b8846514fe150429e8c751af2082c74546258a8229fa2e3c0a102e614c458b8d6f01e2171c3128e452349189607885c7008201ec38687b323fe107c6b883fd2065171e0208461090e01ec8fe8d70872f11fc6b8436382d6339a0fcc66d1af9048e0b18c7481d3137426d8d7d14fa35e2050ccd5024635e46c58ce703da2f3c6ba85b309b630ec07485070fb61d6c10d80a1182e362c67381f9019e06b40d8879a81432f3c6ba81231af2362c67385b309b630ec0748043036a3e2405041f98246434c66a862506c606b47ec8d6d024e033c0d183971aba048c6bc81f9179e35d426d80e91abe040458b80651a9650b21b1ce29024635e40f68bcf1aea16cc074821b024635e45e78d750b66136c61d80e919fa1d72091cc3b179e35d446581231ade30dc58b8d810e1a1c641b18c1f19a90d8e66a81231ade30ec5e788cb186e2c5c6c0870b0f5e0d8c67386251aea033c0d885c7197635cc09381a50ade215a1b1c1ad024635bc5e78d75186e2c5c60880ab175d048e0918c4082bb07ac0f48d6d06c631d2091c8cb00ea048c0ae81868b8f06d42e347478a821d1a0aec8cb19ce01d40ae412380ea232c6738123031205765d68d71195a325a091c625019e048c0aa8331065e0d8c6b688cb19ce05748de8d771d6206b46818ff49d6307ac5e78d751a0e1d646af8d4b01f62eba465c0cb01a6034446546258c4a3352674c4831af5189606580d319d203443128ce71197232c6af4c7989ae35ca312cc37162e00ec3128d7719d230ec5e78d750b6e3a6438687150e321f7461d8bcf1aea03a4067885b0142141c60b84d718f1) (ReplayFast.packedGroup 6 0x5e458b407f801e058c63a82751af207dc0038c17021e019c04581571ade01240508d75089a03bc0d6817309b635c42798eb701461184247848d05e63c6c03f417388c613640b5c28b0a861cfc3e2905082af003c0038c17098e2ebc2408d71098635d422680ef036a06cc6738cbb02f22c5c8138ad30e16058c63a8d9b04ea35e2092c01d066e43ac05b411f8f6a1f64686400f801e2ebc0039174801f001c60b809b0086003c67380ed036a055c6bc811f1976049463a88270b561dda092c57d090a3aaa08fc00f19ce055c6bc8007182e06d42268d7702d6082c0b987310705003e6bb8007182e069c58b80eb001e32ec0d9866f023e1132007c1a7095e16a46bc857d1d1a12bc0d385a91af215f458b8d77024a35c423684f501d635d422681ad1d563abc0078c74824b12bc0d385a91af22c5c00381931976049422681ad1d5606120c9c007182e06cc0c98576834f069c2088e89034e0e34279809b1aee001c60b8d75089a06cc65d815f18ea3adc24a8d790afa1104757449581de136c29f8494871b0284a0041a79aee35c41c68d6f098635d423481a6871b35c46bb838d02be31d40038c1708ca0c3c0d386259d4e35e21c6c00708c218940d3430fa6263b245bf41a79ae235dc0038c171aea113407781ad036632ec0af8c75001e0c3c6bc85af0c55003e2a084d9014216ac3158d790afa11142e581a705e6003c0fa86eb071a35b2315c4d91b363f1a0abc4af0b52001c60b8d7701da07b40da85b1089a086c26187591ade3d4c5bf81568b532c5c075862a849b13e40038c171d6e11842d480e9040e080410687570eaa1d7465d8ce71ada1c643ee81af049a41846ba8d5d0caa141c26e8d7c8c5735dc6b98007182e2c5c01e862b1aea11d42d784db0dff40f403d462b800e1896261853a83cb10440f244eb800e305c01e84eb09da35cc6b8846d0a7a171e7f2807a8b8723f432c444d9abe171c2e1844d058a1894230902708123f4476546258b8e15dc58b45c78b86171c05090111af5171e6bd85c71196170a2e3cd5f0b9e113658b8007182e171c0878c75022232ec2e18d7501362124230902708ea10246bb845b1d96445c0b186b91fa2347422683ad03c5173e162809b0142357c8a38ff68b8f35d40778007182e010c45a45c39aea001c60b80431ade304460f8b170e361cc42e3846f1aee170c09845c79aea35bc0038595182d170e0038c17021e2fd22cacc1f0e361cc4077913100261c7a2bbc007182e14c6021843e8903120475b44958116001c60b80a1021e07dc3df92d105e61cdc051871910b6339a242d3f3035510760038c17036a010c63a810f1ed2001c60b871b10b50ea60038c17021e06d40218735214d064625784c3098a09346b78baf0e361c7438c808b01da3cfc3ad81911976508c1d44191800e305c2a484ff02222d4c0c8921116a22fd21d4c3a9040e15f47e643b9a14e31d21d4cd7100d6001c60b80a11af231a40f681170e464b441798c7504062e921c1c007182e06bc0889131023d09360038c17098a071e42d8bae82e702845d284eb000e305c3a2900b1abe233c182838282d7084400385490305055ea118d70823f130c6b7411d96fe493c8984119821e0a2a08bc53d0a862fd46bb40e9800e305c1058201040e31d46738cbb035e1d0a042c4f90b2900ee04884d71d2d001e08b803b000e04646b8808518ea03a487e81570bae082c78540e9823235c427680e91d9604646b880070076396a074c1191ae2031e2448d7a810b04646b880071ade00ec6bb8139022e0214019811d023e046c65d80c701d22c5c020816b1aea05cc03f870b04c22d4428785c682e713b42448ec482d703a458b8085023235c40038d6f128a13743158d7c81d3021408c8d7101d2093408c8d71022e00ec0b585d709f24132074c085006604647448d70818f047c08e8033023235c40038d6f007635dc230846f02e502160038d6f007635dc050808508c211cc0634085827e04646b880070076045c07481c7162e14cc34b869f010a175c27c8415049b12446bd41c7807601d40c340e9800e35bc01d8139022e02840e38d790b9608042e48d7502d62c5c0748945175e13748dd8d7d05ce2ec44f280dc838f071c65d803b1aee045c2d5853f07723f720e3c0070076093487e81c6849b09346bc803b1aee14fc08c8d71000e35bc08b85ab0142339c2eb83a9162e051c38887e70aa50ea60279324849b001c01d813917da14ca0a3c0411d3104660038d6f007635dc09c81170b561194299811f023231d42a093390fc61eec1308d9b215e2d446bc8b711ae50466003803b1ade35dc232815719ce056458b804101e247f403d410d8aee2d4a003c03b1aee04e408b85ab0142001c6b8806b021a35d42648baf011604646b984df028e093458b8b8101d61f6c38587110a7a15043ad8d7918ea13bc2e4820b19ce21945a98cbb012a441407383c905e6206c6b6424d828e001c6b8810d1aea00ec6bb849502b2189463a4147800e35c40868d75007635dc236879a823304346ba80071ae200ec6bb8e8f162e11b40868d751d1e2c5c2648baf000e35c45c087110eb61f9c01d8d770272045c2d593390aa631d429e811902ae35e45ff8146821b001c086414799762d4c673410d9ae200ec6bb8469022e16ac0868b1701e6051c3ec870f0fca))) (q (q (ReplayFast.packedGroup 6 0x1c1088182801301fc6bc80090086044c6ba4043808635f403f8d770012054c58b809f1d1e35ba04fc0431afa01fc6bb800908c211941f98d708013010c6be809f1ada07ac03f8d771af2003c6b98091000e305c0508009162e00f40788e99029a1c343888c430e321d6c5d880eb01d2081c5d785b7197635d40d7866f099235ba004c0431afa027c6b6807f1af2084400380a10322002408f8c43030a2ec2004cd7900ce00240358c751ae2155c0a38d6e832335e403f8211000e03d40768d75175e357c0498025030b082c0c1411f9af2010c6be84fd013e35b40f5807f1aee003c6b98091000e305c05087230f9a1c643aa80eb175e024c08f81af1976081c07383071abd05764778d6e823f07ac0078d7301221c8c38c87cd0eaa03ac5d78d071aea22946bd40eb83d6001c60b81b502e6306410c82c51abe0f5c5c24043813e35b40f5800f1ae602440038c1705fe04bc6b7811f175e010c076817301d61e6c0a6c06502b903ae0978d6f00fe35dc6bc8461029a2c5c23680ea829b047c5d78173000e305c076812f1ade027c6b682ff03d635e40078d73012240646b8806b0e4635ec38c8f470b9e306208fc12f1ade01fc6bc811f0226053208fc09f1ada0bfc0f5800f1ae602440038c17023e2c5c032803d01e2057678d8e98823f04bc6b7809f1ada0bfc03f8d771af2155c6b8806b023e05362648d74823f003c6b9809101ea16dc08f935c828f003c6b98401000e305c024841f0f621edc3d78733096604c42b781ad035e364465d412f80fe001c93c411580ca11cc0788f1b028d027e03f8211000e06240038c171af2028404f8d7d115a22e45d7809508f2044465d409f800e305c04f8d6f009235e410680a1022a13bc4628d5d04220be46af88ab012a024c65d81db14c62ebc4288760813f04543cd811500fe35dc04f846d072d027e0788007182e00f408a8e990e1a1c642648baf036a027c1628d5f060a424208ac07f1aee003c6b98007182e35d40b980f50b6e2ebc08a8b17007a342c23a8e991ade1c5408fc7dd0b4104560b98baf00fe35dc6ba8d79000e305c0978d71022a35bc08f88ee822b35ec24c8173022904be0508093041a13e407383051abd044e6bb846108de11a46b780eba07635c203fcd7900fe03ac089812f02e60454813412f9af203ac050814c822b01345d741139af2001c60b812f030a2c5c01e80f100f61c3438c81130992071a089c007182e35e40c28b17007a03c403d870b0e8209840078d7300fe35c426f806b012205cc5d7811318ea043c0f481450f9a0644103820d197635b41db900a822735e40978173175e016404980eb14fe01fc6b8800f1ae6137c2018007182e061458b803d01e201ec38587bb08961abc03585490122028455f8ac1041606440f3815d03d632ec6b68121222e22e41b48d7d081e183c01b82370dea044c08a87e10a3d0646049800f1ae6137c20187bb089601ac04880a10f9a0bcc07384fd03f1061609780eb01424f120b9c007182e06d4226415781da03c45818bae825f028409784ef01d605cc28b412f801e35cc03f8d7109be100c6b78173025e1c340ab844b00d608440488d751b0203d458b8c270c1a0bcc33690fb1af905ce00785c10995055e0078d7300fe35c420184df0f7a3d4c3ec812f0b5617046ba80f50a0d04be3e7800f1ae60d7c25940858f9e0212075c12301d6048c6b7800f1ae616ac2e08d751a162c5c2508d7a8247125c6bd40eb81d603be24d8d7a81d735bc0078d731aea35ec2508b1727021c2c3d7808586be215a03fc00f1ae602845d68d6f080201fc6ba84d7010a123c58b812b2701028e657859e810b13e47658413000e2eb429c407f89f217047d8400f800e305c007807f19ce02145d781b5089a51a40428baf00fe339c0038c17036a11340ab8d6f0092003c0c88b17234a10fa042c07f19ce02146bc81ed098a35d404280ef035a13146ba807f19ce02146bc85b309b603ac6b880f5001e028c75b8507091e06f458b408581d635c403f8ce7098a35d407a800f000e305c75b808508c2123c65d8b1717de15bc7c0824c81df01fc67380f51af2048c2d9821a810b081c04240eb800e305c03f8ce7030a32ec0d781e7022202340778173098a35d40ab8d6f0132028455f8ac1025e0bcc073820d01d635b2097c46309b20ffc03580f500921f347ab8f2d1e521cb43d88f530b6a04bc210835d04b23d520c2c173123a03be2628d7502ae35bc23184d900fe339c07a8d79024607b42d9821b0a0e06b43ec81bd1ea603bc58b4173898a35d40ab8d6f08c6136403f8ce701ea001c60b84f5096a35e409181ed0b66086c28381ad035e1f5465d8d9b1b2231d2091c1571ade003c3ac870f27022c5c09182651ae1048e0ab8d6f0eb21c3c9c08b171ea635e4077c11715d5028e0ab8d6f08c2118c75b8d7080ff01fc5d784c5014503ae17f8b071885028e0078d75014635c475b848d1af5028e007812309b2003c07581571ade028c58b93810e16098438780f300ca02841458d790b8a1ddc2228cbb05e602340f78f5681d7001c60b810f0245028e0bc800e80ff055c007817900fe118475b91a480ff001c0078157182e01fc65d81b302f22c5c6b78049087d01fe045800f000e305c0b18c75021e09d46bc81f700fe2b1417981e51ae231a42a187bf01d6) (ReplayFast.packedGroup 6 0x1c60b809f1fb601a47ab87231e521d5479f8f5b035a06bc0db821d1976010c6b88071204e31d405d91e88087005c0b98baf008635bc0508059016e35d400780090b1e001c60b8abf158210240608c75262601fc6bb8d7d217a19dc0718d5f1d0a424c22182e510290306050801702e62ebc0218d6f00b202dc16280930242364485080370ef20e041ca82371f26357204fc0431ade00940608c75018a01c46618d7d013e357a038c0171aea35c4038902708d203a2038c00f1ae6100c3878f53002e35d407a8007182e01c405d92bf162d031600b8173175e010c6b78059012600246ba85b301ea07b42c7800f000e305c0508759043606b40d780b71976357c16c82e30242364461291d50b0103061798017001235d42d980f503da02846af809f1afa01fc79f87591e4901fe0038c17021e010c6b7802500fe002204fc2f3002e05cc5d780a105fe0be46b68d5d05b20f8c18f407f8516330c6b84043804a005c0b98baf001235d42d9800f1ae6342c58140258012005c6ba85b301ea003c6b984e1000e305c23080251ade01242008280804b00946748d70804b118400b8173175e00246ba85b301ea003c6b98403004a35bc0918d770a7a01c47a987d90b4100960078d730806002400b8d750b6603d42708d0b0a0e2c5c3ec80bb1ea601c200bc00903da003c6b98007182e01fc6b78049002e010c0128461093a121c58b8d7101e201ec3878974804b001c60b807f1ade0124004800f1ae6027c65d8111035e15cc0128130813f010c00481ed000e305c06085ab04fa2ebc06280f1162e357c25582e5013d03160608043018a31d40b385ab002e001c60b807f1ade01240078d73001213840f6858f01222c5c032879f1eae06b43878d9100f616048d285272065031602180c10b9a16ac00b8007182e01fc6b78049001e35cc00484e103da0244050810f104e11e43df81ad175e150c6b89033006600842098713219a02da060c043002e003c6b9807f1ade10040038c170092002427081ed0122028428b84ed1ae201ac0ab8f571e7e1ed420f91a502ce045c1dc409f83a21c02021cd7700fe35bc0078d73000e305c00480c11976024427081ed002e045458b8043013e15bc6c881ab1af60e9c10888a503c5027e0078d73012201fc6b7800909c207b400b8d77022a2c5c2d880c50fc603ac230809f0aa503ae6bb8007182e003c6b9800900fe35bc0608cbb09c2100402180eb0b261fdc3e784b281d7080c2c7800f0a7a445c6b884ed20661174209911d0b020f92062c00f1ae601fc6b7800909c210043d784b2818304440d78573226200965688b7c802f00240508017004a2c5c04f80bb26aa35c205dc1170011027e245849d1ae214f46bb4025802e002401280c71ae214f40778d76804b01fc0038d6f001200946b8946d2065009605d82f3001e35cc2708c6f0c1a32c40fc40178176001c60b807f1ade01240078d73013e31d400b8b17004a03046b891a50b8d030617980a109da40cc22e802f20ee35ec6b6862105fe35f2012c007182e01fc6b78049001e35cc00484e108c201ec38587110f761f9c8288d71090e35dc2d88552802f003c6b9807f1ade1004004801708c2122c24e8d710dee35da00bc09f18ea357c179807f1ade001c60b8017022232ec04a8203107a35c453f846501d1005e04f8c751abe3a7469380c1017601fc6b7800903da003c6b98007182e02840128d5d18860be411d8d6d1afa005c80787f30eb6025404985ab1726086a012c09f18ea357c179807f1ade00240038c17012e00946be82ff1ada082441e8d71018a0474074c1671aed03160038c17035a06d49c98bae804b003c6b9800909c2001c60b80250fe6080c2d58cbb035e07ca04fc07f1ade001c60b8009214e027c58b83a9175e01340038c17021e003c6b984e108c2122c0b58d70813f3b1c3888f3f0eb202ec1798007182e01fc6b78049001207b4050807500f6469423084ed0a2e16ac062821c80ff00240f68007182e027c0758c750226429c79f875900fe0bcc05d80e880ff00240758c750226001c60b810f00fe11840078d7309c207b404887bf01e2357c9e38b168227150c1cb40eb80fe118404f800f1ae6002427081ed01223a3c58b806501e203ac65d8095040635ec08f8d7708fe044c6b8856f080636440d5812f0f3e25d42c88f5308a2183432786cd238904be04a80a105e6039c2788d7d05fe0be45508d6c823f03c4032800f1ae6002427081ed012202842d884eb06c61e7a089c47f1ae23a3c0758cbb0422044c0078d731d1e2c5c0788065001213840f680910e461f3c60541138242080c04a800701420bcc07384f11afa0bfc17c8d5f1ada357483f9151075600340f140eb962e03c40038c1700ca027c0078d73001213840f680910ae62df479a874101921d5417980e9843203161eb907f1abd01fe04f80e91aee03ac65d809500fe080c0628167162d03160078d73001213840f68007182e0284032803d01e201ec38587110f761ebc062875b05e6086c07384ed1ae2100c719407f883a01fa075c0e91aee00240078d73000e305c088857317de2df458b87451e7e059c63a828b072d03a604f800903da001c60b85b10f3600f474c8f651871027e0038c17036a01fe2648bae8013003c6b98d790012137c26b8d711aea04bc80c8d6e8087)) (q (ReplayFast.packedGroup 6 0x514355832b165d011e18d8db506fe0d141398d3b127a00341ef8cf70f4e1ea40b6816102ee20cc3838c2d19122cc43608047021e1aac0a48ec70e2201a44b7807901e639a2034c31b1b6a33dc0b08c8906fe003400b82731a7624f4021860d068a05dc59883df0f4e20cc36086ab02da30b408781490e7a3c741478d6906aa370c0fa8f3f00ce1ea438389df04b612a4734889101e63ef2021c2731a76010c1ef87a710661b0435489ef24c2288a021c345158636d40218b3102e205946168c89108607a479f875900d226c480486a91efa44e40db8d0680d309cc69d806913de096c51140699b6a2cc40b88c2d02ca322442187371e3e043c1398d3b15861aa402490b1178a3d2402640498cca42040db8f7c808708446da82731a76152403a8065007e03c40128181191204b40f4804304f60d548b38dc31b3e023c17b804900d2272451186650d52214c89c866b08ea0532034c23b04b627bc3549049165e20dc3ba868f102241a2024c9b120123cec354866b10a5010e03a93651ad226c428186a90e0900961a2835b06ae35a490f8dc2802f0034139831b0d8a20ec3d68017127a07641ef80250c9236d45618ddf06fe05d40b4817d068a30b46448b31108603c439b8f3f1d8e3d6c3ac871100863e3c33293651392459c12b8ffb1b3d009618d80251b6a36c42b18650804b183400686c510761eb400b893d07be20dc383831b06fe0d1401286511586377c0ba816902fa30b46448b31108603c439b873d1e7e3b1c38c8f1d0eb21c44147934f1ad2010c42d8bc5009219fc6ed8669098a42aa024c3f908d618c46e9404398ca2b3c0db85b50e8500960ec83b10ac641547a48cb7085e14cc0ad8fa2802f09cc18d8a530ac634da006c31b04e61dec5298b59216a3bfc006802506362aec0218049002e1d8c4c040178b56118455d8763140a225444c8016809327343b38970808727d418d8d2b06fe0d14230860d00862664502876500921dac40e8f2f05521a0438580f327024afc6234043937215a469b85ab068a118430680430b1615643f48f1d0092109c50c40498eca08d43b588e70545010e2d580490eca08d43b582a9011e01940214049a4b6249a021c76506da08d43b587a5103a0be415483df07b239a407981eb09ba3ca2012c2730ef60c6c529800d0b56118485a8eff13e226cc47d88f714ea005c552925b12bd005e55d86e71cee3a147f390f30f5a1dc43c182f709ba13fc1ef82a905a6343c0f5879f013a0532006c31b04e61dec5298461157642d477f80250dce003400b87ad0ee21e0c3c689f1144a26cc55683df05520b4c1a182150a61009692d8a42802f0c6c139877b157642d477f86e710563afc3b1800d0f5a1dc43c187071302273450f83df05520b4c73482151821003e3248fd2801b26645028d8914e90026049809722de01f444140078012005c0038ce91add001e0048461000e305c0128b17007a005c0078d7302de031c6ba40098012339c0248d75001a01a4312400d809235d4021800d1ade009458b800919ce02842398fbf1aed01a60248d75002e010c7658021004a2c5c0048ce700d22e045d78d5f07ea0dcc8514069801e35cc270801700863b2c019800d1ade10040048ce70e161ebc25986270ade32ec0fd81a5045a3fba024c00f1ae600346b78025162e11c49c08d0b0e161c342d587af010a215c7e18d78808700346b78025162e005c0078d7309da13e46ba8d7908e24e046858a7f0e1616446dc400d804a2c5c00b840908fe3b2c6ba84d509f235e40068d7708ea16bc021400d802e102476591f11e2600246738163002e13e46bc847f1aea13543068c75009200346af4049804a2c5c0798d7d001e35cc0488d5d05f246fc3fd9322801b35f400b84f91af231d40fb8025162e001c60b803d00ca002467380491ada0bfc7e8800d058a221c5d7404981ca41f2012c017071a0094003853a804b00240bc8ce6802f009400b8d710012339c0078d73000e305c0248d7502be2c5c813803d01e6171a024c0250012339c00b800f1ae635c42018007182e057c58b8163007a35dc3ed846d175e1b0c26487b302b900960048ce71ae2001c0128d770a7a35e40248d751dee3a32024cd71004a35dc00b800919ce057c58b846d001e35cc0038c17007a03cc03d870b0f5e072a021c007182e00f407986fe804b00246738163002f35c40048ce718ea005c012854102f235da012c00f1ae635c420184df0092003c6b98d7118ea009485784610806137c00b8007182e043c0358091014228745a89383068a32ec6b68ff31a4e011c25887d10df608ec7b78d5c804b003c6b9840309be305200bcc751ae2003c6b98007182e2c5c01e80250086005c8574043800e305c63a810f001e35cc6b8840309be118481380431af20a2c024c7c90e6d010e0048ea719cd00960128b1718ea35c40048ce70a8635e402184611d4e409a021c007182e00f40078d731ae2100c26f80431aea03cc095807a808735c40048ce7001e35cc746856f0992302c5d78d390fa100960038c17162e31d4087800f1ae635c426f800919ce35bc8d2816b004a35e42a082011aee1714021908d1ae9010e007836a804b012482880178f821f14763871501be4b42004c01702e62ebc012800900ca2c0a004c009002e35d42d980f5001e35cc27081ed0122) (q (ReplayFast.packedGroup 6 0x1e42015c031005632da0e3c5e90a6906f635a8f028377362433185ad1fc506e63528fc88357230487841a78bc23a8c131918a8327097c524419194f60f620c4cee7106646b419e4185897a028c8724183964e42943698ff082fb202413188ea82e7265c8378a7e82df1adc76f416b8c7e3b7a031c0631b3100961d6802482971c840a54169874e0e120b1c5f119250586018886c800719c4001415d8dbe40da0abc17d22ad054e33282ce829b17b432941498dda05120a3cbe300090516885856b1cea40b42ec8865093e3aa4689801d189d04fe18d8db2827b18fc56d863f25ee0c42098c66513b904be353883504b63502095caef0349048e05a813d03c1047e1d28c58823b09cc69d41178c7e045621b906c82271abc30940f58d8220c441b877d01e71c1c078ce6306462fca077c27b111903ae29090ef23561c940e690e681d303a4333826905a61a9c0758343036a06ec93540eb8f1a1e1c37387a5037103a613486670d4e1dfc3c187811dce1ea41a1833d07be1a2c0db86e681bf461c51340c7885e143c8c6855b09a614848dd81d31d65031668e8f8d021241fc46791408183096c7bb91f8817b04b49d740bb98621b4c62940b984aa3ed2050cb210da62cc204fc2630552223c3b5409d953a3de2042c7871d4501fe299853b0d3e148c4388bbc80fb18fc466407b8dce43cc3d684ff07be0844816407981060a22038d2d71ffd01ae96a860680d30dfc624406787924372032cfad136a27cc12d8a2680974a4467740499466151a023d36b086e4e7473f40438afe39c2020c5131e0100fe3558c230d7e13fc2578ee2807b0eb405a8a3710e500ee35487fd0c29009605782ec802f198c239847524bd005635382d680271994353825b1fce0c8c73b400d8cc6098c3b3868b2405002e2418f12800b0c6c1398017004a003400593771a560dfc1a28a5308c234ec5ac866320e6004c2ff8d2f1cf222dc92f880f0906126435584dd0ee234c45858979089e03cc15187c30f8a0bf478e87150009004e9bb86630026178c73d85fb0d56203c3b8878312f20a8c11e8e62802734ac1bf83451a76198c00a86850d5617ec40788090ee220749ca8681002600ea00acd2b06fe0d1469d86630d82214c89c8837002a004c3b7803b855225e2012c273001a002c331801720e600941bf93891396294c92d8427122627142c584e2804b09cc00b831b1a55005e7d6800a802b1b0441888091a5634ec2ff8e7b06fe178c1a28013161605f424881651a6e34c42a08c708027183426e80f318de4e04698870b0c523cbc5b68d2480170034139831b002e009432486510c1a002c00a837f068a004c66f816d02c205dc6078c71161600ec355854d0a821b04698883b09061eb41ef906514e100ee087803d08c22874763871100f602e405e8d0f210612246984013801a0094328800b00250056139831b1a56004e49e83df0f4a1e9c3c388330d821a1c3558f49025a0cfc509400b804a194423086490c1a005c00682730636010c023803f06fe002c585803b1d321c2c38687bb1e5e1ecc0098c7106b6056c1ab8d25181e34b417d8291002a41d46978493090634d44168d308027118474c870d0f661c2c130905b27c2004c6988483084634ba01dc041007a34bc60784930906056c69a8d310e8e31c2005c93d001609744b7826712fd002e00585492201002e00580f501e2085c595850f0185002e230803f02b61834005803b00922bb45998b270c464f842a08b150e7a1cfc11c8f1d0f8a2b6414840498c1a3a64253870b04c201243118dd527c2322a024cc7327c2358a01dc60d0c4218a459984a71ad5002e230803f02b618340058aed03d23ecc59381e900ce084423084890c5211545958b150b6e137417e80c300763d2c84e8b29123a2bea005c15b08c2183474c84a70e161c3438782610f66002c02580490c5210946b0404b89ce4f846378c7c80933a6438687b30e1609846e28c7f204a416a005c2610c1a1184253806502b6152424984830092358c6e68c7f06aa07a45c6905b1e62002c7de404984c21eec334860d266e4f8464080990816285c5de403f842218342a482731a56061c0c48b21007e03c474c84a70e16001c3dd86230c5236dc6d5907b09ce112c99b853d18de0ff46d68db31b52026409d88650a5e2e9a023c2110a9209cc1a286ad06fe1b046958189164220dc41d893d025a019401f80f11d321c1c3d687170e1e0f644e4889103d619944298fbd1cd1010e012865108c2192430682730636126424f8491008634ac6d48daf1b56012c20b4043804a194424c80170a923952012c017001a09cc18d8d3b1b6a2b0c49e837f068a010c023802500d232240358171009230b2035c2731b6a01a46448d3b04ba2cc49b28351052a03c41a2854900d601ec38582611e66331c04a8cb680d71ae4230847508da376c64f8dd280d30d6c0b2936480930974108860d0a923bfc09f810f1086060439b873d00ea3c7c78e806900d61b04024883713921dbc12b8705054e0bec148406b8c1a1aac035866513bd01ae3738e8521e620843b884dd01ea39741534025868a2b0c6da82731a7615244b7897f2012099c0128b3102e205946168c89021e210c39b8f1f13421aac7be8069836e04c2012c211068a36d403a80f1004a01e40c08c890e1604b40f48261171a) (ReplayFast.packedGroup 6 0x268c22989e0811f1adc924408d9fc2203a045c4ef226d022625e8f390336148405f904f13b501be096803c80c74e5c47a40418bda07c201dc063007620c40ca403b80760654031403b913a1e4c3be808b011e2f2c01d804102a621f2020c03b0f2601bc12a80411f6a03ea020c03b00de1e4c5e5804080df1e4c5e580630fde1e1c404808d01220d0c19e812d0d1e1a44343884501f617f473d841b0dca03ac2bc88ae8083098c431403b825600ec020843704e501063c3803b04aa0d0c096833d0d2204ac3be808b011e43bc020806f059621fa037c7ef0efa0234048808b011e15e4372858b05a22162020c5390a4a1a6c29d8e6101ce0f5c04483a7238a09cc023806f00321d7c2b880411ba101be02b80b1026e041c255849b1ed5010602a83a701ce0f5c03186bd011215c41e480410de5018682080bf1f49015625b83610cb100ee0958787011200ec00f843904fe39f402a84bd00de0e9c47c813702f20182037c7ef0efa0234048808b011e01ba02ac787087239f43f7877d011a0244045808f017e134402a90ef00df02dc58c887f00de216205bc08d0122237442e806f8b1615e201dc0890f0e070c01d80350066148c948874b097617cc214841907aa132c317848717a900ee0448787038604ac3be874d1012022c04781e10d1e00ec160806f0696006420d80b700020cec2fe81c0816f022401d82c100320d2c450808d012207342638bf9067632e2037c03b01120b045de403b864e1a3c044823d016e01bc5bd811b0e0600dc7bc803b04c902de044808d0122023c65f865f02361c0a037c089096e131c13f8265007600dc09a811b016e3c64068806e84cb0a7c031423d864e1a3c0318089069608f413284c7003200ec14fc64711510996048808f1a520cec610423d8116023c5d4833b000100ee0318089006245342fa899f0ebe09ec48086690075078609580e700c61e1c1eb86bd067e04b41a58004839b02241608037098e078415f838f072a066409083ef039a324411e8695226508f606986750cb107860468091199606642218dac839b039c03180890c8e21742ed90c111d1070e34f8325067e04b4730850111ad04ae073883b0f5a1e1c04482bb1fbe3b741d287b901ce070c15d825506860cf4096832521d6431c10283b107b60844886812a8387142c12a81cd068507060a9888081cf018c07381958d82018c35588d881f722445e588b081cf22ec0738063051223fc07d80891d7a3ed207dc063051203ec440887b0bce3de4418878704aa405c43c40fb8cca20c43be90ec81cf22ec44e88310f262f2c04188b280c70a9c45d806301f62212031c87500c6095412d825f1f6a2242031c063113a1a9c045808f02a61e043d483df0efe3b9c1a383430d1606dc073406380c6218207dc90503c223c4376806310c20654471858b011a024404588d90a3615e40e087f504221d4c0e1812d01f507860318861054e065404680910116238c45d82150382146c46c41d18d4a32a20cac7b9120a018c0e840fb95c6157c9678f750992130c2ec8bed1735039e045808f01f5018e48282a705ae23c403180e711c62c7c045808f0b12221444e86a701f7199428a40e781ce022413240e780c6022c047888511660b3c44e406f8112039c046808f16f603ec65e4063941202d4031806f0122022c11e8bdc80c7018c04580b5011e01bc5db8a090479018e0378a09016a022c32a80630d6e1ad448093271cce08f4178406380c628240ca81e122521e8432b41e180de282405a808d011608f45ce419580c6195405a83ad032a0784096829e832b0eb43a58ff9016a02240fd819503c600dc02d81de847b2364478859111c501be504859e80c702d4031808d0116023c0cb82bb1729018e05a83ad00c631ec0f0808d011605b45cb4063816a018c1ca91a905f24a2a031c92d00c60afc8d483071909018e0cc80b5075a471403790a9137e02c402e806280df02240cc843300de130c11e8fec80df022403784ce85f3022c047837b17690a7e459829f11390bde0a6827885e32ecc5f4861117b10b5e16b8e3685c7084494385dc85af1bb476d42cf97961e5c3c08152854f0a3c482429f8f2a2f2a147c56503e50a3679e852124da12f440590e521ce067c68d428b8516131c3cc850c85170aec3448f411b961972140c5f704eb1af4002425984b24ddc92d8cf91442283c36088370e0e486a12cc25926ee24a2133c41b01d509961d38521210e0674146861d11ad097646b874e84b3199c9bb825d04be09647b3841b04b22884132897b0dba31744bc42658a4243f42a486c5107220147dc425da6ee199c27182598b1a288212bc3c31919093633289c883b30764510424b816a3dac854423d82123daa11dcfa905e108e601b88d726e908de8838276846b2c6c2db8b00843b1b9c75d878d06520d0c4c9825b13a9086e2f0824a80a714ec0298c4c83a7074c4ae42178b62274a101c203207108362419038841714847e7420986122bcc174420389f241143218eb483f3456c80d41f793ee27fa0f7d1cf03dd07d61c58f1316a907ce1be86ef0dae1a5c9b381f30dde1b5c34a86990d2e1b6c2178e9e83e71bbc57e41ef9cce196a0f4c45b08ba00d414f41e78d2e4d9a0f2cf7d0baa317a0ecc79114bd074e2c8895483a3159422441cd825a21120e5d30f035e))))) (q (q (q (ReplayFast.packedGroup 6 0x10ec136855f1f81044e27f8b6a822317947bc81111e220b140c141118bca3de40b388370e0e044402b818325c6199494341118bca059c5108f7910661a8c5c5939d030633b433282430222044c60988288313062476785e51ef2059c41986a3032a066c0418f23105219944e7419b8bca3de40ca818926962a7a0cac6b9173d06262f28f79273a062421d939b05ba33b20c4ca11144217947bc86b902ce20c43518b9f010605e47918665100e16245ba8a0a830717947bc86b91442060c0bcc9c3007e05e20c1d39d0bca3af47bc4179973e27120b3c6c10d5628540b389e302f22a5c331936f134905e636086ab11b61b142a48f4482cf1b0435586c50a924ddc54b81191e99057e4ee91f9133904ae4c9899104b2259a08cc25503121dfc40f80f08227154492941118d060c54429410f84c6267207dc439114103b60ba83908193162c7b08eeb031a1f2c86240bd9b12098c91c40b995ce0822052cbfd085a14d2045c22b18f502161428d6280ef28c46e9403d807a1c2460d4075862e398a00bc9a9010a279c01d8aab002e2a0c7488aa70cc6286c03b81f314de01d45228ea31ef61e2c1d883b30e0e296c884867a810b00ec555807703e629bc0428aa3002e2a0c7488aa7143601d452283270ff209a480d91d9155222fc3c58787076206f452d87810f4a1ba473183df055608541cc926712a9021601d8aab002e2a0c2b38aa900762aac00b8a831d222a9c50d8075148a0c9c44d89a880ef00ec555801724d101d650d803b1556005c5418075155201dc55385e1135202f43b4407780762aac00b8e91150501d600b8a8300762b2c555403b9436005c541803b00c704b47a4403b80c60d0c3c6883b0075018e031924b13cd018e0318aa7002e2a0c47284350bd62ff477d403ba2be1b0200bc017135201d455586c5106220ec3c387ad00762a9c03b8a451436098c7b8876514b6279c19780791e2a29ba03bc03b154e26a403a8aab002e1b140528830807701d455580170d8a20c43c3803b1f6a095480b8a1a807701d455580851e5601d455580170d8a20c43c38a1b04aa3dc452d8085155229140418a6f007626a403a8aab002e1b1441b876f05460a0c154807710621e1c7b886a9105e1f7c40888df15c2375c382868f0d2207ac1dd879d151e032408984e91df10216522860d011602147da408b94de286c4d480751556005c362883b0f5a20dc3b788310f0e0f7c1ec81eb01720a8c7b8823f05f60eec1fd8290810b095403a8aab002e1b14418878714363dc40418a5a80eb159403a89a903e629bc0428a4501da1bb403e8aa71436022c13188bf219a296a076c1f314de02145228075002e1184551850507c225540768a1b01f6377c31f86cf154e3a0c04540fb80ea2a8c28289a903e629bc00b84611f1a347481185a51592395c72c81bb0c7e2a9a076cdb120463822042c1f3002e118473a837b1b622a8c8118b5a80eb005c2308aa900ea29141bd8a8f088e15949488cc880eb26a403a8aa71552286c04288130c2e2a3a050c0a1165903061d38e3680eb26a4554801700ea2a8c376856b1cea07cc52282850bce0a6c6b380071d864b5c6044075818203b455489e70a0a1994340881f0f8e16ac00b8461151e111c23b847b083601d482380fb17be060a076c0c10a0a2aa42308a8f088e411c07d856503e603b207dc0171c8e1b4c6fd40ed94de16ac00b8461204610ac4aa9095042a33d2060ca8f0a0a2aa423084470b7a392c2f3906d0986132441187aa802f005c555854f151d02960428a1a802f26a40528aa7002e286a052c9a90a9207cc53780a5148a1184547854b15461bb403e8aa9050a111c7798a5b0536411c866831b1ac5029673a8aa30a962a3a00bc263002e027a045ca1b068a022c2b2832707ae17dc4f3826913520c6c13980c1002e34da045c6471555018e331936f1351013e3328045842a018a01ccd97058e34aa00dc01b020236d200dc03b009a2f3404393c5009e37e4619801b1c2a00e470084e502321c6c3ac808b1c22059c0bc8c9918da33fc022810f0a8603b460c82190f7e36d416283d705e60c62045c3ff08ca0c3c37b8c9902be33fa01cc01b1c2a021c027801d278a013404580391bf230cc7088bcd014a057c64c93130e6e1f3c78f854519a207ec0d28eb70ade381c20084e1096502966198e11179a33fc0f685b104f9022e043804f18664f14010804d02f2011407d8eca8073021c010808b1d95006e02693c5010e0074010804f0072006c9038e1102f236640ed91c5040e3c342be84d0807330cc6fc8bcd035a01140d9817902be08046688e11193206945ff856f1c0e40e470084650a823dfa00dc0870042029400d8ecb1c01006e04393c51bf200e400e801b003e01345e683ff025633fc076811119a2081c0d28bff0ade381c26f86b3096504460268bcd010e007c00d804f186604ac67f811108f104ae0bc8cb6814b13e42778e0102563832045c087009e4f14026808b03b605e429d408b835a0394043804f18664f146fc8039003601345e680fb1c0204ac706808b1c2a046438d885b014a33fc1628db504560c6208ccf531e7e2dfc708816702323262095d3c51bf2021c0278c33009a2f34231859481f713546fc8bcd09e613b47038e0d08020fb460f40e7847640aa05bc933121e114c48c4091947e) (ReplayFast.packedGroup 6 0x30bc3608831106e1c1c3be8ebd259e03c40ca4183838e0954023819f086e4e740e28017185e1b0441888370e0e1fbc3c38ebd03961b943328183025a4b3c0ca4183802e09541a181830a36270a0e5c77d0d460784078891a81db27a4276921280c310dc0068ee31d6e03b2023c19f086e10ac0e386bd001a08040308935008e0dfc8c88d19098a2daa023c19f038e2f8c21b939d1cfe0154023842b001a018432083910a2e1314068811307560c6c7f8800c838f067c4268f0f15b5067e32380ea80b304e42af88551ce608b47298efd22e21a6c26380590992077432f89570bae0b042bd40eb81d629dc075819f04e906ae01d8a4a833f292c61786c110761eb41ec80eb07624f948638a270d3e0cd419b871705162d5a0c9c55f0de244b496740eb851203ac0c98a4b00ca271a075d3a30512064c006819f0aa2292c4b086ad064e16347368b2f106220e43f78805152e06ac0758016833f3b3c1448aae83270a24513414b8b3a067c84440af829602ba0c8c391001905be322860482d702a428640ef84c603ba037c25500dd00f601e838882bf199c8ce415382a60012034c437273a1af42af8fb5022a32dc21892910bce0b0481a864f126a0034088806882a732dc018801f25220d3c15b823927a6071a09ec5d1074a0aec28682d522823ffa098c263111d03ce32484a2818f031c72640eb8a4243942c78f0880770d1401d802714ed03a62fa803105820cd40f581f11f05036e2fa8031003e3fe43af83ae80771ab48ca8345004e289c01d89610d5a1e1c3c9901704aa0b549f28a61039608c201dc345004e258435689f30d461994360913910a620c427f86690efa078401d84bd0cba133c155809b02a503062f680030e96384c32d40af86124dea04ec46f0019022627d902880270ad496b82ec801b00345458089013a04f404e8a0f0112267400986ed01b62a2451c855d03e629ac7bd8c67018243344a380e913b90226044801317a60272044c00d151602741bc899d141e004c3768089151229ac13180af0da6198c44787a5103a0b8c1ef40af813a05bc0094089813a004c35b816a8027283c0068013013a03cc1478a68802703cc0988a8901d602bc06d86630026057c009899d01e602bc0988a8901b636242c68089127d004e04e899d02622a2400980db0dde0f9c7408d89051a08220afcc1d14cd04c604e8131002503ce0068a8b0026027407981318c7e045e2b2808e81e703ac4ce80af01b62a24077c663111e36243d2881d24f61a02075c09d04aa3dcc07940af813a003454280af022e2a22057c99d013a004c5108663001a2a1435b8263111e1dac40e82a301de19ea01ec12d0079004e04e828f002629aa022c19107bd004e5078a39064e2a1c009809d01b601144a380af01d6427c2c4810f9412005a075ca0f01d603ce0878a8881d7004c08b809c815f198c0f68130808b28e419386a711920f5c04e80db042a013c4ee80450cc62a247b9859904aa19e43c440139516003600680af01b603cc544801314d6057c075832f1e2a06460dc87a481d726745078a55065203cc54480db1792230c20d878d14fe1a4c28d80eb002d057e507899d14721ac40098a6b01e62a240068ea30f161e14408878f10964d6c3f68669203a2952079c00d013a15947a84013801a3cf404e400d801a277405780db133a004c507400d815e036c544899d043627040578a89001a2672057c0f3013a1bbc0f98e81128e163405740f381e6057c00b858b0b12251c4d38a8682bf283c04e815f0dda433452a85210aba43f49b3841b15122f244ce415f813a2a1c290858d24ca251a079c21914d603cc52a832f13ba283c4ce819317e619a412d86e503222a2407888c70efe0aac3b6815f0599064e12d881f104a1db43d683d902bf0ec40c940f393ba283c3728329133a057c12d8f5f0f1603cc5444219843228e2079c78101e508664ce8a0f08a62772104ce950b1a250a0c9c09d04120a8a0c8caf7101e1e348fc8325013a06440c983b1041309ec4bb40af8aba2a1a054c0a9015e27f419783c921d6400c0cc8702813b02746354113827225f204eca8d013a059c41b870710621df47da825501e1027604e8a8d0bce044c327936a813b28e454685e7013a283a103d39d0b3108063278046808b1a9c06d804483db10ac54440f593f228a407a89bb050a25920c4c5e70d7a3cac3278188812f025c04c865e83d70cd4316403980722ee20f0c6dd2631074e00d8fd6839b044432740159482005450a41c185322a641a68e30837b074c4a741bb9066059a036c3270d5a271c12a806d069506ce36e906a835b0e9c2b841a59c5e16c4684419b8cca096c5c740ed81da0dba0c4c06b1f49060e12a86e50686347c2578665138a15e4489818d13790466331824c8223044408985e50231044e08985e50d720cbc3508189163a060c5fe41899b46044c2f286b9065e3de421b811101060954680816710621e1c35e8189067a0d0c343812d259e24540cac9dd13da4acc7844189a38a051c379418384da318a08cc1191ef1044e0c1939d0bca3de413682550222059c418878717fa179435c843d02261a820c1c1110bca3de40b388310f0e09547b8811913ad044e34f8325233e14e2088cda30bca3de40b388370e0e06240888437126a060c18d8a0f139e044c73441838bca)) (q (ReplayFast.packedGroup 6 0x2da09fc6a303662882097c6951115046635181671062198c08c412b8d46059c418883301e620dc3838037016603d408cc01703c224a207ac4bd1742133c34d84ff26e6482a079c4b9002e06cc948855f144102b600e84bd178e052c88a80ad122d037e0b388311012032415d83a5065e45047c8839f0f72436c7ef8f631ce2007464880110bbe30a456e40dd940224a42c68f2081930a0414483771f5a17dc35e82731a8e001c32840c78b02005a05cd0d3002d01b6290917921de3984280841b11da01b42fc40b78d464b8440340919f2a437c174407f80de0b248f0406f8dca355c3a88d8280db177c68040678872369a031c36f094a0032028c4571a5d00fe0e6811480773dc40378790804f0804003c007004e15848d78697275e1bb49229102800f009c21791b7000d003e1e681c1132e3b0452685911b29001e013856103e646bc34b8519275e2c14748800f085e00ec36b881725f61ba403f8063002e1b740968c9d000e014468a905d0d4e21042f08f550dfa098c4c4400780c6167c00b803f00ce001c6a280b900c9019e1e6859f00ce4af46f64067879a37b46a2826327c9018e00b86dd121a16244908951121616fc4ac403f84aa0f3436e803f1bda3f14743403f95ce001e1e68ded199e001c65992bd031a07da01dc0270ac22c148d78697085e00ec36a86e925f601fc21780270ac246bc01d92fb055e4ebc0b884ad0a463f4c0ad816d03e62c142cf800f079a32741078b8311c100ee01393af02e2056c0b6856103e62c142cf91af025a3a44007842f08c2190c36792fb1e861bac157848900760b1486683cd193a019c10788e1056600fc031917305ce0b845e140638d3607bc8ea403f879a2da45a58af91aaa2d7201dc0270ac207cc8d7869b1d22003c13983af03de4532013cf49025a009c01d800f012202dc01f8a2d14762cba01fc0b7001e009c0488647085e496c7a4813b018e0504257803b0ac614cc28c812d1e72005c2c4803f00c615d43f88ee7145d00fe0488f39002e162405b8f49018e04b436e800f00da00fc4e8812f130902de0488f49004e288479c925b12421a8c217813b018e050425785630a661a6c34b8519002e014411981190cca05e47bc40919456024479c925b004e254c2178f490276031c0a084af0ac614cc28c812d002e19cc05b8cfb0ae902de0138f3920b10246217925b1e9204ec0638141095e00ec2b185330d36146409680271e72005c0078da31ef22ae40488255016e0d0c3c28eeb0192399452f40c7885e4bec1578027001e3ce421785eb1e92158c299869b0a3204b492d82b90cbe12bc0318eff002e031c4a987490465031e00b864712a2292c2ba87f11dce037a013d25b085e156c726850f032a009c2f580c6804f10bc01d850f0ab6496c2d5800f08c237841e680f306fe18343938de91bca37ac01385590fc61f9c3dd871106ba4e046f38b35092237ba013c0270355018e82c86471a2900ee92d8f39085e00ec2ad8e4d018e46342208f370a4a037201dcf39085e4bec01d83a3085e158c03f403b9e7200ec82c859f252a003c1bf813e807710bc79c800f0c8e04ac86690c90076368c13f829b06fe457412a8007106203d43c38063068500ee01d89511a2a24c45238a3d146a0854401412b8dd210bc97d80e9055d022633181e080cf005c68a8051037a41743b982630b16198c6d28994801f10bc2b192091b7a3d2409985332522005c096813b0a321a5c34d869f012e0f540078dc7099612bc25b80671f4e195416082b904923364380895b1e862ddc0028eff06ee063c8f181510256050c804879103b248a41194067801e371c7a4813b0ac64a4421785330266482480080670e02325404484ac80cf3d24099813b085e003c6e385630a661a6c04b86970d3e0f549488dbd069e019c7a1817102b20a4c56341519216254c4908a5912a1019e056869b012e1a7c34b8b83126e267c14a83c502a20b9c563837506f605b4978909d0de5003e7a48133085e158c299869b012e04ec34b869f07aa4824288800f23761314602400f8a1e3d24099842f0ac614cc34d809702761a5c34f83d50a3204b49488dbd2412134425781cb04aa0904033826f069e003c0a88ac706f605bc37289531242470c4a8416f9dfe005c0a181d9068648a42ba82330cc61fc40dd8ab68287005c3c2878d1dd620ec2ba816720b1003e7a481330396158c948842f0a661a6c04b806704de04ec34b869f07aa090c800824109a214445d2868d062625dc662800e80cf3d24099813b085e158c299869b012e1a5c34f83d504864004120850f0a1214446de920904e605bc6d190670306079473880670de6050a0f2c0e11961072e2178f490266158c299869b012e04ec34b869f07aa33640e582bd05720924470831d02a200141bd8ac683970f54893899f052506569488133177a03747e5418386ee095c1fb400fa52210bc00740698f72005a017c035005e2fda023c047038e09540cf8437038a005c36e8c2f0d8220c441987870306065403492cf1c820792034c437038a005c9ce8ebd04aa1a8c096881901d20e8c0d9834300d106560c1819f0d7a04549ce8c2f0d8220c43c381c71d7a42fc3278601008e09540ca812d236a20641a1875f01d2187c1d1866502f201a60348a20832b1b940e38255008e067c21b939d038a) (q (ReplayFast.packedGroup 6 0x320e2c46d001906f6238800c837711cc00641b98a0a00320d9c465001906ae23a800c8353111c00641a18a9600320cfc56f0351005e2c18016833b161400b41958b0e005a0c7c4bd002d062625f8016830b130400b41838b36005a0bcc19d002d05be293801682d714a400b4067800e019a0a9c211042d02a69ce8ebc8127024c0544049a0aa0122017c021005d02be057829a82871024106414196d6003204bc0970ebd04c69d984f680eb4efc1e040418082050a034c26906da19a49bd82ab1cc601d47cb877e808304c437c806920aa157c09f82c1066a01040a08152827f157c65b412f9a622e445df4069827e04bc03481310a42112487284bd0b820942097c12f0192162c00b82131782222a034c14300d203220a1c13f129204c20a0c437038a04fe00b858b019104c609f86e3026104fe098813f0a4245e43dc90e70426068442f413f802604c4372813f0286050413182670e51059e7168541194505866dd8cc10ae63702092c1f50019037675c823681673f4c06e4019874a03a404c80b3098e00dc00c811b0249056686a801680ff085403f401380262ada0a8c013043900260098008829b004c55c414b80261dea0a1c01313590506009914e827f004c49d413d80260bd2098c01312a504be00989068257004c2aa4119802626e2089c01313d5044600989f481eb004c53240f380262a6a075c0131565039e0098a4e81bf004c51540c98026258a058c01313c101ae00989cc8097004c4c34047872a3bc201fd299002d00ee29080168027011c01f842b0096457441887930f0e011c035803f0026298401d8a2680d7001c01f83a7009601ac0cf80832772032415d816b015245045778fed002241fc058814c819301ac0cf808304e901ae01f83a700961af42f383e901d606243278ba3118e01ac1898b5e807f001c02586bd0c9e0454064803f008e3b3c009804b152a1af4003800d0c9a2f5406f80e7129a2a44784858f21b23452073c013088e2ad206fc3771c0100fe0b388310f0e037c01f804b00261af455a896114c229dc54b8791025a001c730800d0c9a116c2a784471c0239440bd9321042a345a06fc0c902ce20ec3d68013008e27f41d883d914ed02260268e9d01cd00fe009803f144d011e06f804b22ba20c43c3804b0112004c35e8007008e193c041811501ea289c1948a6081bf012c35e80ad000902462f6809701a2038415f89368097012c06f8090809704442f6809701e60cc4199869f0abe012a088c0030bda025c079833306621a7c35c80df00261af40038651009606142cf8d151c2a0d440ba8e6123e903d600989f323f2289a079c00701e6059c41b87070d72037c00986bd000a194404186350cd22fcc4f940f38bda1ae435080df0d7a415407980031d9e14940038651082a058c31983d501f602cc49184d11d861954175805b259d03ce82a85ed0d721a8428c816710621fbc06f80130d7a000c0798525000e340420a801701ea254408883d501f6044c059927709a1044e06f80131a290446328816281eb0eb405a811281e717b404b80d101c20ad449b40df8222037a075cf110c15037e6d1804681bb101400640c9800e011a01fc007007e011a056c007019102260568089007f001c35e803e8193193c08a40698b1601a2056c983000e071c12a89c713110246009800701d5022600989b480e30ba403882ee80f34474648406da1de005a033c371074a21cc15b88f900ce42a425581090495019e21480668027004c3238167106203242fb806d04aa18ec8cd812d08362bbc048808901920e9419780790576450410288891ec502262fb80c9002601b40b3883104aa466c20d809115de18ec0968c0d011102460a091ab016609da044c01702ce20c4009806d04aa1e1c7b880dc80334bec00c406d8192024409e85f70192024405b80ad0c8e059c41888090112398406f880b0a420074648812f0cc601b206fc013015a059c4188787002e1b7406e8f7104c644bc0dc40dd8026059c41886a30cc604c40f089088113004c056816710621e1c351812d026618ec3c8880b04c624240448016815b03240ef8091800e1af42fb86510192004c3238167106e1c1c048800d058a0ddc6a3801b04c6165c16c86630d023f7c15884ff224a074a048c0070d7a17dc328864706ee36d2009c64702ce20cc06485f701ba004c0488663016e037c09f8017028202b409585ed0a52276a05bcc03225502b609780c9028212f433181671062202406f812b0a524de403640918026191c06485f70cc602441d280f318060b6c056856d016d03ce06e80c901220e9400986630c8e059c41886a3225602b47fc82b9066217d412981410cd2267c13d8017077a078449240ad8d46059c419866301e60324095801d0666046429480ad097a439c8728c91056a4284435812f18961972048c663002603743238167106e1c1c06485f7231e037c05b80f50166050413b809082830ae42b640918192059c41b87070bee463c06f80f5016612f425c866302562f1c0b080ad21ce4e7c6488091056a401c8508a03194903d62fb80c9231e198c07a803115de3594056401381ba059c4188809019217dc1d680b503be198c12a83d10bfe177c20d80132152222483f805b1f55037606e93a3019103760648ecf144201e40b380dd106102de0b38831153e) (ReplayFast.packedGroup 6 0x14cc01d86dd0b160112046c0830cc6281c04685f8814f130c0e9409b925e000a049c1bd0bfd004e0dc801281230734203408b8312031a041c28f000501e605a8afe80eb38e42b98cd680db01b403a8b450376387a03ac1b303962d22036ce1b1686071470b406b8636058202fc0031a66303c1388bab1a622c2c3ed815b0a6d015e34c8e9e809705c409240419c92395c0e28b64804f000c36a86b50249001601d8195098614ca001c005000602a47da40038006001421b805e800707d4001401383420f82001c04b0dba000c0028007086e009c020801300d643d4383806d109a0c6c49a868109fe0502009c04b00ae004a036c0ad0009015e002843717a201b2009c02700821b74009882a8097012c02b80f480db00143c0870705a639a404d84ff25c5015e02080050222037c73782551ee21e2c3c0870701e20012025c07901bd00fe01d90ce803b3adc0e94005800600fc00283b5003900fe00e89a70009007600e8004804b08ec029401d8082000c00e80df027a07cc08c4019895e16ec0c740098d3e08142f4839e800b0014001c0030df203142f68009003200ec01281d88033000c7678111004a000c00c808300821b740c980df0d4e07d40a8401981be07d402086dd0006064c00c4025a696000a00ccc0100950026767800381e60064003800303be002409e80df01d61a9c0d085890372024c423818b031a07d404580c88033002407a4003818a000c0894009818a009c004800722ee001c2f682bb200609e403a8fdf2236235c00c83eb1245004e35380de801303ac00380090d2a1a5c0138041018a037c0798111034206e40128013109a045401f91070c3e025a012c3411002000c2dc81df022500260fa8025000e4e7460186510011009601380410746046c062800700ae004c0a582730ca22af475f809101d20304001841b052e009481f4057800e009c02083a3023603142f2884d086e00fc0a780a700da00dc36e83dd00ae4b8c41180df015e13fc5f086a70cf9046e062800722ee046c4268437004a24d40548377086e001c0c880c5109a1ae401f814f063a423403681df1bfe37dc0e58b3e80db00ec3d1806c8237001c32880c506ee000c08981df06be3852089c03b031e028c0c781d281bb04943018062818b001c06240d78a4614ca062c64f022a053400985e101be046456a81e50cc6203c3c68f7101ea020c06b40a7822600ec75c4079822204640cd80f480bf063c87485e70cbe0c34304812309a2450c013812880b71c4c0ca4033994a090470140259d6e03b4265401d804a029c19790eb003a143402f811b00b600ca02fc01d1fda0aec1d280a7228214344fe832f21d63e44103802500be0d6468e917d0086037202fc01d1fda0aec1d280a72282147402f8f8b02fd017e00e850d1fda029c19790eb074a0aec7c8802502424cf4019805f018a048a019c32f21d60aec1d291411f2245fc38182f70022010c03c401da2fe047c019801d00620e948bf86eb0bb61bca08fc2bb004a0e940748fdf216d029e012820700930aec8bf83a5023e1a7419b865f00920e740988019019e029c99e818511ad04c619a869f046e1432024c2bb023e1a7432d90030cbe4a3480a804900323e347f6411f8576047c86393d301a24a2c1898fed0cba006625d8018825f063c0ca4123831e132a025d23b0095044e0188335048a090c102933c81cf34d40d58b0a816b2d842b98b64815706ac59c40559b3a2b340e2812e807f42fc4264027807e45fc05a8055032e009c1df80ab1a3102d68e2803f17c61bca04cc7ad0f0602d201fc02500b2037c009809904d200fc1af81df000e09cc3288d5a81af039c0d38118816302c42ec40b5a222398a058c8a7211502660128099028e4d2c04cc03f004a48c4089800700aa06e40c580b101270684774403f82f200fa02ad00d074e07ac049822b03ba186c04c800322fe1aec09a8703006e1d3c2068054813345fc34e88d708520152049d17f024602d4777403f807e026406580d501ae0364011813726962de201fc3a70dd600fc09881eb0126056434f816b07360e7c01b830b044505661d3809303d6005c2e5861b02d200da098c18302b100fe1d386eb024600fc0c48137032a13f488c4123874e0afc1cf839d0d3a4e4201fc093074e07ac091861b1356235c01b839f007e2ba433041238de602d6110822e812705bc0c28194808f0e9c8c18179007606540f5861d030a240a012c3a7016a4d2c0118123032e066409880470726320c01283c701263fb47c5832103c634fc381889300220a1c03c852d11a90096011928b1e9e0092098c3e9074e0aec1cc93630d3e08dc6414123816a215434f80b52696008c1d38ed5056e048a012c025112502d615d80b5238a46a437983e3026106760f88e04826f05e40ce40bf800e45dc03383ad0856080413b8ea1026e0ab405f4201a38a1bbc003917700ce02d41d68335056e08ec1239363040a34747c3928b117a42a4871852f221907de15b8faf26c507d6332811083e736240094193970e04b461f8f750326082a0f8ce0b0ae63332093c0c7032a049c99841ef8a5e14ac13541db8992076a0f6c98b03010796009826301bd078601d853483bf03ac2c880f283b3063c1618195018e00c499841d38076031a006c46300190736234800c8397119c00641c788d6)))) (q (q (ReplayFast.packedGroup 6 0x284001408f811e000a03bc07700050626101800280fb01f40014185810642520a2c145000505ce04181728103020c0404183810625aa0bfc0030106089a0bcc977000505be04181d482d70c440014169810634720b0c0832579057e0418f8c82bb18f400141598106408a0a8c0831969053e0418ec0829b020c4cb414b810642e2039c073000505261128002828f020c659414196de000a09fc08327c904f604193e2826f3b7c0014135a05a000a011c083004504c60419020825f020c9464129a4ca000a093d2010005048e5bb800282433d64001411f9a9e000a08ec08318ed046e041872e8233020c83f41179e0a000a089cee10005044676b8002821f3ab4001410d81060eba07ac6db000503ce36a800281e31b3c00140ef8dda000a075c6cb0005039e364800281bf1b1c00140dd8d6e000a064c6b50005031e04183cc818b020c1e540c181060f4a05fc083140d02f631f80028177190c00140b581060c6a057c6d3000502b636c800281531b5c001409b8da2000a04cc37b00050086041831b04e634d2000c0070006014462b86d30d9e02ec0108099188a07145728f6d009a3a6c0b28c070002033c0698bf10a82078429a8ae30e721494847933d18aa2fec2d8810c8133020c010901f1a3a30aa010cc2b0006020c61e8c57017606ec57281b3188a20fc0108d1d1d950236748800280d3020c5364051800e000c2b280030106014435a863d0dae1ba4034804d01120c04041831b1b5d0226044827280d3020c00180510d6a1b5c7568e09167606ec0e28df31bf600ac00e901f02863adc0ce80e3267a499409c81c9044e3662028ce0900d202340288b3a811b02340808dae811b01a4818808680d337ec70481c5167606cc7068df3213236ba028c1bb1e2637ca017c1e70135004e0018049008e1ad40098edf007a0d7c028802f0aca01a40d085911cbd01a600180830d6a3b7c01e8a6d01de4db454b40518006020c35a8edf004602fc0418003063649948db81ef00ca0472009c04f0106000c31f801300ca09cc18d80691a561b3c8e2808d00de2c2c0e281bb00a234c2046c0031a5601340eb817102ae2eac66f8a79181e40b40da895c8027000c023863f00920e9403f803d0b12004c86686cf24ca46dc09c82290a4a4f140fe4013805e36240418a77152e004c4b0407f9c6e000a024c083011a01fc04c80a9074a001c01d804f1942078409980490006045c4a0864a815300ec046804f03c204cc0c7805a805f00bc494409f849e1e8c17540998006159401d936680ff000c01d807f0aca4d9a00ed03b003901fe00380030076013c29981e100ca09cc03f81d7278a05c4747814919c2350c01e8ae902a5024e6ac8b13038a354203fc18f010609cc032804f007614cc0e9903b063601a458581c51a6101be041827300ca0c6c0738068809f15940014047809e244403786dd008e33ca037c003009e24440878045800e000c0278911236e15944d28045135e16441af8589003225cc4c181a11c1e0dec4c4832702be10dc4da404f8106000c00c897313061a9c4cd8045135e1594037812d03c21b74027406f8106266c02289af130600644b982150b1a01bc03f91b30dba06fc01d818b025d0066041899b008a26bc0498911042a269443b80030aca001c65b81a10bea0ae400c865e8127000c0228565027202fc528408d821e000a034c08304e6019418d8d3680cf157400140458006001c376856b00ce011403e806909fe39d44c4898304fe095480b878b0e0e39a47a8897280d3134c265804d21f2018a022c003130626d473a89890cc601144b9925900d226da022c003130639d44c4856b26562444046812d008a461a046d2cf00cf000c041841b1336260c73a89890dda0b5c21b89a5005624444da81f912e643344ca83cd257a019c096852f1dca062c0c6812e80cf000c3768f7503c244b428c858b031a067c4c6832d19a614fc6304045800621dc09f856b0f162034022858b007614cc20d85ff0bf23eb42ef818f18090116001878d0ad60114299803b0dba0742022c78b101a3b9c20d85d2807b2884022808d07e22abc0498083083629cc47984290872026412a826913da019c01e8a5e8133020c53988f30bfe1ca48cd880f14be1e943c683a70386240c04c81f713d9024e00191b7008902360228437010b46dc0014045800628845498565008a021408a863f156201ec0d4808d1f6a10dc49a80dc811b000c04185651faa423421b90230a7627640ad8daa810b020c5398a2112ba2abc4d787a90f1602f41ef8263036e0d0a03dcf131cd5011603d8045135d01ee00187070f0215947da8f5104aa03c44f640458e0e20341f88aaf0d02027c1318092805f020c5038003005e001c35a8565142a227c2f7801314421bb473a807d13f6289c3528663027e4a4400f8031008a162c01d85330d4223440c78126808b000c44f815d00f6280436e803b04b900be0418003140e28540228a271d2200bc0098a20805f000c0418a29142a3a440d48a071cea00bc4fd898308b63bcc5008207015e0c6c04240458006020c5148a070aca17dc0228211042a288481684ff011a3b7c003864a811b000c2f086630aca1a5c34a8533131e328420d81330bf20d4c4048669103a39a404640458bc20112046c9cf1ff2170a022c0830006281c2b2808d0836) (ReplayFast.packedGroup 6 0x564028804100af040474e804d0305010602b8ce500c500366d8800702d2056422e80511bfa00340208e11213237d2038c0ef0bb1002e0318057001602ac6fe406380c602740d58b3680c737d40de8b3c80af07340e38b3c80ab015459c81bb1be101560d981c5166d01060208b3d037a071c6fa8feb1bf9010604e81ab039a2cdc7f58b38807f009c0208091029900e607f80ef022202a47b68ff321a100b602881ab1641009e0168027035607345a24035838e373a016cb471c3a0714713402994ba02fa013cb49038e387a00bc035005a007c0d640118022387c713800d1c3500460088e1d03663862008c09d039a385a007c0170206009c06980cf01a200c409a800f03c2169c00880b9034605c4014810f018900a601a801f005a00c40678017001e078400880d30206009c09a85a70172068c46b8171007603440148b8902ba0d9a014c031005a007c32588671d3d004601f800f802e03dc08192e3002e00440b8801101a600d400b810300aa03dc2678027026a033c8478ecb0a6a1a5c39c8039024e1ba40748029049219548eb808f02ca003a014c03900aa005c07b801f006a14d406981270dd2040411d869700623b2c0689001207e00a4021c065031900e6067801701ee009c00f80350a6a1ce408184cf008600440698135211e3b2c01680f10dd6036c0a481650caa04bc1d080d9053234145cc894a8023007c016803101a600d400b810301ee133c3818027026a3b2c0688057007214d434b80a90dd2018c80080110c4602248ea4063806a034c76582490caa2d3a02bc01f005a00c438180d3019e423c068810f015a19d400880dd012e09240aa800e80730154297801f005a00c401a870301a200e446b82c101ca1864008403980aa14bc00b801f005a00c4381803900ae02a201cc13101ee040437480df04761a841278eb90662019401c813d1a79015600b810301ee134a00bc0550582007c01680310e06005c03b400380e20334031800281cb00c4016801f0e060b0432d40c5803e00b4018870306cd024e0d581cd1671015600b809301a6034433a8125021204c401a8459019e00c40478155053a01542d381c10142374a049c0170c963d34121801f005a00c45c4807781a20042031c1cb00ed015601385130269005e00b8295003e00d401688ed02f2005c14a805501fa042404980bd026245347f6827280ab005c14a801f006a00b4476803110ce032401380d31d96018c350852f19e205e200bc0d3006a3b2c00b8027019e015429781ec80ab005c01380d3019e03440188063021203f402a823b0dd20eb41d281a3018a01b401d80d9829a051c058908b01222f9c0d0814e80ab018c07e8109002e024c05e80d1025e01b406c8161027e04f412f805504e6101c7fe81c503662c3a02ac309161a015206cc12f0d3e02f40168031003e219c06980cf01a200d413980d902420c240a583a126c61ba40218bed26ae486206cc623229903360d981bb164d01c65928dc5038a372200bc093017a00b4018801f10ce032401380d3019e034401a812f1e0e1a841278eb911ae3b2c0aa812301ca19a482b80a9010204b40668119016a018c09a800100e2106c2d380d9039e005c048814d0b462a5c682873b116d033609780cd098e130c08540cd82e601b4066816081cb03c40c34093805a00c400f8867019200d46d080d3006a024c76581628127032407986e9005a00c400f886701a6034401a8ecb23ea225c0a08309031601940494027806a034c7658027020e03fc07c80d301a200c4016801f011e039433a80c9021e0f3c3a7816d02fd0396018802d003e0494433811e804f041c07f8063004e180c7a640418082036606c8b5d039a2da206cc1ab038e393a013c0270c9502462c8803c804f041c07f806301f204140688035006200b400f80c9012214d45b9824f1d72471c468812d013e05bc0978027000205840dc8bbb00fe25b2048c52f02fd009e01380911ff901e6831865880eb354c0e28d4c804f376420381c516550006028800102da009c030c0ef15c5009e000807900ba01d4028800702e205d406c802701d6011c04c8061017a14bc015819101ca02dc86688690672031c0a78f071afe2d1c1508d4881cb030c0104061800e0144000817102ea036401380610c9501e6028800102ea01e203ac0e5000e0144000817102ea0364013807500a203ac000816d000e05c4297819102862c446718153038a40ec6a641438002001c028804702da02640b88193165607140a18dcd0c5207a20c9c0010a5e001c0d0806902720144075804702da056c04c81712096050c57a8b09046a0854495891f230e0d248174143838a0a846758d850b62050c6c740e580a2001c000817102ea036401380eb008e02645b180e51c7614bc0c88d53054237648258d8c8323180c85d40e5800e0144000817102ea0364013841b00e901e60038051000205c406c802700eb0144075817100c604e42998eb70d3e00ec20a835f01c605a42f48dd900ea06ec03c40d9800e0004028809b01e2039c028809902e204ec099804b16ce39640e281bb1c9638fc204901f23e214bc06c80e51b7e21a20c7c45f2026035a03ac0751c79020e04181fe80d7020c035418d810624e20c5c08317d501c60418070816f020c05b40db8106036a007c083001d0286041913a8007)) (q (ReplayFast.packedGroup 6 0x441af8d0500261bac01792a30a5e04a4086802b09920174017819102b20bac437824f006d004600185ab018e00ec0f0801d006a009c01880a6801f0124001814d000a16ac1af8591002200549e280cb001e014a00ac003029a06842c885ab06be0014690801118b600bc0638181222e262c66e80e3035e00540ed81468023000c0a681a1005e00e401a852f0322058423e9315209618a400f4005805e000c2d580c70a6614ec34f803b006a0d7c002814d034216445b48e43037a072c72b8c9f1c9d00166828c9f00d9000e0098011029e019c00c8061005200f400d80050a66016401d8147004201f40008003027d0086008814f0032018400d801300ce001c01e80050a6600ec058813b01aa228402c807f021a17ac325401b8022053c00c8061000e019c0388023002603cc34b80c90142345c02c803f028e228c5ed81b119b500660038011029e00640068072803300340048001108a192a008c0c70022001c01080190012019c84b807b005a0024033801a805b3a9c00681e10a7614d42618043008e00cc01640479c4a38ac2b98cd2808707ec976402d82561f8c130802d038a388464d9313186900b65a58af126262b7a010c007018e008400c806700e200f4011802d1a2200145a68e2d038a388a01ec06700e201cc29d8535070e3a3c021402180c200665498011800e00640638011009e0082018c4ef0986028a010c01301e61a5c064853500f600c2008c0c7004200bc00885330a761a7c64f802c8023004423f8021018e0104012803b03c204a409984c300b500961af8091169638ac0e28e208023031c0098067002201c40118025007a001429a83870ffd0016033802f0a5e0174951807103220164451803f0266019c00980011f6a001405b80b10bb6057c04f403d80ce01cc018ce230072059a012c067018e00440388023002614ec299803b0a4602c406a80e1004a32c45de8ff9000100b6688806c804b019c29d8013022e00d4036402380ce004c23f80d70311004603380090b92425c008829880330064063804f0012001c00dc07b0066009a00cc061000e00f2009c007002e1ba40188023003200040a88013009617bc023801b194e47d2009c0130dd200040a8803100320494005802d009a0092023c6e9002e00040a880310046006402585ef003618e2009c6e9002e00040a8803101de0064020815901da348c02392910026006c11d8517099213c431b80b2809700c40468fa125ee05aa023c04f196d002e025800a80870204005404182ae002a01fcd93001500e60ad800a806b05c4005403382ee002a018c0f1001500be075800a8047039c0054021815e002a00cc09b001500360b6800a8013002c04c800b003202bc00480bb017a03c40b68001002614d429d90cd0dd602dc0bf80fb08360b9417382df23aa09ec31480c7001a0584014813f04c605f43b582a500ea06ac01a40098016006405d80f10002002474181848013002c0b692cf0992002200fc9d9190e14dc1b24019801605ec06480f300021ba40a8801925d6029200cc017019203cc000801b001605b40038bd6802f0264005401597ca00fa004c17f1ee9000e2c586dd1b120062000c00b016a013c0038009000214ec0b88002800300047dd8fb500ca00047dd800b0012001c02780b51a6e34c40e681c50042055c5854009800e0004027807b017a002423f901f01a64f1403740098002001c027807b1d6e1884299853b0a4a04ec03c40018016013c0008073026e044c0b68697019201c409a853309861b82000c001022a09cc061818c80030054000810d002e09cc021800b002a00040868008802f002c08a800981e21baa000c00b002a16ac0278099000e06e40098009023a025488b8cb7003e00c40438181025a00047ea8ea50a2e4cf42f4808a8013004c00381b9009e00542d580090a7604b48dd8f6b000100260058013000e06e400a85ab016a10dc13983ef278a0024096800108fe3a94261806500be0632009c007009e0152004c00b009e078436e8535086e001c00a85ab0132002437481270026192a004c00b009e14d421c80072522026400488d3061604bc08d8083195500560278017002a0e9c01181eb196d005600580170b56005402790cf00760d7c09c8085013204f4063802f02ee00cc003843700dd00ce261806a805f076c6824017801616ac00a804f219e00ec1af8139010a026488b8017027a031c976821f03023a3c68240178016025402790cf0d3602640cb802f002e23e2017c0c11ede4e4200ac00b0cca013c867803b0b121b742d58099016a0d7c02380150b22377400381a08017013c005401b8dd20c2401983031e2e062a008c4ed031d003601393c50021002e003801b001600bc00680ef0222192c01c8144805f00b474e93c7015203d434a86090c95002e00d8041001600bc32540418222002a00dc0c9021e02ec05480ef003605a40ac802d00a20104031901f012500b60b480568037032408780bb015203bc006c02d009a003403b808f0112006a047ceb70999022602681cd00a2040c7b5401b805a01dc71a800d1be20274028801b1d52007c65b4077a78a0156065800f196d002e02a80510016049202ac00d26b2015421b864b1c0207145a0402d801a01dc076802c80ef00346d581c5164100366d8800d021e02ec06480a902d2) (q (ReplayFast.packedGroup 2 0xc2d58005029a002400380a10342013c006807b03c20d7c0488e4e800b001c0278013000a03cc34b80c90a6a002c009800501e6032403d86970a66000c2d580c70062003c0a680a103423942007c1a51c59001600185ab018e0014007801106be341400a804103023f544c54015800a000c2d5800f018e) (ReplayFast.packedGroup 1 0x400180132199000e00b800b000a002410880030b56031c0278033001a078436e800700f600940348a991482295c77680448017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33274 : (runProg 6 (evenMask 217) (s33274,get4 s33274 0) p33274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h24 h28 h30 h52 h56 h63 h64 h76 h84 h90 h102 h106 h107 h110 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33274 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3759,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),(R (R (R Z5339 u63 63) u90 90) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R Z7072 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2590,(R (R Z7752 u28 28) u52 52),Z2590,Z2590⟩⟩,⟨⟨(R Z166 u12 12),Z4231,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z922,Z5680,Z922,Z922⟩,⟨Z1846,(R Z7242 u24 24),Z1846,Z1846⟩,(R (R u56 (R (R Z2904 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z4707 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1158 71),Z6780,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2035,Z7454,Z2035,Z2035⟩,Z3326⟩,⟨⟨(R u76 Z594 76),(R (R Z5086 u84 84) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1447,Z6894,Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7603 u52 52),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,(R (R (R Z5402 u63 63) u90 90) u127 127),Z787,Z787⟩,⟨(R Z1735 u38 38),Z7112,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2645,Z7779,Z2645,Z2645⟩⟩,⟨⟨(R Z269 u38 38),Z4322,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z973,Z5821,Z973,Z973⟩,⟨Z1864,Z7262,Z1864,Z1864⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z424 65),(R Z4944 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z6829 u24 24) u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7483,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3382⟩,⟨⟨Z644,(R (R Z5159 u84 84) u107 107),Z644,Z644⟩,⟨(R Z1499 u125 125),(R Z6936 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),(R Z7647 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,Z7151,Z1767,Z1767⟩,⟨Z2695,Z7811,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z312 7),Z4490,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u117 Z1067 117),(R Z6411 u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1914 117),(R Z7344 u24 24),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨Z506,(R (R Z4990 u63 63) u127 127),Z506,Z506⟩,⟨(R Z1312 u28 28),(R (R Z6846 u28 28) u52 52),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2198,(R Z7526 u28 28),Z2198,Z2198⟩,Z3441⟩,⟨⟨(R Z676 u30 30),(R Z5196 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1582,(R Z6988 u24 24),Z1582,Z1582⟩,⟨Z2485,(R Z7702 u24 24),Z2485,Z2485⟩,Z3647⟩⟩,⟨⟨⟨Z87,(R (R Z4119 u63 63) u127 127),Z87,Z87⟩,⟨Z878,(R (R Z5576 u63 63) u127 127),Z878,Z878⟩,⟨Z1818,Z7179,Z1818,Z1818⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7852 u52 52),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4646 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1113,Z6740,Z1113,Z1113⟩,⟨(R u7 Z1992 7),(R Z7401 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z578 76),(R (R Z5046 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1378,Z6869,Z1378,Z1378⟩,⟨(R u106 Z2282 106),(R Z7580 u24 24),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3498⟩,⟨⟨(R Z703 u110 110),(R Z5283 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1633,Z7028,Z1633,Z1633⟩,⟨(R u57 Z2509 57),(R Z7729 u24 24),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z748 71),(R (R Z5354 u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z7079,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7759 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z194,(R Z4266 u90 90),Z194,Z194⟩,⟨Z935,(R (R Z5697 u63 63) u127 127),Z935,Z935⟩,⟨Z1850,(R (R Z7246 u24 24) u52 52),Z1850,Z1850⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z370 71),(R Z4907 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z6788,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2057 102),(R Z7459 u52 52),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3341⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R Z1472 u30 30),Z6898,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),Z7615,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z795 76),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z7122 u24 24),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2649,Z7788,Z2649,Z2649⟩⟩,⟨⟨Z287,Z4347,Z287,Z287⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R (R Z5831 u63 63) u127 127),(R (R (R Z996 u24 24) u28 28) u52 52),(R (R (R Z996 u24 24) u28 28) u52 52)⟩,⟨Z1868,(R Z7276 u52 52),Z1868,Z1868⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z6833 u24 24),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z7506,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨Z650,(R (R (R Z5171 u63 63) u84 84) u127 127),Z650,Z650⟩,⟨(R u126 Z1541 126),Z6947,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7689 u24 24) u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z849 65),(R (R Z5493 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z7155,Z1787,Z1787⟩,⟨(R (R Z2714 u84 84) u120 120),Z7824,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4512 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1095,Z6675,Z1095,Z1095⟩,⟨(R u102 Z1963 102),(R Z7355 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z3104⟩,⟨⟨(R Z517 u12 12),(R Z5021 u107 107),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1358,Z6852,Z1358,Z1358⟩,⟨Z2242,Z7534,Z2242,Z2242⟩,Z3449⟩,⟨⟨Z680,(R Z5202 u90 90),Z680,Z680⟩,⟨Z1591,(R Z6996 u28 28),Z1591,Z1591⟩,⟨Z2489,(R Z7708 u24 24),Z2489,Z2489⟩,Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4162 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z5593,Z882,Z882⟩,⟨Z1823,Z7195,Z1823,Z1823⟩,Z2825⟩,⟨⟨Z334,Z4651,Z334,Z334⟩,⟨(R Z1124 u118 118),Z6745,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1997 7),Z7416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z582 76),(R Z5060 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1386,Z6878,Z1386,Z1386⟩,⟨(R u76 Z2286 76),(R (R Z7586 u24 24) u52 52),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3505⟩,⟨⟨(R u7 Z710 7),Z5292,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1641,Z7035,Z1641,Z1641⟩,⟨(R u121 Z2541 121),(R Z7736 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z758,(R (R Z5383 u90 90) u107 107),Z758,Z758⟩,⟨(R u65 Z1698 65),Z7088,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,(R (R Z7764 u28 28) u52 52),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4291 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R Z5796 u107 107),Z943,Z943⟩,⟨Z1854,(R Z7250 u28 28),Z1854,Z1854⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),Z6801,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z2069 102),Z7467,(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3355⟩,⟨⟨Z621,(R Z5109 u84 84),Z621,Z621⟩,⟨Z1484,Z6912,Z1484,Z1484⟩,⟨Z2402,(R Z7625 u52 52),Z2402,Z2402⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z799,(R (R Z5430 u63 63) u127 127),Z799,Z799⟩,⟨(R u102 Z1750 102),(R Z7132 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2658,(R Z7796 u52 52),Z2658,Z2658⟩⟩,⟨⟨(R u102 Z291 102),Z4399,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1049 u53 53),(R (R Z5846 u63 63) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1894 u38 38) u53 53),Z7286,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4960,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u121 Z1276 121),(R (R Z6837 u24 24) u52 52),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2177 106),(R Z7515 u24 24),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z3415⟩,⟨⟨Z654,(R Z5178 u84 84),Z654,Z654⟩,⟨Z1553,Z6966,Z1553,Z1553⟩,⟨Z2461,(R (R Z7693 u24 24) u28 28),Z2461,Z2461⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z856 65),Z5509,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z7161 u52 52),Z1791,Z1791⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7828 u52 52),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4598 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1101 u30 30),Z6723,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z7360 u28 28) u52 52),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3116⟩,⟨⟨(R u76 Z525 76),Z5030,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1369,Z6858,Z1369,Z1369⟩,⟨Z2259,(R Z7550 u52 52),Z2259,Z2259⟩,Z3456⟩,⟨⟨Z686,(R Z5213 u107 107),Z686,Z686⟩,⟨(R Z1603 u127 127),Z7011,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2499,(R Z7715 u24 24),Z2499,Z2499⟩,Z3665⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4182 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z911 u84 84) u90 90),Z5632,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1831,(R Z7204 u24 24),Z1831,Z1831⟩,(R u117 Z2863 117)⟩,⟨⟨(R u7 Z339 7),(R (R Z4671 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u118 118),Z6755,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2013 71),(R Z7437 u24 24),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z586 76),(R Z5071 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1391,Z6886,Z1391,Z1391⟩,⟨Z2302,(R Z7590 u28 28),Z2302,Z2302⟩,Z3515⟩,⟨⟨(R u7 Z719 7),Z5301,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z7048,Z1649,Z1649⟩,⟨(R u121 Z2548 121),(R Z7741 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z779 u12 12),(R Z5395 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1706,Z7100,Z1706,Z1706⟩,⟨Z2640,Z7771,Z2640,Z2640⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z966 u84 84),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1860,(R (R Z7255 u28 28) u52 52),Z1860,Z1860⟩,(R u121 Z2957 121)⟩,⟨⟨(R u65 Z415 65),Z4935,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u84 84),Z6811,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2083,Z7473,Z2083,Z2083⟩,Z3373⟩,⟨⟨Z631,(R Z5125 u84 84),Z631,Z631⟩,⟨(R Z1495 u125 125),Z6923,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2427 u63 63),(R Z7634 u24 24),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3595⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨(R u1 Z814 1),(R (R Z5453 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z7143 u52 52),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2663,Z7803,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4466 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1056 117),(R (R Z5868 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u102 Z1902 102),Z7314,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z4972,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨(R Z1282 u90 90),(R Z6841 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7519 u24 24),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3425⟩,⟨⟨Z667,(R (R (R Z5192 u63 63) u84 84) u127 127),Z667,Z667⟩,⟨(R Z1578 u63 63),(R (R Z6982 u24 24) u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2475 u64 64),(R Z7698 u24 24),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4055,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z873,Z5559,Z873,Z873⟩,⟨Z1814,Z7166,Z1814,Z1814⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7844 u52 52),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1105,Z6731,Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z7378,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3121 u122 122)⟩,⟨⟨(R u76 Z574 76),Z5037,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1374,Z6864,Z1374,Z1374⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z7562 u52 52),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,Z3471⟩,⟨⟨Z695,Z5241,Z695,Z695⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z7019,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u110 110),(R Z7723 u24 24),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3691⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4191 u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5646 u63 63) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1842 u52 52),(R (R Z7238 u24 24) u28 28),(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4686,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),Z6761,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),(R Z7445 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1427,(R Z6890 u24 24),Z1427,Z1427⟩,⟨Z2320,(R Z7594 u28 28),Z2320,Z2320⟩,Z3522⟩,⟨⟨(R u7 Z725 7),(R Z5322 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1655,Z7062,Z1655,Z1655⟩,⟨(R Z2581 u52 52),(R (R Z7746 u28 28) u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3760,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R Z5346 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z7073,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2602,(R Z7753 u28 28),Z2602,Z2602⟩⟩,⟨⟨(R u76 Z182 76),Z4248,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z924,(R (R Z5686 u63 63) u127 127),Z924,Z924⟩,⟨Z1847,(R Z7243 u24 24),Z1847,Z1847⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z367 71),(R (R Z4730 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1161 71),(R Z6782 u24 24),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2036 56),Z7456,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3328⟩,⟨⟨(R u76 Z595 76),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1461,Z6895,Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u125 125),Z7607,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z788,(R Z5403 u90 90),Z788,Z788⟩,⟨(R Z1736 u42 42),(R Z7119 u24 24),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2646,(R Z7780 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R Z270 u38 38),(R Z4334 u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R (R Z5822 u63 63) u127 127),(R (R (R Z992 u24 24) u28 28) u52 52),(R (R (R Z992 u24 24) u28 28) u52 52)⟩,⟨Z1865,(R Z7263 u52 52),Z1865,Z1865⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z427 65),(R Z4945 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z6830 u24 24),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7485,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3384⟩,⟨⟨Z646,(R (R Z5163 u84 84) u107 107),Z646,Z646⟩,⟨(R u126 Z1530 126),Z6937,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z7650 u28 28) u52 52),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3874,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),Z5481,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1768,Z7152,Z1768,Z1768⟩,⟨Z2700,Z7812,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z314 7),Z4494,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,(R (R Z6527 u24 24) u52 52),Z1070,Z1070⟩,⟨(R u102 Z1951 102),(R Z7346 u24 24),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z512,Z4994,Z512,Z512⟩,⟨(R (R Z1314 u28 28) u30 30),Z6848,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2207,(R Z7527 u28 28),Z2207,Z2207⟩,Z3443⟩,⟨⟨(R Z677 u30 30),(R (R Z5199 u90 90) u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1584,(R Z6989 u24 24),Z1584,Z1584⟩,⟨Z2486,(R (R Z7703 u24 24) u52 52),Z2486,Z2486⟩,Z3649⟩⟩,⟨⟨⟨Z88,(R Z4135 u84 84),Z88,Z88⟩,⟨Z879,(R (R Z5580 u63 63) u127 127),Z879,Z879⟩,⟨Z1819,Z7183,Z1819,Z1819⟩,(R u62 (R u56 Z2783 56) 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z4647 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z6741,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z7406,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z579 76),(R (R Z5056 u63 63) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1379,Z6874,Z1379,Z1379⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z7581 u24 24),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3500⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1634,(R Z7029 u52 52),Z1634,Z1634⟩,⟨(R u57 Z2516 57),(R (R Z7732 u24 24) u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R Z5355 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z7080 u52 52),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2612 u118 118) u122 122),(R Z7760 u28 28),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4278 u90 90) u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z938,(R (R Z5701 u63 63) u127 127),Z938,Z938⟩,⟨Z1851,(R Z7247 u24 24),Z1851,Z1851⟩,(R u57 Z2944 57)⟩,⟨⟨Z386,(R Z4913 u84 84),Z386,Z386⟩,⟨(R u71 Z1169 71),(R Z6795 u24 24),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u102 Z2058 102),Z7463,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3351⟩,⟨⟨Z599,(R Z5102 u84 84),Z599,Z599⟩,⟨Z1475,(R Z6899 u52 52),Z1475,Z1475⟩,⟨(R u62 Z2358 62),(R Z7616 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z796 76),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1744 102),(R Z7123 u24 24),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2651,Z7791,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4366 u63 63) u127 127),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1023,(R (R Z5837 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1869,Z7277,Z1869,Z1869⟩,(R u57 Z3021 57)⟩,⟨⟨Z436,(R Z4957 u107 107),Z436,Z436⟩,⟨(R u57 Z1245 57),(R Z6834 u24 24),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u106 Z2164 106),(R (R Z7512 u24 24) u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z3390⟩,⟨⟨Z651,(R Z5172 u84 84),Z651,Z651⟩,⟨(R u126 Z1542 126),(R Z6948 u24 24),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2454,(R (R Z7690 u24 24) u28 28),Z2454,Z2454⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z851 65),(R (R Z5498 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z7156 u52 52),Z1788,Z1788⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7825 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4590 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1097 u24 24) u30 30),Z6713,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R Z7356 u28 28),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,Z3106⟩,⟨⟨(R Z518 u12 12),(R Z5022 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1361,Z6853,Z1361,Z1361⟩,⟨Z2247,Z7536,Z2247,Z2247⟩,Z3451⟩,⟨⟨Z681,(R Z5203 u90 90),Z681,Z681⟩,⟨Z1600,(R Z6997 u28 28),Z1600,Z1600⟩,⟨Z2490,(R Z7712 u24 24),Z2490,Z2490⟩,Z3658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4166 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z887,(R (R Z5597 u63 63) u127 127),Z887,Z887⟩,⟨Z1825,Z7197,Z1825,Z1825⟩,(R u56 Z2831 56)⟩,⟨⟨(R u7 Z335 7),Z4654,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),(R Z6746 u52 52),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2007 71),Z7418,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u76 Z583 76),(R Z5061 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1388,(R Z6879 u52 52),Z1388,Z1388⟩,⟨(R u76 Z2287 76),(R Z7587 u24 24),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3509⟩,⟨⟨(R u7 Z713 7),Z5296,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1642,(R Z7042 u24 24),Z1642,Z1642⟩,⟨(R u121 Z2542 121),(R Z7737 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3786,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z773,(R (R Z5384 u90 90) u107 107),Z773,Z773⟩,⟨(R u65 Z1700 65),Z7090,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),(R Z7765 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4294 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z954,(R (R (R Z5801 u63 63) u107 107) u127 127),Z954,Z954⟩,⟨Z1856,(R Z7252 u28 28),Z1856,Z1856⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z395 1),(R Z4921 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1175 71),(R Z6804 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u102 Z2071 102),Z7469,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3357⟩,⟨⟨Z625,(R Z5113 u84 84),Z625,Z625⟩,⟨Z1485,Z6919,Z1485,Z1485⟩,⟨Z2423,Z7627,Z2423,Z2423⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z803 76),Z5431,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1751 102),(R (R Z7135 u28 28) u52 52),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2660,Z7798,Z2660,Z2660⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4419 u63 63) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1050,(R (R Z5852 u63 63) u127 127),Z1050,Z1050⟩,⟨(R Z1897 u53 53),(R Z7297 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z4964,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u121 Z1277 121),(R Z6838 u24 24),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z7516 u24 24),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,Z3417⟩,⟨⟨Z657,(R Z5181 u84 84),Z657,Z657⟩,⟨Z1554,Z6968,Z1554,Z1554⟩,⟨Z2463,(R (R Z7694 u24 24) u28 28),Z2463,Z2463⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3915,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z859,(R (R Z5520 u63 63) u127 127),Z859,Z859⟩,⟨Z1792,Z7163,Z1792,Z1792⟩,⟨(R u117 Z2758 117),(R Z7830 u52 52),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4602 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1102 u24 24) u30 30),Z6724,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z7366,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3117⟩,⟨⟨Z531,Z5034,Z531,Z531⟩,⟨Z1370,Z6859,Z1370,Z1370⟩,⟨(R (R Z2264 u12 12) u42 42),Z7557,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3458⟩,⟨⟨Z689,(R (R Z5221 u63 63) u127 127),Z689,Z689⟩,⟨(R Z1604 u127 127),Z7015,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2500,(R (R Z7716 u24 24) u52 52),Z2500,Z2500⟩,Z3670⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5637 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,(R Z7216 u24 24),Z1833,Z1833⟩,(R u117 Z2864 117)⟩,⟨⟨(R u7 Z341 7),(R (R Z4672 u63 63) u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1129,Z6757,Z1129,Z1129⟩,⟨(R u71 Z2016 71),(R Z7439 u24 24),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u76 Z587 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1392,Z6887,Z1392,Z1392⟩,⟨Z2310,(R Z7591 u28 28),Z2310,Z2310⟩,Z3517⟩,⟨⟨(R u7 Z720 7),(R (R Z5302 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,Z7050,Z1650,Z1650⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7743 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3824,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z780 u12 12),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,Z7102,Z1712,Z1712⟩,⟨Z2642,Z7772,Z2642,Z2642⟩⟩,⟨⟨Z247,(R (R (R Z4310 u63 63) u90 90) u127 127),Z247,Z247⟩,⟨(R Z967 u84 84),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1861,Z7258,Z1861,Z1861⟩,(R u121 Z2961 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4936 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6813,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u57 Z2095 57),Z7479,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3375⟩,⟨⟨Z632,(R (R (R Z5126 u63 63) u84 84) u127 127),Z632,Z632⟩,⟨(R Z1496 u125 125),Z6926,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2429,(R Z7636 u24 24),Z2429,Z2429⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3864,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R Z5474 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1757 102),Z7145,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2664,Z7808,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4467 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1058 117),(R Z6359 u24 24),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z7322 u28 28),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z4977,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1296,(R Z6843 u28 28),Z1296,Z1296⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R Z7520 u24 24) u52 52),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,Z3427⟩,⟨⟨Z670,(R Z5193 u90 90),Z670,Z670⟩,⟨(R Z1579 u63 63),(R Z6983 u24 24),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2477 u64 64),(R Z7699 u24 24),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4086 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z875,(R (R Z5565 u63 63) u127 127),Z875,Z875⟩,⟨(R Z1815 u107 107),Z7167,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7845,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1107,Z6733,Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R Z7381 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z3123 u122 122)⟩,⟨⟨(R u76 Z575 76),Z5040,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1375,Z6865,Z1375,Z1375⟩,⟨(R u106 Z2279 106),(R Z7564 u52 52),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3472⟩,⟨⟨(R Z700 u110 110),(R (R Z5246 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7020 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u110 110),(R (R Z7725 u24 24) u52 52),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3692⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4195,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z917,(R (R Z5652 u63 63) u127 127),Z917,Z917⟩,⟨(R Z1843 u52 52),(R Z7239 u24 24),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R (R u56 (R (R Z2900 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z363 71),Z4687,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R Z6768 u24 24),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),(R Z7446 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3321⟩,⟨⟨(R u76 Z591 76),(R (R Z5080 u84 84) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1430 76),(R Z6891 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2334,(R (R Z7595 u28 28) u52 52),Z2334,Z2334⟩,Z3524⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1657,Z7063,Z1657,Z1657⟩,⟨(R Z2582 u52 52),(R Z7749 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z5350 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),Z7075,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7754 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4251 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z926,Z5688,Z926,Z926⟩,⟨Z1848,(R Z7244 u24 24),Z1848,Z1848⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z4731 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),Z6785,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2047 56),Z7457,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3333⟩,⟨⟨(R u76 Z596 76),(R (R Z5093 u84 84) u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1469 u30 30),Z6896,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7613,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3832,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z790 76),(R Z5406 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z7120 u24 24),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2647,Z7783,Z2647,Z2647⟩⟩,⟨⟨(R Z272 u38 38),Z4342,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z994 u28 28) u52 52),Z5826,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1866,Z7267,Z1866,Z1866⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z428 65),(R Z4947 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z6831 u24 24),Z1235,Z1235⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7490 u24 24),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3385⟩,⟨⟨Z647,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z647,Z647⟩,⟨(R u126 Z1535 126),Z6941,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2451 u127 127),Z7668,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z845 65),(R (R Z5487 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1770,Z7153,Z1770,Z1770⟩,⟨Z2706,(R Z7813 u52 52),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z315 7),Z4506,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z6537 u28 28),Z1076,Z1076⟩,⟨(R u102 Z1954 102),(R Z7349 u24 24),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R Z514 u12 12),Z4995,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1341,Z6849,Z1341,Z1341⟩,⟨Z2210,(R Z7528 u28 28),Z2210,Z2210⟩,Z3445⟩,⟨⟨(R Z678 u30 30),(R Z5200 u90 90),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1585,(R (R Z6990 u24 24) u52 52),Z1585,Z1585⟩,⟨Z2487,(R Z7705 u24 24),Z2487,Z2487⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,(R (R Z5586 u63 63) u127 127),Z880,Z880⟩,⟨Z1820,Z7189,Z1820,Z1820⟩,(R u62 (R u56 Z2787 56) 62)⟩,⟨⟨(R u71 Z332 71),(R (R Z4648 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1116,Z6743,Z1116,Z1116⟩,⟨(R u7 Z1995 7),Z7408,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z580 76),(R (R Z5057 u84 84) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1381,Z6875,Z1381,Z1381⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z7583 u24 24),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3501⟩,⟨⟨Z705,Z5285,Z705,Z705⟩,⟨Z1637,Z7030,Z1637,Z1637⟩,⟨(R u121 Z2535 121),(R Z7733 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R Z5356 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z7081,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2613,(R (R Z7761 u28 28) u52 52),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4282 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z940,(R (R Z5707 u63 63) u127 127),Z940,Z940⟩,⟨Z1852,(R Z7248 u28 28),Z1852,Z1852⟩,(R u57 Z2945 57)⟩,⟨⟨Z387,(R Z4914 u84 84),Z387,Z387⟩,⟨(R u71 Z1171 71),(R Z6796 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2061,Z7464,Z2061,Z2061⟩,Z3352⟩,⟨⟨Z609,(R (R Z5106 u84 84) u107 107),Z609,Z609⟩,⟨Z1476,Z6900,Z1476,Z1476⟩,⟨(R u62 Z2364 62),Z7623,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z797 76),Z5424,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u106 Z1746 106),(R (R Z7126 u24 24) u52 52),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2652,(R Z7792 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u102 Z289 102),(R Z4386 u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1044,Z5841,Z1044,Z1044⟩,⟨Z1870,Z7283,Z1870,Z1870⟩,(R u57 Z3022 57)⟩,⟨⟨Z440,Z4958,Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z6835 u24 24),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2166 106),(R Z7513 u24 24),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3412⟩,⟨⟨Z652,(R Z5176 u84 84),Z652,Z652⟩,⟨(R u126 Z1546 126),Z6954,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2458,(R (R Z7691 u24 24) u28 28),Z2458,Z2458⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z853 65),(R (R Z5502 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,Z7157,Z1789,Z1789⟩,⟨(R Z2716 u84 84),Z7826,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4594 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1098 u24 24) u30 30),(R Z6720 u24 24),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z7357 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3114⟩,⟨⟨Z519,(R Z5023 u107 107),Z519,Z519⟩,⟨(R Z1363 u28 28),(R Z6854 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,Z7547,Z2248,Z2248⟩,Z3452⟩,⟨⟨Z683,(R Z5206 u90 90),Z683,Z683⟩,⟨(R Z1601 u127 127),(R (R Z6999 u28 28) u52 52),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2497,(R Z7713 u24 24),Z2497,Z2497⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4170 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,(R (R (R Z5624 u63 63) u107 107) u127 127),Z897,Z897⟩,⟨Z1827,(R Z7200 u52 52),Z1827,Z1827⟩,(R u56 Z2832 56)⟩,⟨⟨(R u7 Z336 7),Z4666,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1126 u118 118),(R Z6753 u24 24),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2010 71),(R Z7435 u24 24),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z584 76),(R Z5066 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1389,Z6884,Z1389,Z1389⟩,⟨(R u76 Z2288 76),(R Z7588 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3510⟩,⟨⟨(R u7 Z714 7),(R (R Z5297 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,Z7045,Z1643,Z1643⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7738 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z774,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z7096 u24 24),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),(R (R Z7766 u28 28) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4305 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,(R Z5802 u107 107),Z958,Z958⟩,⟨Z1857,(R Z7253 u28 28),Z1857,Z1857⟩,(R u121 Z2955 121)⟩,⟨⟨(R u1 Z396 1),Z4929,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1210,(R Z6807 u24 24),Z1210,Z1210⟩,⟨Z2074,Z7471,Z2074,Z2074⟩,Z3359⟩,⟨⟨Z626,(R (R (R Z5114 u63 63) u84 84) u127 127),Z626,Z626⟩,⟨Z1487,Z6920,Z1487,Z1487⟩,⟨(R Z2425 u63 63),(R Z7630 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z808,Z5437,Z808,Z808⟩,⟨(R u106 Z1752 106),Z7138,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2661,Z7799,Z2661,Z2661⟩⟩,⟨⟨(R u102 Z293 102),Z4422,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u117 Z1053 117),(R (R Z5856 u63 63) u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1899 102),Z7298,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u106 Z473 106),(R (R Z4965 u63 63) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u121 Z1279 121),(R Z6839 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z7517 u24 24),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3422⟩,⟨⟨Z663,(R (R (R Z5182 u63 63) u84 84) u127 127),Z663,Z663⟩,⟨Z1559,(R Z6972 u28 28),Z1559,Z1559⟩,⟨Z2469,(R (R (R Z7695 u24 24) u28 28) u52 52),Z2469,Z2469⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3939 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,(R (R Z5531 u63 63) u127 127),Z864,Z864⟩,⟨Z1797,Z7164,Z1797,Z1797⟩,⟨(R u117 Z2761 117),Z7831,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4614 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,Z6726,Z1103,Z1103⟩,⟨Z1977,Z7367,Z1977,Z1977⟩,(R Z3118 u122 122)⟩,⟨⟨(R Z545 u107 107),(R (R Z5035 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1372,(R Z6861 u52 52),Z1372,Z1372⟩,⟨(R (R Z2265 u12 12) u42 42),Z7558,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,Z3469⟩,⟨⟨Z690,Z5233,Z690,Z690⟩,⟨(R Z1605 u127 127),Z7017,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2501 u110 110),(R Z7717 u24 24),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3689⟩⟩,⟨⟨⟨Z141,(R (R (R Z4187 u63 63) u84 84) u127 127),Z141,Z141⟩,⟨(R Z913 u84 84),Z5641,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,(R Z7217 u28 28),Z1836,Z1836⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u7 Z343 7),Z4674,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1141 7),Z6759,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),(R Z7440 u24 24),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3317⟩,⟨⟨(R u76 Z588 76),(R (R Z5075 u84 84) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1393,Z6888,Z1393,Z1393⟩,⟨Z2316,(R Z7592 u28 28),Z2316,Z2316⟩,Z3519⟩,⟨⟨(R u7 Z722 7),(R (R Z5312 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1652,(R Z7058 u28 28),Z1652,Z1652⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7744 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z783 u12 12),(R Z5397 u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1733 u38 38) u42 42),Z7104,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2643,Z7777,Z2643,Z2643⟩⟩,⟨⟨Z264,(R (R (R Z4311 u63 63) u90 90) u127 127),Z264,Z264⟩,⟨(R Z968 u84 84),Z5817,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1862,Z7260,Z1862,Z1862⟩,(R u121 Z2962 121)⟩,⟨⟨(R u65 Z421 65),(R Z4938 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z6818 u24 24),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2097 57),Z7480,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3376⟩,⟨⟨Z635,(R (R (R Z5137 u63 63) u84 84) u127 127),Z635,Z635⟩,⟨(R Z1497 u125 125),Z6929,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2431,(R Z7639 u24 24),Z2431,Z2431⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z5475 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 Z1758 106),Z7147,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2665,Z7809,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),(R Z4478 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u117 Z1062 117),(R Z6395 u52 52),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z7332 u24 24),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,Z3071⟩,⟨⟨(R u106 Z484 106),(R (R Z4978 u63 63) u127 127),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6844 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2194,(R Z7522 u28 28),Z2194,Z2194⟩,Z3428⟩,⟨⟨(R Z673 u30 30),(R Z5194 u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1580,(R Z6984 u24 24),Z1580,Z1580⟩,⟨(R Z2479 u64 64),(R Z7700 u24 24),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z876,Z5570,Z876,Z876⟩,⟨(R Z1816 u107 107),(R Z7168 u52 52),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7847,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4627,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,(R Z6738 u28 28),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z7392,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 Z576 76),(R (R Z5041 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1376,Z6866,Z1376,Z1376⟩,⟨(R u106 Z2280 106),(R Z7568 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3475⟩,⟨⟨(R Z701 u110 110),(R (R Z5257 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1631 u24 24) u28 28) u64 64),Z7024,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R (R Z1631 u24 24) u28 28) u64 64)⟩,⟨(R Z2506 u110 110),(R Z7727 u24 24),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3696⟩⟩,⟨⟨⟨Z164,Z4199,Z164,Z164⟩,⟨Z918,(R Z5673 u107 107),Z918,Z918⟩,⟨(R Z1844 u52 52),(R Z7240 u24 24),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R (R u56 (R Z2902 u24 24) 56) u64 64)⟩,⟨⟨(R u71 Z364 71),(R (R Z4690 u63 63) u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),Z6772,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),(R Z7448 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3323⟩,⟨⟨(R u76 Z592 76),(R (R Z5081 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u76 Z1439 76),Z6892,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2336,(R Z7596 u28 28),Z2336,Z2336⟩,Z3528⟩,⟨⟨(R u71 Z736 71),(R Z5332 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z7065,Z1659,Z1659⟩,⟨(R Z2584 u52 52),(R Z7750 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1675 1),Z7077,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z7757 u28 28) u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4254 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z928,(R (R Z5692 u63 63) u127 127),Z928,Z928⟩,⟨Z1849,(R Z7245 u24 24),Z1849,Z1849⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4732 u63 63) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),Z6786,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2052 u38 38),Z7458,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3335⟩,⟨⟨(R u76 Z597 76),(R Z5100 u84 84),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1470 u30 30),Z6897,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7614,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u76 Z791 76),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u106 Z1740 106),(R Z7121 u24 24),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2648,Z7787,Z2648,Z2648⟩⟩,⟨⟨Z285,Z4346,Z285,Z285⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R (R Z5827 u63 63) u127 127),(R (R (R Z995 u24 24) u28 28) u52 52),(R (R (R Z995 u24 24) u28 28) u52 52)⟩,⟨Z1867,Z7274,Z1867,Z1867⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u65 Z430 65),(R Z4950 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z6832 u24 24),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R Z7491 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨Z649,(R Z5165 u84 84),Z649,Z649⟩,⟨(R u126 Z1536 126),Z6943,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z7688 u24 24) u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z847 65),Z5488,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1773,Z7154,Z1773,Z1773⟩,⟨(R Z2713 u120 120),Z7823,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4510 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1082,(R Z6539 u28 28),Z1082,Z1082⟩,⟨(R u102 Z1957 102),(R (R Z7351 u24 24) u52 52),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3102⟩,⟨⟨(R Z515 u12 12),(R (R Z5001 u63 63) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1355,Z6851,Z1355,Z1355⟩,⟨Z2212,(R (R Z7529 u28 28) u52 52),Z2212,Z2212⟩,Z3446⟩,⟨⟨Z679,(R Z5201 u90 90),Z679,Z679⟩,⟨Z1590,(R Z6994 u28 28),Z1590,Z1590⟩,⟨Z2488,(R Z7707 u24 24),Z2488,Z2488⟩,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4154 u84 84) u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,Z5590,Z881,Z881⟩,⟨Z1822,(R Z7191 u24 24),Z1822,Z1822⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z333 71),Z4650,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1119,Z6744,Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R Z7413 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u76 Z581 76),(R Z5059 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1384,(R Z6876 u52 52),Z1384,Z1384⟩,⟨Z2285,(R Z7584 u24 24),Z2285,Z2285⟩,Z3503⟩,⟨⟨(R u7 Z707 7),(R (R Z5291 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z7031,Z1640,Z1640⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7734 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3783,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z754,(R (R (R Z5362 u63 63) u90 90) u127 127),Z754,Z754⟩,⟨(R u65 Z1695 65),(R Z7084 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2625,(R Z7763 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4290 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z941,(R (R (R Z5795 u63 63) u107 107) u127 127),Z941,Z941⟩,⟨Z1853,(R Z7249 u28 28),Z1853,Z1853⟩,(R u57 Z2946 57)⟩,⟨⟨(R u1 Z389 1),(R Z4919 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z6798,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u102 Z2067 102),Z7465,(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3353⟩,⟨⟨Z620,(R Z5108 u84 84),Z620,Z620⟩,⟨Z1481,(R Z6906 u24 24),Z1481,Z1481⟩,⟨Z2401,Z7624,Z2401,Z2401⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z798,Z5425,Z798,Z798⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z7130 u28 28),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2656,(R Z7794 u52 52),Z2656,Z2656⟩⟩,⟨⟨Z290,Z4391,Z290,Z290⟩,⟨(R Z1046 u53 53),(R (R Z5842 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1871,Z7284,Z1871,Z1871⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z461 u12 12),Z4959,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),(R Z6836 u24 24),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2171 106),(R Z7514 u24 24),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3413⟩,⟨⟨Z653,(R (R (R Z5177 u63 63) u84 84) u127 127),Z653,Z653⟩,⟨(R Z1547 u90 90),(R Z6961 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2459,(R (R Z7692 u24 24) u28 28),Z2459,Z2459⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),(R (R Z5508 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z7160,Z1790,Z1790⟩,⟨(R (R Z2717 u84 84) u120 120),Z7827,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4595 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z6721 u28 28),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z7359 u28 28),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3115⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1364 u28 28),Z6856,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,Z7548,Z2250,Z2250⟩,Z3454⟩,⟨⟨Z684,(R (R (R Z5207 u63 63) u90 90) u127 127),Z684,Z684⟩,⟨(R Z1602 u127 127),Z7006,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2498,(R Z7714 u24 24),Z2498,Z2498⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4172 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z909,(R (R Z5631 u63 63) u127 127),Z909,Z909⟩,⟨Z1829,Z7202,Z1829,Z1829⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨(R u7 Z338 7),(R (R Z4670 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u118 118),(R Z6754 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2012 71),(R Z7436 u24 24),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z585 76),(R Z5067 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1390,Z6885,Z1390,Z1390⟩,⟨Z2295,(R Z7589 u28 28),Z2295,Z2295⟩,Z3512⟩,⟨⟨(R u7 Z716 7),Z5298,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,Z7046,Z1646,Z1646⟩,⟨(R u121 Z2547 121),(R (R Z7739 u28 28) u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3822,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z778,(R Z5390 u90 90),Z778,Z778⟩,⟨(R u65 Z1703 65),(R Z7097 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2637 u52 52),Z7769,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4306 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z964 u84 84),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1858,(R Z7254 u28 28),Z1858,Z1858⟩,(R u121 Z2956 121)⟩,⟨⟨(R u1 Z398 1),Z4930,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1222,(R Z6808 u28 28),Z1222,Z1222⟩,⟨(R Z2081 u120 120),(R Z7472 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3372⟩,⟨⟨Z628,(R Z5121 u84 84),Z628,Z628⟩,⟨Z1490,(R Z6922 u28 28),Z1490,Z1490⟩,⟨(R Z2426 u63 63),(R (R Z7633 u24 24) u28 28),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3862,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z811,(R (R Z5442 u63 63) u127 127),Z811,Z811⟩,⟨(R u106 (R u102 Z1755 102) 106),Z7142,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2662,(R Z7801 u52 52),Z2662,Z2662⟩⟩,⟨⟨Z294,Z4442,Z294,Z294⟩,⟨Z1054,(R (R Z5862 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u117 (R u102 Z1900 102) 117),Z7302,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z477 76),Z4971,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),(R Z6840 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z7518 u24 24),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,Z3424⟩,⟨⟨Z665,(R (R (R Z5186 u63 63) u84 84) u127 127),Z665,Z665⟩,⟨Z1564,Z6979,Z1564,Z1564⟩,⟨Z2472,(R (R Z7696 u24 24) u28 28),Z2472,Z2472⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3947,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z866,(R (R (R Z5558 u63 63) u107 107) u127 127),Z866,Z866⟩,⟨(R Z1813 u107 107),(R Z7165 u52 52),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2764 117),Z7843,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1104,Z6727,Z1104,Z1104⟩,⟨(R u7 Z1981 7),Z7372,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z3120 u122 122)⟩,⟨⟨(R u76 Z573 76),Z5036,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1373,Z6863,Z1373,Z1373⟩,⟨(R (R Z2266 u12 12) u42 42),Z7561,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3470⟩,⟨⟨Z692,(R (R Z5234 u63 63) u127 127),Z692,Z692⟩,⟨Z1606,Z7018,Z1606,Z1606⟩,⟨(R Z2502 u110 110),(R Z7718 u24 24),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3690⟩⟩,⟨⟨⟨Z160,(R (R (R Z4188 u63 63) u84 84) u127 127),Z160,Z160⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5642 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1839 u52 52),Z7224,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u56 Z2881 56)⟩,⟨⟨(R u71 Z361 71),Z4685,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1143 7),Z6760,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R (R Z7442 u24 24) u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3318⟩,⟨⟨(R u76 Z589 76),(R (R Z5076 u84 84) u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1426 76),Z6889,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2318,(R Z7593 u28 28),Z2318,Z2318⟩,Z3521⟩,⟨⟨(R u7 Z723 7),(R Z5313 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1653,Z7059,Z1653,Z1653⟩,⟨Z2560,(R Z7745 u28 28),Z2560,Z2560⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z785 76),(R Z5401 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z7105 u52 52),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2644,Z7778,Z2644,Z2644⟩⟩,⟨⟨Z268,(R (R (R Z4312 u63 63) u90 90) u127 127),Z268,Z268⟩,⟨Z969,Z5818,Z969,Z969⟩,⟨Z1863,Z7261,Z1863,Z1863⟩,(R u121 Z2963 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z4943 u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1232 u120 120),Z6822,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u57 Z2099 57),Z7482,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3380⟩,⟨⟨Z638,(R (R Z5158 u84 84) u107 107),Z638,Z638⟩,⟨(R Z1498 u125 125),(R Z6935 u24 24),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z7641 u24 24) u52 52),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z825 1),(R Z5479 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z7149,Z1765,Z1765⟩,⟨Z2694,(R Z7810 u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z309 7),Z4486,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u117 Z1064 117),(R Z6409 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1911 117),Z7337,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨Z493,Z4979,Z493,Z493⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6845 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2196,(R Z7524 u28 28),Z2196,Z2196⟩,Z3430⟩,⟨⟨(R Z675 u30 30),(R Z5195 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1581,(R Z6985 u24 24),Z1581,Z1581⟩,⟨(R Z2480 u64 64),(R Z7701 u24 24),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4118 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z877,(R (R Z5571 u63 63) u127 127),Z877,Z877⟩,⟨(R Z1817 u107 107),(R Z7170 u52 52),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7849 u52 52),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4645 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1110,Z6739,Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R Z7400 u24 24),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 Z577 76),Z5045,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1377,(R Z6867 u52 52),Z1377,Z1377⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z7578 u24 24) u28 28),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,Z3495⟩,⟨⟨(R Z702 u110 110),(R Z5279 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z7027,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,⟨Z2507,(R (R Z7728 u24 24) u52 52),Z2507,Z2507⟩,Z3716⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4223,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z919,(R (R (R Z5679 u63 63) u107 107) u127 127),Z919,Z919⟩,⟨Z1845,(R Z7241 u24 24),Z1845,Z1845⟩,(R (R u56 (R (R Z2903 u24 24) u52 52) 56) u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z4691 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),Z6774,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2030,(R (R Z7451 u28 28) u52 52),Z2030,Z2030⟩,Z3324⟩,⟨⟨(R u76 Z593 76),(R (R Z5082 u84 84) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6893,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2339,Z7600,Z2339,Z2339⟩,Z3530⟩,⟨⟨(R u71 Z739 71),(R Z5335 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),(R Z7066 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2586 u52 52),(R Z7751 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33274 ok33274)
