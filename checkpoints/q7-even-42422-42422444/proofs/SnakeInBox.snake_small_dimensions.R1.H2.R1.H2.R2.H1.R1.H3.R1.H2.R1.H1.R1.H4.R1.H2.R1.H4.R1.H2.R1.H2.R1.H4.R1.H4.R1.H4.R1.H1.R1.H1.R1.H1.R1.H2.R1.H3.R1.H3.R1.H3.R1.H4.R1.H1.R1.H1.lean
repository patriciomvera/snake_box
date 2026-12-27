import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s40645 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506539) (lf 6124985642184786214924) (lf 90117)) (node (lf 1351717) (lf 136347495776267) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 9150611981338590085174) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833839) (lf 138001058545686) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 900799099506311300) (lf 136348502523928) (lf 7453160227091591118868) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1117009263874179096) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 8412697192288196706376) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 138001058676774) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 1008906378532012043) (lf 7305604289999667413014) (lf 1543675923)) (node (lf 135802102669479) (lf 1144008871808434220) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 9372062998708729348180) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244303) (lf 134704670769240) (lf 3244303) (lf 3244303))) (node (node (lf 837756402512576650) (lf 9329000524) (lf 8781442902787499622436) (lf 837756402512576650)) (node (lf 46734412161093) (lf 1117009263874179124) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007331) (lf 1103489669972656136) (lf 15504007331) (lf 15504007331)) (node (lf 3277119) (lf 7231844327605877866504) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3473785) (lf 675616916899020812) (lf 1335431)) (node (lf 6912663591) (lf 1144008871808172056) (lf 6912663591) (lf 6912663591)) (node (lf 7449731143) (lf 9371846811632964010042) (lf 7449731143) (lf 7449731143)) (node (lf 974947) (lf 137999044558874) (lf 974947) (lf 974947))) (node (node (lf 5167521805) (lf 1008900883591462956) (lf 6125039689778361270292) (lf 5167521805)) (node (lf 4228243495) (lf 1117019159478976536) (lf 4228243495) (lf 4228243495)) (node (lf 14966907031) (lf 9371981927318366765128) (lf 14966907031) (lf 14966907031)) (node (lf 1007707) (lf 1130514568553513002) (lf 1007707) (lf 1007707))) (node (node (lf 3556941843) (lf 954865381221548043) (lf 101165136936982) (lf 3556941843)) (node (lf 11585104749883086422042) (lf 8486529189186280128556) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761933) (lf 9150612004428334268512) (lf 761933) (lf 761933)) (node (lf 3244315) (lf 7305541231908302716936) (lf 3244315) (lf 3244315))) (node (node (lf 1279072873855746060) (lf 1117009263874179083) (lf 972878685722574886) (lf 1279072873855746060)) (node (lf 1026930679425286276) (lf 1144039658134208564) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1130491476795719692) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 6272640657369000624136) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 7231844329804901122060) (lf 4630618117)) (node (lf 7046832165) (lf 981884780365135896) (lf 7046832165) (lf 7046832165)) (node (lf 15101141137) (lf 9371927876426256826426) (lf 15101141137) (lf 15101141137)) (node (lf 2023651) (lf 1130512368859136032) (lf 2023651) (lf 2023651))) (node (node (lf 1187975) (lf 5100699659) (lf 7969732111551181389844) (lf 1187975)) (node (lf 11879686289) (lf 1144008871808237612) (lf 11879686289) (lf 11879686289)) (node (lf 66526963769369) (lf 123152416637004) (lf 66526963769369) (lf 66526963769369)) (node (lf 2089087) (lf 1130525564072607792) (lf 2089087) (lf 2089087))) (node (node (lf 30238247673875) (lf 1144016568994218042) (lf 828753601236353050) (lf 30238247673875)) (node (lf 11732412989545260630046) (lf 1116992771199516724) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 17114603743) (lf 1144050653250650218) (lf 17114603743) (lf 17114603743)) (node (lf 3457321) (lf 7453151213295266594824) (lf 3457321) (lf 3457321))) (node (node (lf 14966579355) (lf 1144034161180262490) (lf 1071957878195994672) (lf 14966579355)) (node (lf 57729259987013) (lf 7822320307239519846454) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805189808295) (lf 1130485979774369812) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178841) (lf 8191120055436793167880) (lf 3178841) (lf 3178841)))) (node (node (node (lf 73735) (lf 116557292929048) (lf 7969759128750899150860) (lf 73735)) (node (lf 102815948431523) (lf 981894675969933336) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569875) (lf 954873077803089992) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 1130511269615927332) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 136348502523956) (lf 972878684514615316) (lf 2214731789)) (node (lf 1387172460461703204) (lf 9371783753541599313964) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1794139) (lf 9150566961834990714964) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 138004682096702) (lf 3260675) (lf 3260675))) (node (node (lf 48930482233365) (lf 1035937874786959432) (lf 792721502327144480) (lf 48930482233365)) (node (lf 5033746499) (lf 109958276907060) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 1103464381204840456) (lf 15101321433) (lf 15101321433)) (node (lf 3391797) (lf 8781325793804024987656) (lf 3391797) (lf 3391797))) (node (node (lf 3422855203) (lf 125351439925255) (lf 972885278631592004) (lf 3422855203)) (node (lf 14564270277) (lf 8265096208204882935862) (lf 14564270277) (lf 14564270277)) (node (lf 8121032777) (lf 1103500665894404116) (lf 8121032777) (lf 8121032777)) (node (lf 3490145) (lf 7969876220142187741192) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 666609714825691148) (lf 548875)) (node (lf 6778429477) (lf 139647305891946) (lf 6778429477) (lf 6778429477)) (node (lf 119860392116362) (lf 9371981917422762115126) (lf 119860392116362) (lf 119860392116362)) (node (lf 13503584176538181550126) (lf 1130522263792844822) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1138699) (lf 139646432641035) (lf 5903651739295679725588) (lf 1138699)) (node (lf 8707709976289488486564) (lf 1117012562409111576) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564352199) (lf 9371927884122838220872) (lf 14564352199) (lf 14564352199)) (node (lf 13872496543863466164312) (lf 1130514568285077542) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5570256915) (lf 1035927978913873974) (lf 7231844335302459260950) (lf 5570256915)) (node (lf 1107986675685277846) (lf 954857686116761644) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224362949183415074970) (lf 9371954915616207143002) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 138003608305758) (lf 3195157) (lf 3195157))) (node (node (lf 8043618172539877081226) (lf 139647305891916) (lf 90166933307428) (lf 8043618172539877081226)) (node (lf 55530505150469) (lf 1035947767908483124) (lf 55530505150469) (lf 55530505150469)) (node (lf 13134604255219359170628) (lf 1130514566271811592) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3178821) (lf 720650714149552136) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597579) (lf 3219847) (lf 6493947545257412608012) (lf 1597579)) (node (lf 819750800901554310) (lf 5100699672) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1827023) (lf 102261695545402) (lf 1827023) (lf 1827023)) (node (lf 1007699) (lf 1130522264061280282) (lf 1007699) (lf 1007699))) (node (node (lf 95117487743109) (lf 1116987273641295879) (lf 7231844334202947633172) (lf 95117487743109)) (node (lf 11879702695) (lf 1144050653250650136) (lf 11879702695) (lf 11879702695)) (node (lf 1108004269683425430) (lf 981901273039798348) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2056379) (lf 138000118644778) (lf 2056379) (lf 2056379))) (node (node (lf 46732801155093) (lf 981886982677020730) (lf 6125039693076896153626) (lf 46732801155093)) (node (lf 1126003273486385306) (lf 9150620983040286703660) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123160135155924) (lf 9371981940512506298464) (lf 123160135155924) (lf 123160135155924)) (node (lf 3391773) (lf 630578721601978376) (lf 3391773) (lf 3391773))) (node (node (lf 4228128799) (lf 1008926172358901850) (lf 882796793409601574) (lf 4228128799)) (node (lf 1630279) (lf 136347495776308) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 1130494775330652172) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342667) (lf 7231871349203642138632) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 94567328481304) (lf 6125057699778824273932) (lf 9463472261)) (node (lf 1333122666856742920) (lf 900822184887795736) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1728595) (lf 9150593969139103825978) (lf 1728595) (lf 1728595)) (node (lf 2056403) (lf 134700912672800) (lf 2056403) (lf 2056403))) (node (node (lf 1302667) (lf 116557561364532) (lf 7969741118750436147220) (lf 1302667)) (node (lf 3959857203) (lf 8043600165833586163756) (lf 3959857203) (lf 3959857203)) (node (lf 12691900407449987383320) (lf 125351439925324) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 69826438225983) (lf 16845832254) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856673923078) (lf 109956263641099) (lf 882806692369694746) (lf 10256632915856673923078)) (node (lf 12685090993) (lf 981886979388424244) (lf 12685090993) (lf 12685090993)) (node (lf 17114587355) (lf 137999045009434) (lf 17114587355) (lf 17114587355)) (node (lf 3260715) (lf 5682272789415183171592) (lf 3260715) (lf 3260715))) (node (node (lf 2214846489) (lf 1035951066443415563) (lf 12348883006) (lf 2214846489)) (node (lf 57729259986953) (lf 8486403093894271664182) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108012517094375590) (lf 1130493676355878932) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3359067) (lf 792708308187611144) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122439) (lf 119852807421963) (lf 101164465848332) (lf 1122439)) (node (lf 837765199679471754) (lf 109958276907032) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102762974726248130400632852) (lf 1035937872303718472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 1103500666968145956) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 837769590141796359) (lf 882786897804951572) (lf 3288604689)) (node (lf 1499191) (lf 8265042159511796252716) (lf 1499191) (lf 1499191)) (node (lf 52232909840411) (lf 1008922871877861460) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 1130525565414785092) (lf 3350935) (lf 3350935))) (node (node (lf 10330573015638421454868) (lf 1117002668079775816) (lf 909815092638990368) (lf 10330573015638421454868)) (node (lf 13356277955) (lf 119852807847988) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961569) (lf 1130491476527284232) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522869) (lf 6272586614173472079880) (lf 3522869) (lf 3522869))) (node (node (lf 3422904355) (lf 1117018061242564708) (lf 999917871512141912) (lf 3422904355)) (node (lf 972888033719779464) (lf 9150539923744552026166) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 58830516477995) (lf 134700107366420) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391845) (lf 7969885227341442498568) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 7969660049559096819724) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 94561490010136) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495245658989871116) (lf 900822185156345914) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 17114718415) (lf 1130534358420930582) (lf 17114718415) (lf 17114718415))) (node (node (lf 614411) (lf 837764092583575559) (lf 828747003763834900) (lf 614411)) (node (lf 8707709976289488437388) (lf 123152416636952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967054487) (lf 9150593976835685220424) (lf 14967054487) (lf 14967054487)) (node (lf 136905775325369) (lf 137999850209318) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161191059) (lf 1116992772206690358) (lf 6272631657866327261206) (lf 14161191059)) (node (lf 16711622839) (lf 8486484153190006341676) (lf 16711622839) (lf 16711622839)) (node (lf 6241869909) (lf 1035947768177016922) (lf 6241869909) (lf 6241869909)) (node (lf 3277079) (lf 5534653800828964536328) (lf 3277079) (lf 3277079))) (node (node (lf 1812111373) (lf 1026937272333533268) (lf 1071946878650482724) (lf 1812111373)) (node (lf 125907571876035) (lf 1026943867054456884) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134604255219358924836) (lf 1130525561388253192) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3211591) (lf 6493992579054663139336) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3441021) (lf 7305604284502109274124) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 125351036878872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 8412670162993851039802) (lf 16040714443) (lf 16040714443)) (node (lf 679987) (lf 1103472079396962336) (lf 679987) (lf 679987))) (node (node (lf 94567463469188) (lf 100059182432267) (lf 8191075026037589147668) (lf 94567463469188)) (node (lf 16040452263) (lf 94563100688428) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 116555346772044) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056381) (lf 1103489672657010736) (lf 2056381) (lf 2056381))) (node (node (lf 83418980840614172431630340) (lf 1035930178205564986) (lf 7231844337501482516506) (lf 83418980840614172431630340)) (node (lf 12685107373) (lf 9372062976718496792620) (lf 12685107373) (lf 12685107373)) (node (lf 12913153249393756454942) (lf 1035953265735155812) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178785) (lf 6051198663690790535176) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 1035947770123173978) (lf 1071947978162110502) (lf 6375596059)) (node (lf 12027736546106405347334) (lf 8043618185729653817398) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 108203214782563847118798918) (lf 1130500272888872972) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490125) (lf 747672311913824264) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 100064886702104) (lf 738667311682322444) (lf 10000375941)) (node (lf 58827831877675) (lf 1008908577555300376) (lf 58827831877675) (lf 58827831877675)) (node (lf 1745107) (lf 9150611983537613340730) (lf 1745107) (lf 1745107)) (node (lf 1728691) (lf 1130494776941264932) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 123154362794036) (lf 7453250299084138692628) (lf 1433735)) (node (lf 3959840803) (lf 9150404810258172526636) (lf 3959840803) (lf 3959840803)) (node (lf 15101272265) (lf 1117019159478976588) (lf 15101272265) (lf 15101272265)) (node (lf 1148555360443678942) (lf 138004682702958) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 819742003734659206) (lf 954873077803057163) (lf 972862188887408666) (lf 819742003734659206)) (node (lf 12617973936) (lf 1116994970222805044) (lf 12617973936) (lf 12617973936)) (node (lf 9371954918371161129118) (lf 16845283390) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3440941) (lf 828744803935240200) (lf 3440941) (lf 3440941))) (node (node (lf 6509830161) (lf 1117015861950873696) (lf 1071965575314260038) (lf 6509830161)) (node (lf 57730333745161) (lf 954863182198439990) (lf 57730333745161) (lf 57730333745161)) (node (lf 57731273498697) (lf 1103478675661520916) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490139) (lf 972878683709308936) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 123154631229464) (lf 972854492306014220) (lf 1122313)) (node (lf 24741897609229) (lf 125351037075480) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330785989) (lf 8043735289215570313288) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114800375) (lf 137999715991588) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187981) (lf 900819990360948790) (lf 891794097059708948) (lf 1187981)) (node (lf 65425170161703) (lf 9150485875051465343020) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357895706) (lf 1026937270387376212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178761) (lf 1130525565549002822) (lf 3178761) (lf 3178761))) (node (node (lf 3959644179) (lf 119856096297036) (lf 828753601907441700) (lf 3959644179)) (node (lf 13624729795) (lf 7114162228) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1130494775062216712) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 7305604282303086018568) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 126453166194790) (lf 12013838499) (lf 12013838499)) (node (lf 50032947060803) (lf 981884781439172662) (lf 50032947060803) (lf 50032947060803)) (node (lf 13355992207350703931434) (lf 1130488178931875862) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3539301) (lf 8191264170624869285896) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 5682272791614206427148) (lf 1335429)) (node (lf 125355399856260) (lf 1008900880973791256) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 8412616119798322495546) (lf 5302214727) (lf 5302214727)) (node (lf 1958065) (lf 765696606900404250) (lf 1958065) (lf 1958065))) (node (node (lf 1663115) (lf 900814492802809900) (lf 7453178241490100633620) (lf 1663115)) (node (lf 4228259887) (lf 125351439925272) (lf 4228259887) (lf 4228259887)) (node (lf 14967005383) (lf 9150611991234194735176) (lf 14967005383) (lf 14967005383)) (node (lf 136905573990584) (lf 138001058709546) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12013756563) (lf 900822189115768890) (lf 6494019608349008805910) (lf 12013756563)) (node (lf 34638576050203) (lf 8412724198492798189612) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321741) (lf 1144034160576118874) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 6124949611188743929864) (lf 3424537) (lf 3424537))) (node (node (lf 10478164982626674442252) (lf 1035944469373550603) (lf 101166210334758) (lf 10478164982626674442252)) (node (lf 125907571875973) (lf 1144037459110920244) (lf 125907571875973) (lf 125907571875973)) (node (lf 1099008066820260004) (lf 1103463281961631756) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342663) (lf 7453223270889304653832) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 3359103) (lf 6051252709085342334988) (lf 2483101701)) (node (lf 3288653833) (lf 139646432870424) (lf 3288653833) (lf 3288653833)) (node (lf 15101190345) (lf 8412697184591615311930) (lf 15101190345) (lf 15101190345)) (node (lf 2007267) (lf 1103478676466827296) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 102263909990452) (lf 6493992585651732906004) (lf 647199)) (node (lf 1369121227842879504) (lf 1026915279751774252) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 48933972287513) (lf 1026940568519524428) (lf 48933972287513) (lf 48933972287513)) (node (lf 1941725) (lf 1130514568956166192) (lf 1941725) (lf 1941725))) (node (node (lf 116558232961156) (lf 102263910383674) (lf 720660609754202138) (lf 116558232961156)) (node (lf 69823216705591) (lf 981884780365135924) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321435) (lf 1144039658134257764) (lf 15101321435) (lf 15101321435)) (node (lf 3227943) (lf 828743704423596040) (lf 3227943) (lf 3227943))) (node (node (lf 10805829787) (lf 1117012563415990362) (lf 101166479114282) (lf 10805829787)) (node (lf 15503843527) (lf 837769593363054646) (lf 15503843527) (lf 15503843527)) (node (lf 127008828350631) (lf 1130514566540247052) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 765686707604766728) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 109960223064088) (lf 7305658327697637818380) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1116994970222805016) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 9371981919621785370682) (lf 1794259) (lf 1794259)) (node (lf 958549) (lf 1130500274499485732) (lf 958549) (lf 958549))) (node (node (lf 1695919) (lf 126450682724363) (lf 7969786154746709934100) (lf 1695919)) (node (lf 12282388627) (lf 8264979109117012951084) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930389) (lf 1144050653250650188) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162371) (lf 138003205521470) (lf 3162371) (lf 3162371))) (node (node (lf 18143619768329) (lf 1008916277022687304) (lf 828753601639006240) (lf 18143619768329)) (node (lf 103366442483872) (lf 981894675969933364) (lf 103366442483872) (lf 103366442483872)) (node (lf 12986944728738600517664) (lf 1103458883646619656) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211569) (lf 7453160220494521352200) (lf 3211569) (lf 3211569))) (node (node (lf 123156108132496) (lf 1144037459110920203) (lf 130854232637544) (lf 123156108132496)) (node (lf 110514274869385) (lf 100062672289846) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274569) (lf 137998641905684) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 999873890375680008) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4899086345) (lf 126450682494987) (lf 6272568606372032331796) (lf 4899086345)) (node (lf 1351104630041640972) (lf 1008922871206674456) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311307415701) (lf 954873079279550536) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 1103478676869480486) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879587985) (lf 954863185889493046) (lf 972858890352525332) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 1026915279751970860) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733439131) (lf 9150621005030519259220) (lf 121510733439131) (lf 121510733439131)) (node (lf 3326217) (lf 1130522267282505802) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 125351037075467) (lf 765702103586127908) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 1008922871206674484) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 134702523547656) (lf 15504023779) (lf 15504023779)) (node (lf 3506491) (lf 693629116385280008) (lf 3506491) (lf 3506491))) (node (node (lf 15235080355) (lf 1144040758250029158) (lf 15235080355) (lf 15235080355)) (node (lf 58829979607107) (lf 8486511180285328752694) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906676909) (lf 1130493676490096662) (lf 15906676909) (lf 15906676909)) (node (lf 3359083) (lf 5534689831825006821388) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 6272559594774731063308) (lf 548869)) (node (lf 3557072931) (lf 136348770959466) (lf 3557072931) (lf 3557072931)) (node (lf 981897982089117834) (lf 9371972910223507357750) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438324303) (lf 137998776123414) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 900799099506311300) (lf 136347495104523) (lf 7969669061156398088212) (lf 900799099506311300)) (node (lf 130303739125925) (lf 1144030862041055256) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 8486484168583169130568) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023607) (lf 137999849865254) (lf 2023607) (lf 2023607))) (node (node (lf 1812111379) (lf 1008906381418037302) (lf 7969687076654419230742) (lf 1812111379)) (node (lf 100617327796375) (lf 8265096202707324796972) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675210) (lf 8412724223781565628506) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260687) (lf 138003205652568) (lf 3260687) (lf 3260687))) (node (node (lf 981871590588432522) (lf 136348502523980) (lf 972878685588357156) (lf 981871590588432522)) (node (lf 55530505183301) (lf 1144030862041055284) (lf 55530505183301) (lf 55530505183301)) (node (lf 1035953273856082082) (lf 1130511267736879112) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3309887) (lf 7305631303900850290696) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3506553) (lf 6051225687487578062860) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 100059182432280) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 981886979388571706) (lf 7449862223) (lf 7449862223)) (node (lf 974931) (lf 1130511268944838682) (lf 974931) (lf 974931))) (node (node (lf 5167489029) (lf 1008900883859898412) (lf 6272613642368306118676) (lf 5167489029)) (node (lf 7449468967) (lf 1144040757645852696) (lf 7449468967) (lf 7449468967)) (node (lf 1108007568621060294) (lf 1117002666804592712) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 1007675) (lf 1103500667370799146) (lf 1007675) (lf 1007675))) (node (node (lf 5704425491) (lf 954865384912748602) (lf 999881586957074454) (lf 5704425491)) (node (lf 102816351084699) (lf 1026915280154820652) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305051) (lf 9371972933313251541088) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 7453115184498247565320) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 999900283486847014) (lf 1302559)) (node (lf 8412670170696942895236) (lf 126450951569460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65428391796839) (lf 1103472078054785036) (lf 65428391796839) (lf 65428391796839)) (node (lf 3244363) (lf 6494001586253917896712) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 3539327) (lf 7305631306099873546252) (lf 2483200005)) (node (lf 7046733833) (lf 100062672109592) (lf 7046733833) (lf 7046733833)) (node (lf 1646737) (lf 8412724206189379584058) (lf 1646737) (lf 1646737)) (node (lf 2023635) (lf 1130514567882424352) (lf 2023635) (lf 2023635))) (node (node (lf 1302673) (lf 9328754740) (lf 738671709728833556) (lf 1302673)) (node (lf 1450129) (lf 7379517379178834346028) (lf 1450129) (lf 1450129)) (node (lf 66526426767385) (lf 1117015860944044108) (lf 66526426767385) (lf 66526426767385)) (node (lf 69826975227999) (lf 134701986414640) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 30238650343447) (lf 1144016568389681163) (lf 828755800259641370) (lf 30238650343447)) (node (lf 11732696719070832476190) (lf 1144014369366392884) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101321375) (lf 137997837049864) (lf 15101321375) (lf 15101321375)) (node (lf 3522857) (lf 7969660047360073564168) (lf 3522857) (lf 3522857))) (node (node (lf 14966579351) (lf 1144034161448697946) (lf 882802290967740464) (lf 14966579351)) (node (lf 40136939708425) (lf 8043681236124437119030) (lf 40136939708425) (lf 40136939708425)) (node (lf 1108016365720846534) (lf 1130488178797658132) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3227993) (lf 828759097586614280) (lf 3227993) (lf 3227993)))) (node (node (node (lf 188423) (lf 116553869885451) (lf 765688909446594572) (lf 188423)) (node (lf 783720904639398026) (lf 1008916274136809496) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 981894675969966152) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1103490771363348516) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 136347495333899) (lf 101165002719252) (lf 3288473613)) (node (lf 1387172460461703188) (lf 900814488574951468) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52233044189211) (lf 9371927890719907987540) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293443) (lf 1103490773510832196) (lf 3293443) (lf 3293443))) (node (node (lf 48929945329673) (lf 109958276907019) (lf 909828290536620064) (lf 48929945329673)) (node (lf 5570617411) (lf 1117002666804314164) (lf 5570617411) (lf 5570617411)) (node (lf 123710025179297) (lf 1130485978969063432) (lf 123710025179297) (lf 123710025179297)) (node (lf 3424565) (lf 5903651732698609958920) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 125353386131556) (lf 8781560015069509140550) (lf 2886000675)) (node (lf 13490495625) (lf 8412670160794827784246) (lf 13490495625) (lf 13490495625)) (node (lf 61030076801099) (lf 1130522263658627092) (lf 61030076801099) (lf 61030076801099)) (node (lf 3514795) (lf 882780300735184904) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 7231790286609372577804) (lf 286739)) (node (lf 55528894341157) (lf 1144050653854679160) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 1116992771199942710) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114718439) (lf 1130525562327777302) (lf 17114718439) (lf 17114718439))) (node (node (lf 106507) (lf 139647305891864) (lf 6051225691885624573972) (lf 106507)) (node (lf 8707655931444491223180) (lf 1144034160575987736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352151) (lf 8412724213885960978504) (lf 14564352151) (lf 14564352151)) (node (lf 1693419988264583272) (lf 1130522264866586662) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10134659219) (lf 1035927979182309430) (lf 7305631311597431685142) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 9150539918246993887276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956382669815962) (lf 1026940568922259546) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162391) (lf 1130534363252768862) (lf 3162391) (lf 3162391))) (node (node (lf 2214813717) (lf 981901276328181844) (lf 882795693897973796) (lf 2214813717)) (node (lf 97926090784102505085681668) (lf 119853881704500) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13134604255219359170596) (lf 1103500665089097736) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3195205) (lf 8781370829800298774536) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335443) (lf 3375485) (lf 828747003226963980) (lf 1335443)) (node (lf 1035923583015338118) (lf 116553870114840) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1958095) (lf 1116994970222952506) (lf 1958095) (lf 1958095)) (node (lf 1007667) (lf 1130525562596212762) (lf 1007667) (lf 1007667))) (node (node (lf 774698310208405636) (lf 1116987273641295883) (lf 7305631310497920057364) (lf 774698310208405636)) (node (lf 16040468655) (lf 819749693805723692) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568620961942) (lf 1008922871206674508) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 208915397509212) (lf 1130534359763107882) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 3556941829) (lf 1008908580172857402) (lf 6272613645666841002010) (lf 3556941829)) (node (lf 9224218816401005428890) (lf 9371981911925203976236) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 1117015860944126048) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 5534689829625983565832) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 1008926169741606923) (lf 7453376409769309945894) (lf 6375612447)) (node (lf 12027628456416746422278) (lf 139646433312820) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 56631493189671) (lf 1103475376589717516) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375437) (lf 7305658325498614562824) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 9060122648) (lf 6272631652368769122316) (lf 10000343173)) (node (lf 1333122667527847944) (lf 102259682131992) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 6107603027) (lf 9371954898024021098554) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 137999447556128) (lf 2056371) (lf 2056371))) (node (node (lf 1433739) (lf 119855827861556) (lf 747678908983590932) (lf 1433739)) (node (lf 3557187619) (lf 8412535047308448284716) (lf 3557187619) (lf 3557187619)) (node (lf 15101272277) (lf 1117018059967332428) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902529118) (lf 138003206307928) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256632915856606773254) (lf 109960491532360) (lf 909828290133966874) (lf 10256632915856606773254)) (node (lf 12685090977) (lf 1008908577555300404) (lf 12685090977) (lf 12685090977)) (node (lf 14967070879) (lf 137999716098084) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 5903633718300100444168) (lf 3309867) (lf 3309867))) (node (node (lf 6509830175) (lf 123154362876000) (lf 909834889216999492) (lf 6509830175)) (node (lf 57730333745221) (lf 900819988146356278) (lf 57730333745221) (lf 57730333745221)) (node (lf 1108016365720617126) (lf 1103473178103300116) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391835) (lf 8781442887394336833544) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 119856096296984) (lf 882782499758440460) (lf 1237127)) (node (lf 1417261) (lf 1117002666804314136) (lf 1417261) (lf 1417261)) (node (lf 102762974726246480931749908) (lf 109958276939848) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800679) (lf 1130525563267301412) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 837769590141796363) (lf 7453376399873705295892) (lf 9731940489)) (node (lf 34638307680295) (lf 8412616112101741101100) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 9150593983432754987092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3416479) (lf 134703328591940) (lf 3416479) (lf 3416479))) (node (node (lf 10330573015638421438472) (lf 1144024265575612488) (lf 972865487422292000) (lf 10330573015638421438472)) (node (lf 13624713411) (lf 123151745384500) (lf 13624713411) (lf 13624713411)) (node (lf 15101304993) (lf 1103472077786349576) (lf 15101304993) (lf 15101304993)) (node (lf 3359031) (lf 6493947543058389352456) (lf 3359031) (lf 3359031))) (node (node (lf 6644129827) (lf 1144039658738401380) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 8265123229802647207990) (lf 1663051) (lf 1663051)) (node (lf 13355992209000575549514) (lf 137998642249748) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3424613) (lf 8191246156226359771144) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1106053) (lf 3473779) (lf 8191020978444014092300) (lf 1106053)) (node (lf 94569074278532) (lf 837764092583575576) (lf 94569074278532) (lf 94569074278532)) (node (lf 12249052438445024641036) (lf 7822320309438543102010) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 17114718383) (lf 1130491477735243802) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155211) (lf 837764092583575563) (lf 693635710636474388) (lf 1155211)) (node (lf 1433647) (lf 1117015860944044056) (lf 1433647) (lf 1433647)) (node (lf 16577667271) (lf 9371954905720602493000) (lf 16577667271) (lf 16577667271)) (node (lf 136905708437720) (lf 1130534359494672422) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10403111059) (lf 1116992771199516683) (lf 6493992586751244533782) (lf 10403111059)) (node (lf 16644513974) (lf 981879283881033772) (lf 16644513974) (lf 16644513974)) (node (lf 6241869901) (lf 9150621008329054142554) (lf 6241869901) (lf 6241869901)) (node (lf 3293463) (lf 5682227753418909384712) (lf 3293463) (lf 3293463))) (node (node (lf 6241345549) (lf 1026937269984591883) (lf 828755801064947750) (lf 6241345549)) (node (lf 125908377182403) (lf 1035951066443415604) (lf 125908377182403) (lf 125908377182403)) (node (lf 130307497681061) (lf 134699302060040) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227975) (lf 828752500516749320) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3473789) (lf 7453178237092054122508) (lf 1089541)) (node (lf 3288653861) (lf 126450682724376) (lf 3288653861) (lf 3288653861)) (node (lf 14966972615) (lf 954865382698156090) (lf 14966972615) (lf 14966972615)) (node (lf 111830139851395718072385586) (lf 1130493677161185312) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 253969) (lf 100064886702132) (lf 720657311219318804) (lf 253969)) (node (lf 1071953480082866342) (lf 954857684640104492) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 66526963769429) (lf 1117009263874179148) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 1130511270421233712) (lf 2007277) (lf 2007277))) (node (node (lf 10000416900) (lf 102261695397895) (lf 7305631313796454940698) (lf 10000416900)) (node (lf 1548461) (lf 900819985864507444) (lf 1548461) (lf 1548461)) (node (lf 105785658228184424664121374) (lf 9150621013826612281444) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3244321) (lf 6124985639985762959368) (lf 3244321) (lf 3244321))) (node (node (lf 4228112407) (lf 1035947770391609434) (lf 7969786166841337839658) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 8264979114614571089974) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798886) (lf 137998105034764) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3539277) (lf 8781397851398063046664) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074117765) (lf 102263641554968) (lf 8781388846397831544844) (lf 11074117765)) (node (lf 58827831894059) (lf 1026922976333217816) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698586323) (lf 9371972912422530613306) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 1103475378200330276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695879) (lf 123154631229492) (lf 7969759133148945661972) (lf 1695879)) (node (lf 3959840787) (lf 9371765739143089799212) (lf 3959840787) (lf 3959840787)) (node (lf 16711950553) (lf 1144040757645852748) (lf 16711950553) (lf 16711950553)) (node (lf 140204511772910) (lf 138001863180350) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 18143619768341) (lf 954873081494143048) (lf 7231862355198526914592) (lf 18143619768341)) (node (lf 12617973920) (lf 1144016568389681204) (lf 12617973920) (lf 12617973920)) (node (lf 1843297) (lf 138002266234954) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 675614715057192968) (lf 3457325) (lf 3457325))) (node (node (lf 10625756950164884619280) (lf 1117015860944044043) (lf 111063023288394) (lf 10625756950164884619280)) (node (lf 12101532535098123517960) (lf 1008906378532192310) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7047274597) (lf 1130500273425743892) (lf 7047274597) (lf 7047274597)) (node (lf 3539291) (lf 101164197412872) (lf 3539291) (lf 3539291)))) (node (node (node (lf 40133852209157) (lf 125353386082328) (lf 5682272796012252938260) (lf 40133852209157)) (node (lf 26941055082509) (lf 7114162200) (lf 26941055082509) (lf 26941055082509)) (node (lf 117112149942421) (lf 8265096218100487585864) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130791) (lf 1103512761596231716) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715081) (lf 100064886882358) (lf 7969903248337021779988) (lf 10805715081)) (node (lf 65425170161687) (lf 9371846803936382615596) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584816600607743361050) (lf 9150611997831264501844) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211529) (lf 134703462809670) (lf 3211529) (lf 3211529))) (node (node (lf 6107127827) (lf 123154362794060) (lf 747687705076613156) (lf 6107127827)) (node (lf 14161600707) (lf 136347495530548) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 1130496974085505032) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 7453178234893030866952) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 1117019160485757030) (lf 15235063971) (lf 15235063971)) (node (lf 58829040083011) (lf 9150566945342316298294) (lf 58829040083011) (lf 58829040083011)) (node (lf 109412288176132714901618730) (lf 1103469879702585366) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359079) (lf 909801898499457032) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1597573) (lf 3408249) (lf 6051207673089068548108) (lf 1597573)) (node (lf 1026915284114751620) (lf 1026915279751708696) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 8486403096093294919738) (lf 6375989323) (lf 6375989323)) (node (lf 1941681) (lf 1130496975293464602) (lf 1941681) (lf 1941681))) (node (node (lf 1155085) (lf 94563100622859) (lf 7969687075554907602964) (lf 1155085)) (node (lf 3154468903) (lf 1117018059967332376) (lf 3154468903) (lf 3154468903)) (node (lf 14967005335) (lf 9371972920119112007752) (lf 14967005335) (lf 14967005335)) (node (lf 2056315) (lf 138000118300714) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 900822189384204346) (lf 828755799991205910) (lf 14161240211)) (node (lf 32439015923739) (lf 1008900881645305900) (lf 32439015923739) (lf 32439015923739)) (node (lf 794717) (lf 9372063002007264231514) (lf 794717) (lf 794717)) (node (lf 3490073) (lf 6272523563778688778248) (lf 3490073) (lf 3490073))) (node (node (lf 1279072873855795220) (lf 116555346771979) (lf 882806693175001126) (lf 1279072873855795220)) (node (lf 125908377182341) (lf 1035953265466703924) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 1130484879725854732) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408201) (lf 8191093033839028895752) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630585349) (lf 3383707) (lf 6125039685380314759180) (lf 4630585349)) (node (lf 7046832167) (lf 837769590141796376) (lf 7046832167) (lf 7046832167)) (node (lf 1695945) (lf 8486484160886587736122) (lf 1695945) (lf 1695945)) (node (lf 2007251) (lf 1130500274231050272) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 109960223064116) (lf 828752501322055700) (lf 647215)) (node (lf 11879702701) (lf 1035922479140732972) (lf 11879702701) (lf 11879702701)) (node (lf 66526426865689) (lf 1117012562409111628) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941693) (lf 1103500667773452336) (lf 1941693) (lf 1941693))) (node (node (lf 116558232961156) (lf 1116994971229945914) (lf 6272631660065350516762) (lf 116558232961156)) (node (lf 69823216705583) (lf 1008906378532012084) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025195727) (lf 9372063007504822370404) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260711) (lf 666607515802435592) (lf 3260711) (lf 3260711))) (node (node (lf 10805829783) (lf 1117012562409111563) (lf 909820590197129258) (lf 10805829783)) (node (lf 8486430125394151096454) (lf 9150422830154240180278) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941383) (lf 1130525561656688652) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473749) (lf 7231889363602151653384) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 109960491499544) (lf 747674510937079820) (lf 13221798021)) (node (lf 90068884532267570048622602) (lf 1144016568389681176) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728707) (lf 1116994970223198266) (lf 1728707) (lf 1728707)) (node (lf 958517) (lf 134702523777060) (lf 958517) (lf 958517))) (node (node (lf 7600842271574581133446) (lf 9060565044) (lf 792714905257377812) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 8412553061706957799468) (lf 12550824099) (lf 12550824099)) (node (lf 136903762026697) (lf 8265123246295321624660) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195139) (lf 138003608223806) (lf 3195139) (lf 3195139))) (node (node (lf 48930482233367) (lf 1026930675532202056) (lf 7305658338692754096160) (lf 48930482233367)) (node (lf 1597507) (lf 1008916274136809524) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348640) (lf 1130480481410842632) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3244337) (lf 7969669054559328321544) (lf 3244337) (lf 3244337))) (node (node (lf 1335331) (lf 1144037459983581280) (lf 118754235842622) (lf 1335331)) (node (lf 14564270279) (lf 1116992771199696950) (lf 14564270279) (lf 14564270279)) (node (lf 66527500738633) (lf 1103490770289606676) (lf 66527500738633) (lf 66527500738633)) (node (lf 3342687) (lf 1071931485487349768) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4899151881) (lf 7113736199) (lf 6493929535256949604372) (lf 4899151881)) (node (lf 1351106279510409228) (lf 1026937269984591896) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121510330671253) (lf 9150539933640156676168) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089207) (lf 1130500274633703462) (lf 2089207) (lf 2089207))) (node (node (lf 1319057) (lf 981884780365135883) (lf 999880488116797460) (lf 1319057)) (node (lf 101717107957927) (lf 1035922479140929580) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733373595) (lf 9371981933915436531796) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 1130525565817438282) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 126452897726540) (lf 828759099465662500) (lf 102815008776339)) (node (lf 1613893) (lf 1026937269984591924) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 138001058430984) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 6125039683181291503624) (lf 3522875) (lf 3522875))) (node (node (lf 12013887651) (lf 1144040757645852683) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 1008906379203444790) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 1130494776001740822) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 5682263784414951669772) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 155659) (lf 3211631) (lf 6493920523659648335884) (lf 155659)) (node (lf 3557138469) (lf 139647037456490) (lf 3557138469) (lf 3557138469)) (node (lf 113263322349706) (lf 1035927976967716918) (lf 113263322349706) (lf 113263322349706)) (node (lf 69826438291535) (lf 1130512368188047382) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 109960357789828) (lf 136348770959384) (lf 8191029990041315360788) (lf 109960357789828)) (node (lf 97318390243469) (lf 1026940568519524376) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834291348) (lf 981894677043822664) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 1130511269750145062) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 1026920779659116598) (lf 8191048005539336503318) (lf 1812127763)) (node (lf 828762948696850582) (lf 8412670155297269645356) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675162) (lf 8486511200076538052698) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293455) (lf 1130534362850115672) (lf 3293455) (lf 3293455))) (node (node (lf 981886983952621706) (lf 136347495530507) (lf 101166076461092) (lf 981886983952621706)) (node (lf 55531042054213) (lf 1008926169741606964) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 1103490769484300296) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7453205256490795139080) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3539321) (lf 6125012663782550487052) (lf 1204363)) (node (lf 127005875298467) (lf 102258474123288) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695947) (lf 1008908577555447866) (lf 1695947) (lf 1695947)) (node (lf 974899) (lf 1130512368456482842) (lf 974899) (lf 974899))) (node (node (lf 5167751181) (lf 1026915279751708683) (lf 828750302298767380) (lf 5167751181)) (node (lf 7449600047) (lf 136347495776280) (lf 7449600047) (lf 7449600047)) (node (lf 999917878626533526) (lf 1144024264971468872) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 2089211) (lf 1130522265135022122) (lf 2089211) (lf 2089211))) (node (node (lf 3556974613) (lf 981886982408585274) (lf 972859989864153110) (lf 3556974613)) (node (lf 1126003273486450858) (lf 9150611975841031946284) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14832853205) (lf 1035951066711900256) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 7969624018563054534664) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 1144030862041055243) (lf 101166210678822) (lf 2214846491)) (node (lf 1026937276495052932) (lf 1117019159478976564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61029942616135) (lf 738667312957390860) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260747) (lf 828753600028393480) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630683653) (lf 9059893259) (lf 7453205258689818394636) (lf 4630683653)) (node (lf 7046832137) (lf 1116992771199516696) (lf 7046832137) (lf 7046832137)) (node (lf 1843345) (lf 8486511182484352008250) (lf 1843345) (lf 1843345)) (node (lf 2023603) (lf 1130522264463933472) (lf 2023603) (lf 2023603))) (node (node (lf 1433745) (lf 116557292929076) (lf 6494001592850987663380) (lf 1433745)) (node (lf 1466419) (lf 819749695282135084) (lf 1466419) (lf 1466419)) (node (lf 12691792317210304249880) (lf 1144037459110920268) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 69826975227967) (lf 138000521297968) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 84022336846697872777953286) (lf 1144016569262653498) (lf 7305703371390492999706) (lf 84022336846697872777953286)) (node (lf 11732696719070564040734) (lf 900822184887795764) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202833862815) (lf 137998105485324) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 8191020976244990836744) (lf 3195179) (lf 3195179))) (node (node (lf 999887088878043286) (lf 1026943869403299936) (lf 972874283515314224) (lf 999887088878043286)) (node (lf 57730333745223) (lf 8265042165009354391606) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108016365720846502) (lf 1130491477332590612) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277145) (lf 7231916385199915925512) (lf 3277145) (lf 3277145)))) (node (node (node (lf 319495) (lf 116557561364504) (lf 7969786150348663422988) (lf 319495)) (node (lf 837765199746654346) (lf 1026930672914726936) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933972254741) (lf 1008916274136842312) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523817079) (lf 1130512369127571492) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 136348770959412) (lf 972858889278570516) (lf 2214731785)) (node (lf 11363716796102272647188) (lf 7822320301741961707564) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 51133398212635) (lf 8412724220483030745172) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 1130514570298343492) (lf 3318163) (lf 3318163))) (node (node (lf 48930482233353) (lf 109960491778120) (lf 891800691847708704) (lf 48930482233353)) (node (lf 5570650179) (lf 1144024264971190324) (lf 5570650179) (lf 5570650179)) (node (lf 15101321377) (lf 1130488177992351752) (lf 15101321377) (lf 15101321377)) (node (lf 3473717) (lf 6051225685288554807304) (lf 3473717) (lf 3473717))) (node (node (lf 3422871587) (lf 125351439925259) (lf 972886378143219782) (lf 3422871587)) (node (lf 119310502109321) (lf 8486457137089800208438) (lf 119310502109321) (lf 119310502109321)) (node (lf 61030076801067) (lf 1103503964429336596) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539297) (lf 8781532959386884407304) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 7305577262904345001996) (lf 548883)) (node (lf 88255274414894044026257412) (lf 1144050653250650123) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 42336231399437) (lf 1144014369366818870) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 134700241584150) (lf 16040911055) (lf 16040911055))) (node (node (lf 221195) (lf 94567328546860) (lf 6125012668180596998164) (lf 221195)) (node (lf 8707709976289488486540) (lf 1026943867054456856) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14967054535) (lf 8486511190180933402696) (lf 14967054535) (lf 14967054535)) (node (lf 1693419988264583256) (lf 1130525563401519142) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10403094675) (lf 100064618692662) (lf 7969714098252183502870) (lf 10403094675)) (node (lf 1107986675685179542) (lf 9371900847131911159852) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 9150612001129799385178) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 138004682096744) (lf 3211543) (lf 3211543))) (node (node (lf 2214813709) (lf 1008922873824018516) (lf 972867686445547556) (lf 2214813709)) (node (lf 97926681115941660810297348) (lf 1117012562409111604) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678058756990325784612) (lf 1130522262853320712) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3342661) (lf 6125057697579801018376) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3391869) (lf 693631312589963276) (lf 1597587)) (node (lf 1035927981061849222) (lf 119852807651352) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 1144016568389828666) (lf 13893198023) (lf 13893198023)) (node (lf 811091) (lf 137999044902938) (lf 811091) (lf 811091))) (node (node (lf 79174300680324) (lf 1116987274916986924) (lf 7453205263087864905748) (lf 79174300680324)) (node (lf 11745452199) (lf 837764092583641132) (lf 11745452199) (lf 11745452199)) (node (lf 1108007568218308758) (lf 1026937269984591948) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2056429) (lf 134701986070576) (lf 2056429) (lf 2056429))) (node (node (lf 5704425477) (lf 1008908580441292858) (lf 828750302701420570) (lf 5704425477)) (node (lf 1126002723126591642) (lf 1116987273641803820) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 1144037459111002208) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 5682263782215928414216) (lf 3490077) (lf 3490077))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 8781559997477323096102) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1144050653250650164) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 1130496974353940492) (lf 65428391780423) (lf 65428391780423)) (node (lf 3440973) (lf 7453232278088559411208) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 9328558104) (lf 7453223273088327909388) (lf 11074084997)) (node (lf 1400875) (lf 954865381221548056) (lf 1400875) (lf 1400875)) (node (lf 6107586627) (lf 8486529196882861523002) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 1130534359092019232) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 119852807651339) (lf 6494019607249497178132) (lf 1695883)) (node (lf 3557187603) (lf 8486322023603420708908) (lf 3557187603) (lf 3557187603)) (node (lf 14564368585) (lf 1144039658134208588) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544902529086) (lf 16443179112) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12282159251) (lf 954873077803057159) (lf 101165405372442) (lf 12282159251)) (node (lf 12685025441) (lf 1026922976333217844) (lf 12685025441) (lf 12685025441)) (node (lf 17114587343) (lf 138000118751274) (lf 17114587343) (lf 17114587343)) (node (lf 3375405) (lf 6124994647185017716744) (lf 3375405) (lf 3375405))) (node (node (lf 2214797329) (lf 123152416636939) (lf 909835988728627270) (lf 2214797329)) (node (lf 48933166948361) (lf 9150485880549023481910) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 1130494775867523092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3440987) (lf 101164197068808) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 123154362794008) (lf 891789699013197836) (lf 1368199)) (node (lf 26941055131685) (lf 1144024264971190296) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400518164) (lf 1117002666804346952) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 134701181108260) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 837769595577647158) (lf 7969885233938512265236) (lf 10805715085)) (node (lf 34638307680279) (lf 8486403088396713525292) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357961290) (lf 9371954912317672259668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3514795) (lf 1130534361507938372) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 1144024264971190283) (lf 999887085186564128) (lf 1269787)) (node (lf 14161584323) (lf 125351037075508) (lf 14161584323) (lf 14161584323)) (node (lf 15101272225) (lf 1130493675550572552) (lf 15101272225) (lf 15101272225)) (node (lf 3408183) (lf 828747002958528520) (lf 3408183) (lf 3408183))) (node (node (lf 11208532131) (lf 1144039658134208523) (lf 11208532131) (lf 11208532131)) (node (lf 50033081294923) (lf 8412697182392592056374) (lf 50033081294923) (lf 50033081294923)) (node (lf 13355992209000575549482) (lf 1103512760522489876) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3457381) (lf 891787499989942280) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1138821) (lf 3506547) (lf 666609717644263436) (lf 1138821)) (node (lf 125355869642914) (lf 900814488306286616) (lf 125355869642914) (lf 125355869642914)) (node (lf 1495245658989821964) (lf 8043681238323460374586) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 1144045712428351662) (lf 1130493676758532122) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269899) (lf 837764098019508268) (lf 7231817312605183361044) (lf 1269899)) (node (lf 3288719403) (lf 1144037459110920216) (lf 3288719403) (lf 3288719403)) (node (lf 14564253847) (lf 8486529204579442917448) (lf 14564253847) (lf 14564253847)) (node (lf 136905708437688) (lf 1103478677137915946) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 12013723795) (lf 1116992772475125814) (lf 738672809240461334) (lf 12013723795)) (node (lf 1531963) (lf 9150566939844758159404) (lf 1531963) (lf 1531963)) (node (lf 761947) (lf 9371981937213971415130) (lf 761947) (lf 761947)) (node (lf 3326231) (lf 5903588682303826657288) (lf 3326231) (lf 3326231))) (node (node (lf 2214764557) (lf 1026937272601968724) (lf 828759099599880230) (lf 2214764557)) (node (lf 125908377215173) (lf 123152416636980) (lf 125908377215173) (lf 125908377215173)) (node (lf 125909316706469) (lf 137997836943368) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260743) (lf 738665109840494600) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3506557) (lf 7969687071156861091852) (lf 872488965)) (node (lf 2617548809) (lf 7113965592) (lf 2617548809) (lf 2617548809)) (node (lf 16040714439) (lf 9371900854828492554298) (lf 16040714439) (lf 16040714439)) (node (lf 2023669) (lf 1130494776672829472) (lf 2023669) (lf 2023669))) (node (node (lf 385041) (lf 102263641554996) (lf 6125057704176870785044) (lf 385041)) (node (lf 1450033) (lf 981879282806980652) (lf 1450033) (lf 1450033)) (node (lf 53332287332377) (lf 1144030862041055308) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007261) (lf 1103490772168654896) (lf 2007261) (lf 2007261))) (node (node (lf 116558232961156) (lf 102263641948218) (lf 7453205266386399789082) (lf 116558232961156)) (node (lf 34638576148527) (lf 100060658843700) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357932668928030) (lf 9371981942711529554020) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3277089) (lf 6272559592575707807752) (lf 3277089) (lf 3277089))) (node (node (lf 6375596055) (lf 119853881704455) (lf 792726999885283370) (lf 6375596055)) (node (lf 15503794375) (lf 8412553067204515938358) (lf 15503794375) (lf 15503794375)) (node (lf 131407143526599) (lf 1130511268005314572) (lf 131407143526599) (lf 131407143526599)) (node (lf 3375445) (lf 6494019600652427411464) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 102258473893899) (lf 6494001588452941152268) (lf 13221601413)) (node (lf 58827831861283) (lf 1035930175722176536) (lf 58827831861283) (lf 58827831861283)) (node (lf 14295916739) (lf 1035930175990972474) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 1130496975964553252) (lf 991349) (lf 991349))) (node (node (lf 1433759) (lf 125351036878859) (lf 7231916391796985692180) (lf 1433759)) (node (lf 12550856883) (lf 7379535393577343860780) (lf 12550856883) (lf 12550856883)) (node (lf 16711885001) (lf 136347495776332) (lf 16711885001) (lf 16711885001)) (node (lf 140204511772894) (lf 138001997414462) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 13745439023113) (lf 981894679258415176) (lf 738678306798600224) (lf 13745439023113)) (node (lf 12617908384) (lf 109956263641140) (lf 12617908384) (lf 12617908384)) (node (lf 53332690018337) (lf 138003608412254) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506477) (lf 7231799291609604079624) (lf 3506477) (lf 3506477))) (node (node (lf 15100813471) (lf 1117015862219309152) (lf 118759604682840) (lf 15100813471)) (node (lf 13490512069) (lf 1026920777310109750) (lf 13490512069) (lf 13490512069)) (node (lf 66527500755017) (lf 138001058529300) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244383) (lf 1071957875511640072) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1677860873) (lf 125353654517784) (lf 5903633724897170210836) (lf 1677860873)) (node (lf 1351106279510458404) (lf 136347495530520) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 121510599237829) (lf 8412670170690432434248) (lf 121510599237829) (lf 121510599237829)) (node (lf 2040055) (lf 1130534359360454692) (lf 2040055) (lf 2040055))) (node (node (lf 11879456905) (lf 954863185621057590) (lf 909808495569223700) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 954857684640301100) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350171) (lf 9371972926716181774420) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 138001997692998) (lf 3227913) (lf 3227913))) (node (node (lf 6107389979) (lf 123154631229516) (lf 8781397866791225835556) (lf 6107389979)) (node (lf 15235342531) (lf 139646433067060) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 1103478674856214536) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 7969687068957837836296) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 1117019159478976523) (lf 11476983971) (lf 11476983971)) (node (lf 58829979623499) (lf 9371927874227233570870) (lf 58829979623499) (lf 58829979623499)) (node (lf 1941733) (lf 1130491477466808342) (lf 1941733) (lf 1941733)) (node (lf 3424615) (lf 972852293282758664) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1138823) (lf 3424633) (lf 6272568601973985820684) (lf 1138823)) (node (lf 125355869642884) (lf 1035922479140667416) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 900822187169611834) (lf 7449731147) (lf 7449731147)) (node (lf 15973843120) (lf 1130500273828397082) (lf 15973843120) (lf 15973843120))) (node (node (lf 24740152582149) (lf 954857688331354156) (lf 693635713455046676) (lf 24740152582149)) (node (lf 4228243499) (lf 1144039658134208536) (lf 4228243499) (lf 4228243499)) (node (lf 14161600663) (lf 1035937872572366920) (lf 14161600663) (lf 14161600663)) (node (lf 1040507) (lf 1130511270018580522) (lf 1040507) (lf 1040507))) (node (node (lf 7748434236364146507923) (lf 102263910137914) (lf 909828289865531414) (lf 7748434236364146507923)) (node (lf 11585104751532957909034) (lf 9150593961442522431532) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241820749) (lf 8486529217773582450784) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 6493884492663606050824) (lf 3522841) (lf 3522841))) (node (node (lf 1279072873855795212) (lf 116557561544788) (lf 891813892429758502) (lf 1279072873855795212)) (node (lf 1026937276696404162) (lf 125351439925300) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 9003074083391570215076) (lf 1130485979237498892) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457353) (lf 738665112659066888) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 3408255) (lf 6272613637970259607564) (lf 1409392645)) (node (lf 7046750217) (lf 900819985864507416) (lf 7046750217) (lf 7046750217)) (node (lf 1843407) (lf 981886980462428218) (lf 1843407) (lf 1843407)) (node (lf 2007219) (lf 137999447212064) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 109955995041803) (lf 7231862348601457147924) (lf 81605370723245044590002182)) (node (lf 1450159) (lf 94565113954348) (lf 1450159) (lf 1450159)) (node (lf 66526963769417) (lf 1026943867054456908) (lf 66526963769417) (lf 66526963769417)) (node (lf 1810621) (lf 1130522265537675312) (lf 1810621) (lf 1810621))) (node (node (lf 14228299908) (lf 1116994970222805003) (lf 6493992588950267789338) (lf 14228299908)) (node (lf 69823216705567) (lf 1026920777309929524) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862875) (lf 1117019159479009382) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 7231790284410349322248) (lf 3309863) (lf 3309863))) (node (node (lf 14966595743) (lf 1117012563684425818) (lf 972870984980430890) (lf 14966595743)) (node (lf 1646665) (lf 9371783759039157452854) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 137998105378828) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490133) (lf 7305676339897124077576) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7231862348606289805445) (lf 5100470283) (lf 828755799320117260) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 109956263641112) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728659) (lf 1144016568390074426) (lf 1728659) (lf 1728659)) (node (lf 2040053) (lf 138001058660388) (lf 2040053) (lf 2040053))) (node (node (lf 1187857) (lf 7113965579) (lf 101165002375188) (lf 1187857)) (node (lf 12550824083) (lf 837764095804915756) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930377) (lf 8412697198885266473044) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 16442523710) (lf 3227907) (lf 3227907))) (node (node (lf 48929945346057) (lf 1035937874518523976) (lf 7969741125347505913888) (lf 48929945346057)) (node (lf 4765294659) (lf 1026930672914726964) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323098144) (lf 1103463281693196296) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3309873) (lf 8191029983444245594120) (lf 3309873) (lf 3309873))) (node (node (lf 2617548835) (lf 1035953265466703883) (lf 7969885260326791331908) (lf 2617548835)) (node (lf 13490512009) (lf 1144014369366573110) (lf 13490512009) (lf 13490512009)) (node (lf 8121032805) (lf 1130512368053829652) (lf 8121032805) (lf 8121032805)) (node (lf 3408225) (lf 7305793433487435923464) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760533807327459983364) (lf 7113736203) (lf 828744804740546580) (lf 79791760533807327459983364)) (node (lf 97318390292645) (lf 1035944469373550616) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 9371900862525073948744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 101166210785318) (lf 17114783927) (lf 17114783927))) (node (node (lf 1450129) (lf 981884783653765174) (lf 828747003898052630) (lf 1450129)) (node (lf 101717107957911) (lf 94565114150956) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 1117009263874359380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162383) (lf 138002266128458) (lf 3162383) (lf 3162383))) (node (node (lf 120409073901723) (lf 126450682920971) (lf 7969786163542802956324) (lf 120409073901723)) (node (lf 55530505150531) (lf 1035944469373550644) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 134699301715976) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 6493974564656153624584) (lf 3211583) (lf 3211583))) (node (node (lf 15235113123) (lf 1144040758518464614) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 9150593966940080570422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 1130496975025029142) (lf 69826438324327) (lf 69826438324327)) (node (lf 3441003) (lf 5903624713299868942348) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 286731) (lf 3285391) (lf 828743704692031500) (lf 286731)) (node (lf 6778363941) (lf 139646433312779) (lf 6778363941) (lf 6778363941)) (node (lf 119860593516682) (lf 9150620988537844842550) (lf 119860593516682) (lf 119860593516682)) (node (lf 13503516619794991923246) (lf 1130514567211335702) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 109960827576454) (lf 139647037456408) (lf 675621314945531924) (lf 109960827576454)) (node (lf 6936768500368374268044) (lf 119853881704472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14967054547) (lf 9150566955237920948296) (lf 14967054547) (lf 14967054547)) (node (lf 66528440295513) (lf 1130512369261789222) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422773267) (lf 1026920777309929483) (lf 828750302432985110) (lf 3422773267)) (node (lf 1107986675685277862) (lf 8486457131592242069548) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029609626) (lf 9150593986731289870426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326223) (lf 134705073422430) (lf 3326223) (lf 3326223))) (node (node (lf 981886983751221386) (lf 136348770959436) (lf 1071957877390688292) (lf 981886983751221386)) (node (lf 55531042086981) (lf 1026940568519524404) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 1130512367248523272) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 7969714090555602108424) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3187075) (lf 6272586616372495335436) (lf 1335435)) (node (lf 127005875364007) (lf 109955995041816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695943) (lf 1035930175722324026) (lf 1695943) (lf 1695943)) (node (lf 1007715) (lf 1130514567479771162) (lf 1007715) (lf 1007715))) (node (node (lf 81000834017446539126980612) (lf 94565113888779) (lf 720657308400746516) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 139646433312792) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568621060246) (lf 9372062992111659581512) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 2056411) (lf 1130525563669954602) (lf 2056411) (lf 2056411))) (node (node (lf 5704458261) (lf 981886979388424203) (lf 6051252716781923729434) (lf 5704458261)) (node (lf 1126003273486450842) (lf 9371972904725949218860) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101305045) (lf 9150621011627589025888) (lf 15101305045) (lf 15101305045)) (node (lf 3375389) (lf 8190984947447971807240) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 1144030862913814612) (lf 1071957877524906022) (lf 2214846487)) (node (lf 1026937276696404100) (lf 1144040757645852724) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61029942616103) (lf 1130493675819008012) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293515) (lf 747672309095251976) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630814725) (lf 100064886702087) (lf 7969714092754625363980) (lf 4630814725)) (node (lf 1333122667527847972) (lf 1144014369366392856) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 123159128375440) (lf 1008908578226700346) (lf 123159128375440) (lf 123159128375440)) (node (lf 2056419) (lf 1130525562998865952) (lf 2056419) (lf 2056419))) (node (node (lf 1695889) (lf 116553870114827) (lf 828753600833699860) (lf 1695889)) (node (lf 3691421747) (lf 7822239236948668891180) (lf 3691421747) (lf 3691421747)) (node (lf 12691900403601361141784) (lf 1035953265466703948) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 69826975096895) (lf 1130534360165761072) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10256524826167014998022) (lf 109956263641095) (lf 101165405028378) (lf 10256524826167014998022)) (node (lf 96114251522628260181950494) (lf 954865381221548084) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14967070927) (lf 134700107522068) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 666607518621007880) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1071953475720249392) (lf 1318945)) (node (lf 48933166964745) (lf 8412616117599299239990) (lf 48933166964745) (lf 48933166964745)) (node (lf 1071983720075411622) (lf 1103472078591655956) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342681) (lf 7305703361494888349704) (lf 3342681) (lf 3342681)))) (node (node (node (lf 581639) (lf 119855827861528) (lf 792710507210866700) (lf 581639)) (node (lf 837764100167843978) (lf 1035937872303685656) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 102762974726248130400632900) (lf 1026930672914759752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147495) (lf 1130514568150859812) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 139646432870411) (lf 7305793440084505690132) (lf 3288473609)) (node (lf 1387172460461588500) (lf 8043681230626878980140) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 52232909905947) (lf 8486511196778003169364) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326211) (lf 1103500669115629636) (lf 3326211) (lf 3326211))) (node (node (lf 10330320810210796666888) (lf 1117002667811340360) (lf 882793494874718240) (lf 10330320810210796666888)) (node (lf 6644392003) (lf 116553870311476) (lf 6644392003) (lf 6644392003)) (node (lf 15101305049) (lf 1103469878763061256) (lf 15101305049) (lf 15101305049)) (node (lf 3506485) (lf 6125012661583527231496) (lf 3506485) (lf 3506485))) (node (node (lf 6644097059) (lf 1117018059967332363) (lf 972888577166475338) (lf 6644097059)) (node (lf 14564270217) (lf 954863183674900534) (lf 14564270217) (lf 14564270217)) (node (lf 61030076604459) (lf 1130525562193559572) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 7453376393276635529224) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 7453151215494289850380) (lf 548899)) (node (lf 125905692565667) (lf 1144050654123114616) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495245658989871172) (lf 9372062982216054931510) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16040911023) (lf 137998776467478) (lf 16040911023) (lf 16040911023))) (node (node (lf 352267) (lf 819749699509993516) (lf 6272586620770541846548) (lf 352267)) (node (lf 8707709974640019669132) (lf 1035951066443415576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16577716441) (lf 1008916274808094792) (lf 16577716441) (lf 16577716441)) (node (lf 1693419988130267224) (lf 134701315325990) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12013707411) (lf 100064887128118) (lf 720658410730946582) (lf 12013707411)) (node (lf 1107986125593821334) (lf 8265123224305089069100) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321755) (lf 9371972930014716657754) (lf 6510321755) (lf 6510321755)) (node (lf 3227927) (lf 5460866824533992112136) (lf 3227927) (lf 3227927))) (node (node (lf 6241394715) (lf 1008922874092453972) (lf 999889284209819684) (lf 6241394715)) (node (lf 117111478853827) (lf 1144034160575987764) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134604253569890156580) (lf 1103503963624030216) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162439) (lf 6272631650169745866760) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3416479) (lf 7231817308207136849932) (lf 1597603)) (node (lf 1035927981531652230) (lf 123151745187864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 8265096210403906191418) (lf 14966972619) (lf 14966972619)) (node (lf 811059) (lf 1130534358689366042) (lf 811059) (lf 811059))) (node (node (lf 94567664820362) (lf 1144008872681259052) (lf 7969714097152671875092) (lf 94567664820362)) (node (lf 16040452267) (lf 900814488306352172) (lf 16040452267) (lf 16040452267)) (node (lf 1777753) (lf 1035944469373550668) (lf 1777753) (lf 1777753)) (node (lf 2056413) (lf 138000520953904) (lf 2056413) (lf 2056413))) (node (node (lf 5704687637) (lf 1026922976333217799) (lf 720660606935629850) (lf 5704687637)) (node (lf 1548475) (lf 1144008871808679980) (lf 1548475) (lf 1548475)) (node (lf 69825364451407) (lf 9372063005305799114848) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522845) (lf 5903624711100845686792) (lf 3522845) (lf 3522845))) (node (node (lf 4228112411) (lf 1026940568519524363) (lf 972868785957175334) (lf 4228112411)) (node (lf 12027736542807803314182) (lf 7379535399074901999670) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 61029808136231) (lf 1103478675124649996) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457357) (lf 7969741112153366380552) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 100064618266648) (lf 7969732107153134878732) (lf 13221568645)) (node (lf 32438613270563) (lf 981886979388424216) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107586579) (lf 1026922976736215098) (lf 6107586579) (lf 6107586579)) (node (lf 1859763) (lf 1103473179177041956) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 119856096297012) (lf 828755799856988180) (lf 1302663)) (node (lf 3959873587) (lf 819749697295401004) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 126450951569484) (lf 16711885013) (lf 16711885013)) (node (lf 14093884496544902398014) (lf 16845832296) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12282224791) (lf 954873081225707592) (lf 999883785980330010) (lf 12282224791)) (node (lf 12416589985) (lf 102261695397940) (lf 12416589985) (lf 12416589985)) (node (lf 17114587295) (lf 138000521404464) (lf 17114587295) (lf 17114587295)) (node (lf 3391789) (lf 6272568599774962565128) (lf 3391789) (lf 3391789))) (node (node (lf 6509830169) (lf 123154631311456) (lf 108864000032838) (lf 6509830169)) (node (lf 57729259970569) (lf 9371846809433940754486) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755045) (lf 1130496974890811412) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473755) (lf 891813890416492552) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1630343) (lf 123151744958475) (lf 909804097522712588) (lf 1630343)) (node (lf 26941055131661) (lf 116553870311448) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530437) (lf 1144024264971223112) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 90168208719908) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 900819990092513334) (lf 8191246162823429537812) (lf 11879456909)) (node (lf 34638307581975) (lf 900814490588217388) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961242) (lf 8486529211176512684116) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3383707) (lf 1130514570432561222) (lf 3383707) (lf 3383707))) (node (node (lf 6107160603) (lf 116557561364556) (lf 6494001601647080685604) (lf 6107160603)) (node (lf 15235326147) (lf 126450682921012) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764448) (lf 1103473177297993736) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3424567) (lf 693629113566707720) (lf 3424567) (lf 3424567))) (node (node (lf 11476967587) (lf 126450951569419) (lf 11476967587) (lf 11476967587)) (node (lf 58829174317131) (lf 8486484158687564480566) (lf 58829174317131) (lf 58829174317131)) (node (lf 13355992209000575352874) (lf 1130534358286712852) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3506533) (lf 8781541966586139164680) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 8781316788803793485836) (lf 1204357)) (node (lf 1026915284114751620) (lf 954857684640038936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 8265042167208377647162) (lf 1695823) (lf 1695823)) (node (lf 16040960177) (lf 1130494776270176282) (lf 16040960177) (lf 16040960177))) (node (node (lf 1400971) (lf 900814488306286599) (lf 7305604288900155785236) (lf 1400971)) (node (lf 3288719399) (lf 1035953265466703896) (lf 3288719399) (lf 3288719399)) (node (lf 16577667223) (lf 1026930673317609544) (lf 16577667223) (lf 16577667223)) (node (lf 1121531563521802424) (lf 1130500274902138922) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 1144014369366392843) (lf 828753600967917590) (lf 14161207443)) (node (lf 34638576115739) (lf 9371927868729675431980) (lf 34638576115739) (lf 34638576115739)) (node (lf 6510321749) (lf 1117012562409242714) (lf 6510321749) (lf 6510321749)) (node (lf 3408153) (lf 6051162634893771505672) (lf 3408153) (lf 3408153))) (node (node (lf 6241394701) (lf 1035944471588290644) (lf 792724800862027814) (lf 6241394701)) (node (lf 117111478853765) (lf 1117015860944044084) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099008066820260036) (lf 1130534357481406472) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293511) (lf 7305649318299359805448) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 3539325) (lf 693631315408535564) (lf 1409359877)) (node (lf 7046750245) (lf 136347495333912) (lf 7046750245) (lf 7046750245)) (node (lf 16040845519) (lf 8265123232001670463546) (lf 16040845519) (lf 16040845519)) (node (lf 2056437) (lf 1130496975696117792) (lf 2056437) (lf 2056437))) (node (node (lf 647185) (lf 102258474123275) (lf 6272631656766815633428) (lf 647185)) (node (lf 3288702993) (lf 1008900880973856812) (lf 3288702993) (lf 3288702993)) (node (lf 66526426865737) (lf 1008926169741606988) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007229) (lf 1130512369932877872) (lf 2007229) (lf 2007229))) (node (node (lf 14228299922) (lf 102261695397899) (lf 7969714100451206758426) (lf 14228299922)) (node (lf 34638576148511) (lf 954863182198259764) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913288357382577569822) (lf 1117018059967381604) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3227941) (lf 6493920521460625080328) (lf 3227941) (lf 3227941))) (node (node (lf 6375858207) (lf 119856096428122) (lf 909828291207708714) (lf 6375858207)) (node (lf 15503777987) (lf 8486340043499488362550) (lf 15503777987) (lf 15503777987)) (node (lf 131407143526567) (lf 1130512367516958732) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391829) (lf 828755799051681800) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 102263909990424) (lf 828753600296828940) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 102261695397912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 9150620990736868098106) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 1103478676735262756) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 126452897726516) (lf 7453277320681902964756) (lf 1695903)) (node (lf 12282388643) (lf 8043618180232095678508) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493385) (lf 139646433312844) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204511707358) (lf 138002265882686) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 48929945346069) (lf 1008916276754251848) (lf 6494001599448057430048) (lf 48929945346069)) (node (lf 12349472928) (lf 954873077803057204) (lf 12349472928) (lf 12349472928)) (node (lf 1585320401457348696) (lf 138004682154094) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522861) (lf 7305586267904576503816) (lf 3522861) (lf 3522861))) (node (node (lf 15100813457) (lf 1144037459715145824) (lf 122058139566174) (lf 15100813457)) (node (lf 119310502125765) (lf 1035927976699068470) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032807) (lf 134700107022356) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 909801896486092808) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40133852274697) (lf 126452897726488) (lf 6124994653782087483412) (lf 40133852274697)) (node (lf 1351106279510458380) (lf 981901273039798296) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510599237781) (lf 8486457146985404858440) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130743) (lf 1130496976098770982) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187977) (lf 954863182198259723) (lf 8191327227616722354196) (lf 1187977)) (node (lf 11437512784544503578646) (lf 1008900880974053420) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510733439179) (lf 1035944469642133588) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260681) (lf 1130534361642156102) (lf 3260681) (lf 3260681))) (node (node (lf 50031738740763) (lf 125353386082380) (lf 7969759141945038684196) (lf 50031738740763)) (node (lf 14161633475) (lf 981901273039798324) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1130500272620437512) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 8191047997842755108872) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 1117019160754192486) (lf 12013854883) (lf 12013854883)) (node (lf 58829979639883) (lf 8412724203990356328502) (lf 58829979639883) (lf 58829979639883)) (node (lf 1941677) (lf 1103472078725873686) (lf 1941677) (lf 1941677)) (node (lf 3457383) (lf 1071931485487693832) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1204359) (lf 3449251) (lf 6493929530858903093260) (lf 1204359)) (node (lf 1368103) (lf 1116987273641295896) (lf 1368103) (lf 1368103)) (node (lf 6375989319) (lf 9150485882748046737466) (lf 6375989319) (lf 6375989319)) (node (lf 1007735) (lf 138001058578458) (lf 1007735) (lf 1007735))) (node (node (lf 3020038157) (lf 981879286095626284) (lf 6051252713483388846100) (lf 3020038157)) (node (lf 7449468971) (lf 126450951569432) (lf 7449468971) (lf 7449468971)) (node (lf 16577716423) (lf 9150620998433449492552) (lf 16577716423) (lf 16577716423)) (node (lf 1007723) (lf 1130512369530224682) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 954865384644313146) (lf 972878684648833046) (lf 1220629)) (node (lf 11585104751532957909018) (lf 9371954890327439704108) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 1026943867457142880) (lf 761941) (lf 761941)) (node (lf 3195163) (lf 630578718783406088) (lf 3195163) (lf 3195163))) (node (node (lf 1279072873453092876) (lf 1117009264881107028) (lf 909828290939273254) (lf 1279072873453092876)) (node (lf 954873085387358340) (lf 1117018059967332404) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1099008066820014244) (lf 1130488178260787212) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490121) (lf 8781388844198808289288) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 3441023) (lf 720652910354235404) (lf 2483134469)) (node (lf 3288637449) (lf 954863182198259736) (lf 3288637449) (lf 3288637449)) (node (lf 1843401) (lf 9150566947541339553850) (lf 1843401) (lf 1843401)) (node (lf 2056439) (lf 1130511269347491872) (lf 2056439) (lf 2056439))) (node (node (lf 1187979) (lf 109960491499572) (lf 7453223277486374420500) (lf 1187979)) (node (lf 1450157) (lf 1116987273641361452) (lf 1450157) (lf 1450157)) (node (lf 53332287234073) (lf 1035951066443415628) (lf 53332287234073) (lf 53332287234073)) (node (lf 1126034063100707004) (lf 1103503966308384816) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1237015) (lf 1116994971498381370) (lf 7305649328194964455450) (lf 1237015)) (node (lf 69823216672815) (lf 100062672109620) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321423) (lf 1144040757645885542) (lf 15101321423) (lf 15101321423)) (node (lf 3408169) (lf 7305577260705321746440) (lf 3408169) (lf 3408169))) (node (node (lf 10671579287) (lf 1144034160575987719) (lf 101166881767472) (lf 10671579287)) (node (lf 48933166964805) (lf 900819986133090358) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 1130534357749841932) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539285) (lf 7453250292487068925960) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 9328754712) (lf 7453250294686092181516) (lf 1105927)) (node (lf 102816082665643) (lf 954873077803057176) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569923) (lf 9372062984415078187066) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 137999715647524) (lf 2007269) (lf 2007269))) (node (node (lf 1140957193) (lf 9329000500) (lf 909828289731313684) (lf 1140957193)) (node (lf 837769598262853778) (lf 9150422824656682041388) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1117015867454554312) (lf 8486484175180238897236) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3252619) (lf 16845176894) (lf 3252619) (lf 3252619))) (node (node (lf 18143619751945) (lf 1035937872303685643) (lf 747685506053357600) (lf 18143619751945)) (node (lf 5033730115) (lf 1035937872303685684) (lf 5033730115) (lf 5033730115)) (node (lf 15101321437) (lf 1130484879457419272) (lf 15101321437) (lf 15101321437)) (node (lf 3375413) (lf 675614717875765256) (lf 3375413) (lf 3375413))) (node (node (lf 2885984291) (lf 1035953267949748324) (lf 891820485338775620) (lf 2885984291)) (node (lf 119310502125705) (lf 8043735279319965663286) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047258185) (lf 1130514567077117972) (lf 7047258185) (lf 7047258185)) (node (lf 3440993) (lf 7453367386077380771848) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79174032212100) (lf 9329000472) (lf 675621312126959636) (lf 79174032212100)) (node (lf 97318390292621) (lf 116555346771992) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406036) (lf 8265123239698251857992) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023655) (lf 101166210834470) (lf 2023655) (lf 2023655))) (node (node (lf 1204243) (lf 1008906381149601846) (lf 693636810148102166) (lf 1204243)) (node (lf 101717107859607) (lf 1116987273641558060) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 1144030862041235540) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211535) (lf 1130534361910591562) (lf 3211535) (lf 3211535))) (node (node (lf 120409073868947) (lf 7114162187) (lf 792723701350400036) (lf 120409073868947)) (node (lf 55531042021443) (lf 116555346772020) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504007363) (lf 137997836599304) (lf 15504007363) (lf 15504007363)) (node (lf 3244351) (lf 828750301493461000) (lf 3244351) (lf 3244351))) (node (node (lf 8338730055520019054755) (lf 136347495776263) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385855918090) (lf 1026920777712959542) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833871) (lf 1130500273559961622) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457387) (lf 6051198665889813790732) (lf 3457387) (lf 3457387)))))))
set_option maxRecDepth 524288 in
private def p40645 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x166469c4a918a561a9c31f86a50c922a9c543852d272a2a429cbc15302aa38f49128d7ea72b134c25353938bf618729c8c6a92715207640f881ca71f1c1405e538d9c420874701538b837206129c4ce01043a387a3dbc82f0f6d4e1e32d82c905c54e163588354a707102c76b538184d23a6a9bfce2f0d4e1a9490e86c9241e38aa9bec4cb08fd4dee16482e0a6f33b5c20e8ee0a6ef0254354826704ca00ac06a9290a6eb06e495953738ae64dc62e791fa843b06fc10e536f812a4db635386a926d704340c35369859e0ce418f52e181da4b8241cc83b10724a129b3ce1b0bce389a9a6c04d2699485690a8d64a6cb12b49b1c6a70d4a483a9b0c42b01b54d7e14a82971ced4d7621b8550a6b7012c9a6532f883e106c99753598b7e12b29abc23f1ca14d560759312a6a707b41095351848a392a9a7c2451c5936f61228dbca553030c06492a8a6774cec9a78d9b0316367a9a7c195031a370a9a6c06901ee01fa99ec145020a04046e1460580ca1c0c39d80bd0c0a088a990d33d264236b29a5c0eb00fd4d2603480f7268f0f7404353458d4e3a849288e9ea687205c39c534181ce038c6ad533f846608e46b6533d84e609bc72a533b9b4237140c88e12a6731ccc37ac8170de94cde3538d8924a2361a99ac2e90dbd4cce0318146a6631a9c20e8421265f3a249288e868dbf018c36f532d90761dc2995c5a70b5e3bd2994c6a7264f0264203532581d2039c6b453238cb60b84941868aa64309b46d3531f809648fa98ece890b5e3bba900c6a71c2e389c2d792511c491bbe31986ab2402203a367c6ef0d9d4c6e32a86ef25094c6607892c2a62f20a43a253158dfa209c37d531381264b72982c42526094c4620e84211ddd1ba63cc80bd0dd21c1a987c70101794c3640b8792a61701940338e86a613076c13453078b5e4c02982c09326071a9c203530186c20eca97fc6a7083a108497eceb924a23ada97dc5e706c213a4200421d812a087297cd2511de14bde03f804b009a372297ac04b00fd4bce04c842501b54bc60c68db0a5df063471b52ed902e1c3a975c6470c7e4ba621385c28dbf02f438086df0e1e052a3aec0bd0e0a0ae4372c6e50eb94b9e046808f1c354b960298212a5c717f455d52e181264aa296fc8270e154b7602480aaa597018c96552ad817a4ab437852db900e1c8a730ce611ada0f0c73252d987aa0e8296bc5a107654b560d68144a5a720a438f52d185224b3e0f782688f1f209c3c752cd90521bfa955d2ab031a024c6df52cb820a4b2605e8701258f1b7c962c70f028d4b0e02980aaa583042c0a852bf8e22201c39d52bd8e16209c378470990521c2295dc3dd094548ce04c9232a5731b9439e52b7a4a212b295ac04900fd4abe41e87fb905e1fea10ec6a90d4e4aba10ac21500320872959c6a90d4e4ac604a8184a55f044c0c452ad904e1bf2955c18b031a37bc6df92a980a202aa953c6a7083e106c952cef724a23bfa951ce75254307b4114408580d2021294fc47902714a7635686470c6e0134027859ca537013c041529980364a5e0178212a52b013c90446ef90721bbc415c82b0d554a4e079807ea5231aa4353928f812a06228f9c66523e54a3630586d28dd70c7c3b887730dde1bac3af88190eda0b84345823705e91a5e33084cf0d2d07de0fb81f90ca54a2e32e84db0d251a3623487bd0d1a1bb63768822a4e7146c93952898cce1754344528782ea066a942c66524ed4a0e40d9281905e1d8293cc6ab0ab649e4416527f8d0649ba93ec1f3006149ee33686ce8ed720ec3b55279905e1f7293bc69d0d9d48d617187638d5648d43b152758caa1a32939c1cf0ab1204640886329f9b1cac3dcc81f0f713ede35286710da53db67e68fb706323db238dc6ed0e35085e02b82168f9320ec3e452718d760d52937c65d0d2549b6354832706520b6c131526b8e5649a640f8762a4cf0b0c15e80daa4cb00ac0168582a4c707f41578262a4c30ab413146d98896113c1c580110f12209c36c525f8aae497640e881f0fbd496e32f85970d7211f292cc017005a0e7a92bc4a10932047292ac06924a703d403f5251813210b41b8840aa49f042c099524d99661774656524b826600ac10c432b8d520cc419552498d520caa923c6a5248b0ccc35f5243818e035c0ec524180de19fc1dd523f80d203cc040523d8f2a48ee4038710a47303340698030a46f1aac3f59235903e20c20f9c1f103e6194a919c42f081548c633a8692a45f01a407d83e7010148b6320864d094d48ae296855aa45303cc913c1bb03b14896079922380d201fa910c0f300d20f94040521f821604d234cc65d0d31487635286a918b9486e034921981ea020a255c63f094d129625586430949485e2b586bea42b36242748d90a427129c252867f2421100e04c836b08054846213806f07aa0da41dd520f837a1594906c4290aa1482e034842707ba0eea904c06901ee0f8c0404403884a100a903c66909821a32902c5130d420fd4901c4ed0d561f24900c83b105547fe1578264a3fb1a841fa85eea3f71954345858b23f3206c3f4c82f0fd147de3558753101a20ca8fac6a10a260fd427944418a1e13ba21cc4390882036a8f9c68b0d9a47c640c91ef907620e28f6c11b030547ae32a85e1097a1a3a22bc6550cd21a3222ac45508ae00c2344c6550d11) (ReplayFast.packedGroup 6 0xb419d840b017a3bec1f68a729c8b1a945538e3d1c8e1b2494d8e4c9c534acc1014773905e1dca6e2d2ed0e65370e0af8df49a9308746fa815510f74dbc6e242038d6221ec1aa82031b8635246b28dc980d2012c9494d49a69e21ee1018dc310f6290e034804b24a521ee6b282031b8635240c2864b0c7e1a94354887b1be20c241878311069e384c0ac8aa714ae2a9451a82c905c61da43c388251086090c70a805703da243615f821290f7080c6e1810b121a385c11a887a921b061417f8e1e90f738543b0c05702650cf604980ef050a4b0a101c1851c3e0c441018ba9067a4e6c7164203824a080a19ec33d0ec23592101c33d1aca080c70b887b0ec2385243dc069041208cc54c8e1d253a494a101c87d0d52295c43f887b0d4a2a9c19e8d651c3e061408f82e905fe37c471081b3267a0cec38888070e921d8470a8203040a096470d877183ea0ab413447618d621dc4912925506a90cf60c28e1f0622047c6a486a50d5224345538a5710fa28d4552833d105e206c42185d7048a090c11e8a9f1c3a385470b8225057e1dc4109433d859201846a4818505d21a6c3b0877305c20c7c1908203040a08d419d833d04b2385c3a382ff102e37c4387933c921b05540af8df11c260bfc1a78e17047238723b8c11f0d5e18dc324805b09061bac51a812716fd1bae092812f14fd061635286eb0ee238a40c28dc3121a0ce497b81251755243635886eb1c8a071c1aa81851c524cec0778dc30ee24bdc6e4815f1ac9061635386a9012a24340e08184921b1bac3b88e291c8a4e2448693991bce054c52153998d4a30340e386c9253637bc0a992f6a7131a944868c0d043a071c95981c126ff382c364929b1c211b8e3a580110fb21b8a486c21d0d62071c1aa890d0d4a0ce49bf93991bf62a449c48df8a7334dfc95980950d62071c1aa86a70d52061c061821d1b82025400b9397032a367414280aaa72f37e411b8e0ea6ff4dfc9595395855208a29c8c68b27171aac40d882f10594dfe1778095121a1a9c35480d526fe061c01582291b9a06546d4537f8186025435386a9030e005c0564741901a1d02722c6eb0ee2243435886a51c8a0ce49bf83551c2608746fa82ef1c6a2a4471993899756081415f8b2ea6ff38a49bf93751b854dfe35287710dd60ce450486a70d524e2c3b886eb067238a435786370d4a192470f938919fe4dfc23f53898dd61dc419c92f70d4a04a45d5537f899e0c4a722ce45121e1a9c71486a926fe4e2c6e1537f8dd61dc497b937f02aa4e241a7934f121e1a9c9c8537fa6fe243c35386a9271635929bfce290ee21bac0798dc9921a1abc31b864925ee01fc026804f253a120c5ff8b3f17ce08240948dc89c8b243c71486eb0ee2243435886a70d520d547098dc5043a37d47228d6901ea4df603f935b802e061a722c155148538a635386a91c5202549b54e099c1237d40b28d629c1305740ad8d68940b382472281591b1924363528a0506722432714c7710dd61ac47148df125ee4d6c6b28069009601fc07a80f306a94d6e0ac8e1f1c260d3c9a7d34f1c394bde3528a4306722a9a963c0c3019e4bd2714c6eb0d6201ac0858151018606ec0e183551c5638a496386191c5d4b1e70986a50d922a9c0e78d2c9c5338ac37586af0d4a15bc94d84d11c5e021c3648d65154e01ec65247718dd61aa490e89350ee238a46f892c7021605440dd81c31c561b2494d8e2ea58f1dc47148df10d4e1a946e192f71c56070c90686a9258d4bde7148dc30d4e1aa461e921d0a5a311c963ca57258e049c61952c78d5e18dc324937ca5371ac490cc61906a938a63b886a912721ac4353821d030a061c06181b9002e04341aa8df51b8206546ce82bf015537561da84ac8d1b195422584bb0a221a32376c6ed0f792a4615492a08ee31aa45dc8a570dd60bbc49a87711522387c6e18e17062637541a7937f1c3a0ac49ad82291aca07b46f1c23f1c2937563588e1306aa056c0ac8e291aca135407a808695231aa449c86a726d61dc43548a57126a1ac46e68dd506262a441aa8dc50552056c0ac82291bc6357c00c84d524312a4635489390d4e4e2a3b8c6a9169e295c49a86b10d5e18dc324811f02aa04a4619847f0906133c266831306a60d446bd80f925351bae375938d1c421a9c35489391d9204fc3b88dd9030a1aa40dc8e3d02a6295a3b8c6a70d5230f490e8649021a4a440e08edb0a5a12ac62384d306251bae3758b3f1aa21bac31b86470d361ab4164831f0ee220ec3af82e1040208242cc8bfe9087199434546eb8dd63b223e5d2c70e8d1bae375938d1c421f2c757834f1c7a4acc189813f0402033c06181c11db62a449cb815925ee35fa3e5c0950d621a9c35482b527160d523b7c82f0f951bae9cc866d059e1a6c375865b063e1dc43ba877b1076207c3c3875f0ede210c17082f7041204fc9ca83131d914e5634d927b0c6e191c35685990a561a9c31f86491a1614b49ca8d1e8dd74e643758ba9273e1a6c9ce876ca73f0b3c336869b05ee04fc9cf927b273a20f29cfc6a7171618fc324852b0a5a4e545ca46eb8cda1a6c32a86eb27361a2c40d939d905e1dcc9b4539b8c6e191c35685dd0b322e72375c655059e1baa9cbd39702aa01346bf5399859e1a945d5865b0d360c7c3b8883b0ebe18dc32386a50d5a2eac17082010412)) (q (ReplayFast.packedGroup 6 0x14bc29686df1766129c2688a3b00ee2eba961c7cb1c6a06f474692a101aa3a0c2ff8e17011a068c06480610d524b0c73b826504d60afc73d80e705321d72961c7cb1c6a3a0c14e81bd1d1a4a849618e7b069e3a02961c5ff1c2e02340d180c301920184073875d04d609bc1368da92586394272ad3811cf5373611e8ec48f9739c40d187cb1b9a05640e380d50192018435886a9054208d411e932f04ca4ebc9ac870f031a205c3bf835506820c646d6833d1ca94ebe2ff8e2ca65f071c3589325857e0d526e6c7cb0bfe05640d180d500c2385c7419359264a1c3c6d4818b102e37343bf92a9265e39dc14e92b786320d023e5c1c70bfe05640d180d500c24adc70b8e83011a04149928da903163734954826b265e39dc14e8319270a0cf472881df0f96095a9c0c2451d214cbe9cf828126ae39ea992c5ff031a385a95bc2ef1ce1486606a80c90d52076c0f193809ce317fc71080c3019239860c5818d1bb236cc725c0510159370e2d08614950f06346d6487d9d564e2473a487b8c2a3b1a2ffc0d501921a9c35481c10bfe21ec9978e8c90f706e40e0821d0d624e3443e8a8710f6108c90c92a6950f1a9c31f8649011e024495b8ea090f74e340dc81c1043a068c030887b1d3638dc0728a871b8602f2543d38d01ae035431f86a50c920a945438eaa9b87392c0dc938d1c6e05649d7487b9c9606e410e8e611b86056443d4e619ce2398472581a301ae035406780c900c21a9c3548187005600b407f840b028a1c4440387030f2a02f414e829f04563b5c77085a10b7e4c0476a4e71837201c4072932501be39c471d53cb853a0a5475753af9cc2392c0d18061275e1c02738c16d067606e40728da1260a39c472153af902e1c3c0a4487da71a398472581b90382068c0308edb1c8e3a9c072808f053a4ebc05e8701102e1c3c43e53af8382035c06486a70d524f149d78efaa78b035c06a86a5083210747788f0b276b16fc30a4e619cc2070417485ff1d1a4efc73582431e114e6e2f38efa9cc317fc06a80c90d4e1aa4730932fa65e4bdc73b532f8bfe4a84741939b02da0cec0d18061011e0a7405e8701102e1e4c9978e890bce3a4c74882450c3239ea9b6c06100760f3c03e532f8bfe4a8406b80c900c21a9c928840b1d0e0d6c1b583ab07863a12950c6a7265d398606b80d501921a9c35286a91cc2106c211841f254e18542df93af1ddd39867258e610f2a201c388936d25424e349da93c4a7930a9475553b5a54239843c988170e0205b419d81b903460184038808f053a02f407293251c764f24738c5e71ce14a867308793102e1c0417481b9034601849df93cd1cbe38cc047829d01ca02f2730c2e901aa033c9da93cb2542035c064806100e21a9c7339251081639941ad836b1cc20eaa9e6d38d277e39529e5d3b527914b5e06b80d5019e03243538ed724a2102c76a802f06b64b5c11853c985d2035c06a80cf01921a9c114802f0816090c77e53b5a71a0ba40b6833b276a179c9df93c79caa4f161218ea8a77f035406792a0a76b0ba49da52a385d2035406792a2a76b03540678061045208bc0f685a126024ecc73a82431e194ece2df8e6504863bd29d8c3c307594eb62d0822a9c9708747258dff048a383a725c21d0382382c9d68e030bfe37ec9c68dfd053a06e46fa80e50346018404780bd0e0a1f6440480d5019e392c6fc81ed045616849da86c90c11392e10e8e4aa75f102c01681869c97090c70745ff843a032435386a90bfe392c9d793b11b39392e0dc93848bff06e40388e4b0bfe03949928e3a8bff392c9d9816d067606e40e081a301ae03540308239046a38ec96785ff100e4efa9e1c423254d39c630c8e4c9c9703540dc8235047a4ee49d9816d067607040d180d700c239c42ff880703724efc72553c19c86494472053bf8e22068c0308159029139c673893891d514ef64038780a77738dc9c48e32a7730394725487d8346032403086a70d52056443e8144a7674ecc17793b7847a3b7a9d9c1b90d624ecc1aa53b58c3238429d9c21d275e367406486a70d524ec60c3821d037237d408681951b814ebe10e8235067a37e29d6c6a70836107c70392511c094bde97b8268a6db06e471e8159034601849b68dd90202051a9b6c0c926d94eae75782ef1bfd17fe14d81e3011e1a94381873b017a088c2d085ff0c2a4a9c78552cd802202f496686daa7531c1412b874b8fb21d2a967c6a91cb23a5c04b92cea74f4e9c717538983de4e229d3c3191d554e962058eb8a74707bc14653a1854e39da3ccc7850f314e7e04986a904fe099298ad31501794e76029828103de084a9cdc0e526ea38d29ccce9706323aba9c6c0970ee14e26354809704fa099a6e1c1551b8528167048a04a6ff05d4542536b832236ca9adc18d1b514d660828144a67b0c6412b4a9180da2a4297bc02b030d4bae047825690871954421529b8c1a4baa722c0950d4e1aa49ad433b84064dd419d4e298d621ab43548291051e352615382688ee31aa43b8433b8406087404a86a70d520cec6a4815f02b24dac6e04a87a6b2185219dc2031c5207040d180d7043a1a945538e4506764dfc9c6433b8d52080c04a86a7067621f607f8186867703943538a8710fa1aa452b86a5154e01841018095030a0ba40a2870b0e22209c40387310e06074c29681871db6) (q (ReplayFast.packedGroup 6 0x37e4954938183be4e02981c06102b2051a725c5ff031e4e3497392ff0346018496193af017a1c0c40387d726064eec9e08eab1d424ec471b8a87031e4e3406180c90316392c6e753c1a5864c0c9dd83190bfe063c9c692e725fe068c03093af017a1c0c40387810752035406786470c7e170c9e053c980c202f438188070f021c0440b879307860d741d685a1278308bc1748340a77f379c0c88dbaa777063c9c685ff06764ee69b38e2ea76b179c2004a87831e4e3471b85ff150e386a9d8c1a3037a38fc75353af853a4f22981c0d701924c0a9d6c3a9274b18fc32484aca7071c0440b879306b600bc03083c3275a0eb29a8c2e904514bfe96183a90bfe108420f93111c5e3c2c98281bd25e336fc0c68e4ca58718641a2487b869e3b221a2c3451d5e063c1a285ff1c3a035c06a887b25fe3b1c9518eb7083e10647608eb9037a4c149788e3a90f7063c9c683451d2e0a742ff8e1d0632353c97381a301ae035403086a70d361a9435480bd0dfe20a43a2887b1d6e494475c92a31d8e179c62e8c3d04ba1b1427284eb254f07ac0f486eea5471a949da4ef5853a0c64006800f02f20fe412e487b8bfe063c9c692e7068a3a5c14e81a300c202f438088170f26035c06486a71d8a0f2443d83ad06b60d849d2487b81ae035435285a10b4a21ea716c02f0451378e1d4863f0c921f2e0dd81bd09590d162ff818f271a4b9c0d180d701aa032403086a70d4a0d1430a85a10b7e1f2c14c8de3037a38b405e8701102e1e4c735824526023bf41d9835b081539ae1228ef49c5b035c06486a71c5a3bc420d84071ddd38b606b80c90d4e107c20c84071df5378e96193508f974b0c9e78345031e035c06a86a50c2a16fc2d085ff271a4b9c0d180611caa3b7c76a8edb0792107c374c6e907610d1696185ff031e4e3497381a300c21a9c34d86a51caa38b40c7938d1caa4b0c35887cb05e60d141aa42f3883a0bca1a2c1bd2586063c9c68e550f9617fc97381a300c202f438188070f020d1436493591d4e0c641a082e9277e08fc73543458bfe063c9c692e71caa068c03080bd0e06201c3c0834505d20d0c6f1823f2799378e2ff818f06324efc6f147cb8bfe063c9c692e70346018472693a7037a3c2c95380bd0e06201c3c08341047e4a8a179c6a70f96108c9c142ed85e60bb43775383884206f490052d7a4a23bea716d3cf1c7a38846a88ee11d363b6c0dd8e2d1c0602f408286ff10521c7c3d092d70bce13a4200836507fe34640bc933586ce1484361831b0ddd4b5e0d18e2d017a1c0440b8793266a4b5a9adc18f271a3a6c2ff92e701ae032403086a70072077c008825906b6179c9c15311a6223bdc20c8efea65f3b6c0e18e02a5f31bf405e52cfa71a091475452c38d623a660e383549cab4f2c14c8e9a831f3a6472a8619031d3ba607386191c753a660c78239047a18647624e2d8d4e106c20f8ed71c1f494476a418f831e181630282a3054a3a0a302ce9305423b820c7ce2d0c0a06ec70780d501921aa40c78e931c9a3b847858e991d5609a40f782351ce93a662ff8e2f011a068c03092a7017a1bfc414874501860c640f1825704d64aaa0c7ce2d1c1e17fc353818f1d1a3b6c7158e991d4e0c64774841d0842480697c8efa9dd33a6475381e30bfe38ac04681a301ae032403086a7017a1bfc3808829102e1d143c9825d0bce3bec928840b1de20d6c1b585af27623ba274cc0d501921aa413481ef046a39aa0c7c60503761ac41aa84231c5a17fc0d180d701920184353818f0676385c74c92e71c364d9c05e85e724a2102c38092011c4a0d6c1b588171c461e4c9d84e998bfe0bc69c482351c29063e2118e2d0c0a06ec0d18061011a02f43808703102e201c3c987d7031e0bc474c8e3d1c7e390a74cc4231c5a068c030808d017a1c0440b8793031e0bc438188070fae035496186c91d3213a4750939f031a36e2961c0d51d364e7c74ec18d1b653a660d185369c7f1b2427485369b6b1a9c3528e9b1d421b242748d1485e3035c06a80c900c21a9c35483eb081600bc1ad836b04d23a7473b82f12689063e2118e2d0346018404680bd0e06201c3c08701102e1e4c37f88290f4218140dd80d701921a9c0c7925108160d6c1b593051c7e4d6c6da818d1b6d36d603085af075a0f0c0c68db49c7f018471a8e411c7e0bc62d793b0831f023421181a30d4e1a6c35286a91b860bc46a88ed709d2179c61e8d1908020c6c361818e85e31a9c34d86a50d521b2418c8c41068e317427484e709c617947448d5305d70bc417586ee9b871a9c3548dc31c7939762f38c3c9c5b18140dd8e0f0bfe035435386a901ca039c06f8e131c7a391c7268e3b1b424e7c9828e371b87390c18c85e709d230f2302c6051b85063e1b28367031e1bba707c6050386370e6fd823d1c1d1f2e353841d08424f02302c7cb25864f4c09f864b0c7e0c3c2ff823d1c5a08f411a823905de0a840d180d701aa018435286a9011a397471d93b92776078c18c8bbd06821dfc3c08817100e1ce430282231b86393272ec23504720bbc15081bd275e03549978319259e0d3c74c93891cb94cbe35386a9265e2ec29e9d3b725854f462f38e9aa79f06f471e473d8e7a1f64389814aa75f08f4784538184d6095a9acce2b037a384a997c105011a14ac09f81a30c7e1a943548649177a) (ReplayFast.packedGroup 6 0x25c3b882691d1207bc11a8e66a5f710c499452e584723a32614cc290c323b041228f0882e705cc00852c59d5e4b0e1228edea557039c06f8db09dd33a5c719c2391ced378e75c82391d1130a6274842b0c324ca46144dc38c3230a675c82451df90d9e354809704d200841b34a878d621b8e07d835486cf1ac435686a9012e099413480db03de0d9a2ffc00d075512ae01180da86cf03c414843458d52025c1578269005e1a9c218840a850b0a64142418f8856191c31f86a5012e1dc40b8c2af0177172430a40778bfe02ec07380df00ee38746cf93050c324eea03bc0bb01ce063c06b80d50d4e1aa40b881bd068a4ca425586c30dc601dc76d8efb1e160c6472e40778dc612ac06b93290d4e1a943548367187a310403b86c926b501de1b381a30bfe063c9c692e7095605c40dd86e301aa035c05d80e7068a1b0c7388721102e1c3c70881051dee06f403086a70c7e1aa432484a7028e0f6c03b8c1486cf05c40de81bb0c7e1924253817101ae0d14371831906ce3b52371c0d501ae063c05d80e7068a1b0c9c68eab02e23a6c0de8ea70d9206ec6fe81051d3e12ac05b81a300c21a9c31f86a50c92129c29b83db0faa322440b807725891b0e95186191d6d12ae0b881bd037618fc32484a7068a05c406b932909560d9c77744ab868a05c40de81bb0c9213a477884ab01ae0d9e06183db0ada111a1a2cde302e10a1630c8e9682e302ec07280df1b424c14721818f271a38dc0b88e4d0bce1a9c3548e3d050a0c6461e83f118510a1605d80e501be36849828e43031e4e3471b81711c9a179c0738e3b016a17fc9738e3d1b860c6472381c31bea04141a28e3303da0a14972434580c200e40ef86e304b905c605d80e51dd102ee0c785ff01ae035435381710176389492892a3277502ee0b883450bfe063c9c692e70346035c06a806101762a1c0dd81bd05e64bec05e86ff0e0620a4403871f0e8a1e843eb92a725461a9c95392510d361a949558e71243a04140bc83190636354476d8ed70bce4ed41ff8d1906ca0d9c29086c30ddd39c67088e711dc14aae74d93451d4e38fc75552a79c0a3a7c76a8e71820a377618c8178950f4b0c05d817101ae1a9c35286a9150e3774725925126f20c646208c3d0c064a941f7c3ef1845392e99493109bbb2a1c96180d501ae063c0b88e4b05e6070c05d83450bfe4e3497381a30186018435380bd0dfe20a438f87450f421c1c6ee9251243a04140bc83191ce238f290ece031c0e398677a93b49bbb3b5418c8ddc9c97063c72580d501ae05c41794e4ba586063c1a2817125f602ec2ff938d25ce068c03080bd0e06201c3eb86ff10521d1438f92e70346030c06485330e0e392c7308e3c9c971a9c35286a9063237746208c3d24a2379e364939a8e0f393477092ab063209ac0bc800b04ad14ce35386a51d3638dc7538eab0d9214cc0e78a8a85db1c1c05e40bb82e20d142ff818f271a4b9c0d180d701aa033c06480610d4e02ec0dd81bd1c960bcc3e592fb017a1bfc3818829100e1d143c092c31bce494471692a906321a6c28a8d551df6354c27386c9243a0bb41a34d558a2a0c6434d86a50d52179c27484eb18ba09746aa86c5254d4aa670584e91c0d38b678584e92549379e9c687cb06321a9c77b8ef109d21b24777834708160ba47164dc19c2210747034747a71a3a7c95192fe85e70bcc14e829f1daa4a8c77042f3a71a3a6c74f92a3275d02ee6f381c31b824b0c05d82f31c9902ee0c7938d02e24bfc05d817302ea0d142ff92e70346035c0c5818d270210749948e071bbe36e419e92a91cce09ac0ef82570e8e205c3879302a70305d435492a507db0fdc1f68c28a5ff4d1420e8eaa9b83063c9c692ff1b8237e69d793829b83379c97f817502e20d142ff818f271a4b9c0d180c30192018435380bd0dfe1c0441488170e3e1d143d0870f150e37749288dc11c9a4f3c7218ef50bce0ff412d80a504d602bc6d04dc182e605d40e183450bfe063c9c692e70346062c0c693031b82367419e8df89bbb39040c5818d1bba36dc19e92a927023992543c18f271a0d14543833d278d4bfe0b88345031e035c06a86a50c2a4a8c720818d1b6e0cf49d94de7831e0d140b88de725f71a9c30c93c31de24f1496b4de7831e4e340b887cb1c960a7418c85ff25ce068c03086a7017a1bfc3818829100e1d143c092c325f63bc47858e4724a2062c0c68efb1bce36ec2f392a904d6096a97dce4b053a0c6427492a50d920d0a952c6a72549392e3538ed51db649442748ed68f974d142748ea682e317fc0c7938d25ce068c03092c325fe05c47178e1b27620a7c05e41719c964b0c0c7938d0d4e1aa40b892fb187a3a6c77087cb26b7179c76b52fba5f605cc9ad52fba5f64eb29c1ce9b053e3b8297dce4b25fe4b0c2ff818f271a4b9c0d18061027e4cbc74d8ee1053e02f437f88290f421f2c97d8ed68f9717fc0c7938d25ce4bfc0d180611c964b0c7708e9b053e02f406b80d5019e0324353840b27060dac7694171875218fc32481710f964d6e72592ff25860d142ff818f271a4b9c0d180611d363b8471e829f0316063405e8dd91b661bfc19e92a91052397c13586db0e8a4d6a9e0c6c90a6d4eb60de93aca7634bfc961818f0bfe035c06a80cf01921a9c9dd840b27060dac71142ed8bca0bb26fccdfd1b3a)))) (q (q (ReplayFast.packedGroup 6 0x354e0308ef71aa61234082814702ba3c12781c2a9056a1b0a6a5c6a709c61a9401c829d011a06bc03080bd0e02205c38783190d624d5c6148d531a96378e90783549a970aac6a54d539dee12847084c29835e02346144d4b80ee192c31f86a90c323bdc03784a10df60c3c70882ef11d9351621984371ded096e01c829d011a06bc03080bd0e02205c3c986ff10521e843a2871f09c614ac03b86a70d361a946f181e91aa607ac2a8836304b60eaa1b1c3c70ac23be212dc3630a2a480a0f5c42909c507a618c829d035e023434d86a50d5213ac2728ef50bce0ff412e893904b631740ef81eb03d209ac36280a50dde351498c8d4a9bc7378c9d58039053a02340d78061017a1c0440b87930dfe20a43a2871f09c601dc35386a51dea4c1c06c82b125de15426f1d2ff1bc600e414e808d035e018405e8701102e1e4c37f88290e8a1c7c27180770d4e1a9477a84290aa20eac1e483c70ac23c0a97fd2ff05524c1c9d5cdc31dfd4c1e01c829d011a06bc03080bd0e02205c3c986ff10521d1438f84e31dea05ca97fc3a909c6191c31f86a525fe3bfc21b80bb855602ea97fc039053a02340d78061017a1c0440b87930dfe20a43a2871f09c601dc35386a51dea10a40b9855105564bbe1d5856118b30f1c782417380ee018435386a5085215441d583b3078e168430a85611e0900e60d784e3011a1a9c354803901324944217840b005e05cc7748771068a09a41538c5908421c12774c6a70d4a4c149078e85a5de36b20b9c6a7085e0264205836b06b600bc92880610d5205cc3b8834504d2181415380bd0e02205c3c9870518b201841d583b3078616bc74241738d4e10bc04c840b06b60fac030934502e61e4c40b8701017a4bec9d7403989c601dc1428ee900721084988841d25fe01bc04b8771266208e475c82a70df500e677482a5035e138c0468061017a1c0440b87930e1e00e49c68ea1150e3a9674f84a11bfa0414246814702ba3a92543d38d06c210a40b9c07700c21a9c352855107560f1c9e240399dd20a940d784e3260e00e40b984e3035e0a940468061017a1c0440b870f150e4d5e0308e87094237ec082848d028e05747454a87854a018405e8701102e1c3c54384a1091a08e46ffc06127563af46ff815d029105ce15281af1bc6023403080bd0e02205c3c980770d4e1a941b081731cf6076c06c855107560f1c6d3c5611d15076e04b86a904d207bc9ab417386c2018405e8701102e1e4c9d94039812e023403080bd09c601dc35482a727124e7c132826904d600840ed81730df600e477746fb8866179607e80da80731bfc41486db0dfa209c37d808d00c239946db80390bc905ce0468061017a1bfc41486db1b4e00e411a8e8906c205ca6d3c6ff10521b6c04680611cce369c1b0803502e54c1e152808d035e018405e8701102e1e4c7508e77260e3a7c25093cca60f01849834ee989c60a14325863f0d523aac77f80970ee23a4c774931107ee12841878e1105de05d45dc4ee99d56025c3b88e930c0a06bc0468061017a1c0440b87931dd23bdc2508c291c213ba603b86a70d4a0d8477483c71e0a4e6e21485610aa13ba603083aa90fb3aac04b87711d2608d443e4285835e023403084371dd24e3415892a31d3e4f549cd8793102e1c0414280bc9dd301dc21b861906ce3ba29eacd55031e3a7a6aac3a9083235529e9c299054239ea9e6cc291bf90d9e1578366a7371a9c3528077086e1544030939b06c20ecc1d585a1078e185415793c58ac23a929cdc3a91aab063c7504c29820a0bbc36f44e39282138a49ac0992735138e61484e31e1601dc323863f0d523bec6aa80dd01ce037c7608dbb01263b6c9cf8ea70bce0c6449a93c50552036c2138ef10b863c249e3c5a518a94f167858e8d278a169c78453c58c8e18fc35485c518a94eee7468f0b0c8e18fc3548ef10b9a4ec62d78c54a73f0a9c9cf4d5589c63bec76d8c2909c63c2c20e808d00c206bc15280bd0dfe20a43a293b1271a355475353b19852138c785841d011a06bc03082a5017a1bfc41487451d1a4ec475385e70632078c12e53b189c63a346148f0b083a02340d78061054a02f49d882391d814ece2d783b2a763025c37f88290db61bf441386fb09c6023403086a9054e4e7c13282691b7609ac0ed80350bcb17941f88172a75b0aa4255539b884a101a9adce870b4a3a4262cce87150f08e475b44ab81321a9c25544e389c6250621293288957109407e84ab08151c1674982391d8d179601a80a689c713a476b84e90e0a3a844a0829318523bfc9e181b1011a018418c86c909c60aa475c80e7017a1c0c273c8070f020d0a271cc2909d23bfc36487051d420c644a08293278606c4046806105d602f435286a900ea296a175c4e91d121a9436486a9063231742f28d5309c6139c0d8869b0e06201c3c082eb068d1c1661493c3011a06c44a0829300c213a41538eb901ce032c3b88e891dfe3b5c36487050b4e3bf2382c0bd0e0a1f644048608928330a42748eff00ee4d6c62c8ed71d421a9435483190d9225144a080db01fa2a1a62ccc2909d23bfc9ad8ea11dae0c6436484271dde1a94354929b1dfa169462c53838e0a1f644048eff053e4f0c36484271dde3bfc30485a51df94e0677f86470c7e1a943549380a6b713a49ad53818b9a4c7462c535b8d52) (q (ReplayFast.packedGroup 6 0x26cc6a993ad150e0c6461e89290bce1bec7774a8780c23a924d9c6a70d523bc47538f0b24a20c6472e8efa92831c0440b87930dfe20a43d0871f034a4e3401c808d00ee018443e93ad07560ffc0068ddc90fb00e40468f0b1d4e250477d85ab86c24ed21ffc701102e1e4c9c68a871d410d9638188070fae00e49e0887c83d706bc0d88eda834b00e403b86a703d603f40d284170c324de437e8e0e834b07ac07e8039011a01dc03083651db639ac21481a50c32181437e80bd1daa1c0425088171c061c3c982436583d603f46a88039011a01dc03086a70d361a9435481b10b5618643028ee1017a1bfc41487a10dfa3b5403792511dae1c2c06d82a71d36179c9da8c3d1a320ffc1b293348e731484377470b8d4e025c9e889b68dfb3b8474186a70c8e18fc35483a90b5e17344d889b31a2230ec06d82a71d360aec1288b108b5707ac741808d00c21094213842b1dae3b543028ee106c216bc05e8701102e1e4c1d683c91dbd07ae01c80770d4e192c31f86a5035e07ac20b85ab0aa218642a986fd0e624944250848d061e3704385933105de2fd43018bf08e1701c435386a51aa63c14907870b1c124c1c7264731882e392a37ec6a7082e0ea499393108b57105c353861927863c2c210841d25ae4eaa0f5c1af011a01842d584290c32181405e8701102e1e4c38781eb1b424d5c2d58429035e023403080770c32181405e8701102e1e4c38781eb1b421bf441387310d4e1a942a8855300e230a490785610e7212846fa8a0503a51ce67208235031a399419e8db683d71a9c35280770aa201846a9856118b207aa2d5c03900ee1a9c35286a90e7218642d58e8d1d261b2407e8c411382270c06d8319274116ae0d7808d00c21ce430c8605017a1c0c40387d700721a9c35286a90b560ea492892a525c20c6461e8de718814b86037807725c21c1a984c0fd275d4b860d7803927814a960d7808d00c202f437f88290f421d1438f80390d4e1aa443e92a501fa0c640f18ef507f624a412b80a504d602bc6df45ab8c0a00e403b86a70c8e18fc35286a90b9a4eac2d585af136230ec68a831925471b24383d35f1d4d16ae37f88290e8a1c7c0d78039011a1a9c34d86a50d523c2c6ab887d01fa0c640f18c4102f2095c61d86c70e0e040c084810704d616ac3778def03264b846df47398856181439c84271db11ce60d7808d00c202f438188070fae00e4323863f0752173495181af011a018405e8701102e1ce406c80cd00721a9c35286a927ae16bc61d8d1506320ce43648ea72612088a9ebc1af011a018405e86ff10521e843a2871f00721a9c34d86a50d523c2c6ab887d084a4e0c18c93d59dea30f49e6cc4102f20fec2f486c70a42042408386eea78b1e449d9c8290f414ebe04b82a701b517fe2ff81789da30d3c76853ab8d4e1a943548ef11dee1b2462089c106323a7c9afc2a70d52025c13292ff8582036a951ce8d27823a4a76cc0390d4e1a943548ef11d0e3bdc3648c4106323a7c9c482351cc9138e73b939f1b5107ae1d483ab07620d6c1b08da7263a3bfa0b7cdb3273e3a6a01cc4e3007205bc0728e6a82df4bfc951938d02de07ac01c86a71daa3abc92883ed1caa4de476c52ff856a07ac0b792a305521b0c03b93ad00724de497f5307904e1cc40e95305820a4c0a951d3050bf605bc01c86a71daa4a8c9289378a60b00e477084e3007207ac35380770c3205bc0468e831daa3abc735925109420d9c9af81a51dae380c74d8ed907ee04140f193030e22201c3a4817504b94bfe1798ed8a547181476cc16f09c600e404680611daa12842468e031db204140d6815d259105be0b792a2a58b02f437e8701104e205c378879300fa000c1d552a380724b12735c6a70d4a483c71e416f8752138c03b81eb00720234030816f275a4d8c30c8ee1262239ac14f92ef017a4a8c76b52ef834a38f2951c361055201b403b80610e02205c3c983b30b4208ac01380fd1df139ae9c68e9a82df00e41d481eb01763b84210808d0c0a01842718da10f26205c380816f0179368621083a90d4e1a9403b855100c236841ad83611b4e4c741b183b09b4f1a9c205c0990815368621086a70d4a01dc2a8806107560ecc1e385af1b4d352e75082bf04c900e627180770d4e192c31f86a50d5200e406e80e501ce037c71d8d45063236840498e6b08523be4994920f1c86390471a806f0942352c1878df51c9a480e1778f038bce2ee2735c4e30072039406f8da10126039c71d8d450632037403b81eb1df24c147354ef980da0aa406d4da18d4e1a949078da09cd70ea435386470c7e1a9435480bb0b9a483c7218e4d1c6a179c9d84e3b8d4e1a949078e3a9a8b1a9c352920f1c6e4e7c6d044079d564e7c6df40bb8c8e18fc35280ba83d31c7c3a287a103d100e6271803904b70264353842f080d00e60d784e300ee018435386a504b6105c2a885531a8a00e477784a1091a381c77c810502ba051c38588270e62483c0e98e4287db0ac495140398072096c18c86a907d9352e323863f0d4a0aac30a86fb0b9135161d484191b864c4212dc039053a06bc271808d00c202f437f87011052205c38f87450f421c3c12d8d4503d23bbc2508e07020a12340a3815d1df1351612d8039053a02340d78061017a1c0440b870f09c635146a98d4b05624a8c7818e6b1d6d) (ReplayFast.packedGroup 6 0xd84030807907550bce08193b71d05076e7418ee10d4e191c31f85cd1daa16bc6884103831e0c6435380390d52040c006418f801a039c0ed92ab1d2e024c3b8818e83b700e400680df001e039435386a5080e35140b781db271a3a9c36480751515076e00680df09c603946a2800f080e01dc01c80dd0d4e1a940ed82f3275601bc38386c91386036c153823d1d510bce35386470c7e1a941d485af0b9a26c49518d1483b700e400786a70c8e18fc35284270b9a3b642d78d1503b61b241e48f0883b71a9c21d8c82801f003407380dd007201dc35386a90856186400792ab1d5e024c18c892501b60ac40c7ce7b001a039c6e64107a5a61e42081c075149d0036006810700721ac435386a50d52040c0ed93c305e60c6461e8c410c06063a179c00d03b61a9c9bc92510e61076e081800d082e076c1f692fb05e63b5420c8ed685e74bec01c86a70d520c646e183ef1879076e08386b10d4e1a946f182f325ca076a179c00d03b608e4950425b84de2b5a0edc107001a1ac435386a503b62c4420d8de31d81076e00681070832107c75c825b1d81040e00681070d621a9c35281032786076c210841d1bc60a16353920083b71ac435386a5031f378c7854103801a041c03b81031d36063c9a283eb08360a14753418f883e35547748ea68207105c1b3400f86ce3a5a006c18f020e00e404680610d4e0bcc0ed938d1caa02f437f88290e3e1d143d085e90d8600340818ee11daa494476b870b0bce4ed4007825904d609bc6d980f1015d040e1ff8e5505e6023435386a9063230f449481790016040c082825704d609bc13693290d8e48741b185e713661284777400d8d8617a4179808d00c2063c08381db271a395405e86ff10521e8401c86a7001a3b842d589351dad003636185e905e60234030818f020e076c9c68e55017a1c0440b87930dfe20a43a2871f00721a9c35286a9063230f4620892902f20034005810304ae09ac137826d0d8e17f41d946c79bde36fc73a805712811b0e2f482f3011a01840c7810703b64e3472a80bd0e06201c3eb8701102e1c3c74d86c31d5600e454393c113651b0e0ed938d1d3617a475582f3011a01840c781071caa02f438188070fae1bfc41487a100721ac435386a506aa483c9e0887c8bd30bcc0468061031e041c0ed938d1caa02f437f88290e8a1c7c96792c3056201b401c808d00ee1a9c3548319125205e4005825704de10ac06d80f11b79076e0c786c703b60bcc04680610bd2181405e8703100e1f5c38088170e1e00e43618e9326ae1d1a0edc5e9031e0ea40ed870506321b1a382c63f0c8e173408380390d4e1a943548c3d188230ec2fe8704928303c405541db831e1b1c01c85e905e602340308605017a1c0c40387d70e02205c3c9818f0d863a4c73b81db1b421d1e9e08e8c83b703640ed46c38472063a2f4c2f3031e041c36193cb0bd11b1e11c8e828d8710ac0c781070e8e38ca2f4c039011a018435386a9017a1bfc414871f0e8a08e47418319125205e4005825704d609bc1368da9263239420c7c107007202340308eaf035e063c76382a5017a1bfc38087031052205c403871f0e8a1e8438787d70bd23adc58886c3271a398474b46c39d5e3b1c0d780391cf625049e08ec08bd3041c75781af011a01840c78ec7054a02f438088170f261bfc41487a1007201dc35386a50d864e3474b85e9034a0f1c43e939b1d791b0e76386c7085236820c7c1071d5e06bc215818f271a0ac43618e970bd20f24762418f820e10ac75781af1a9e00e4046807700c21a9c34d86a50d524f4c73d80bd0dfe1c0441488170e3e1d143d0870f031e3adc588836712823a5c9cc93d51d81063e0838eaf035e00e404683a9031e3a5c9cc85e902f20f1c1e180ff02063af47598dd300b24a7a5f8c31905de2ec2588c6a725f92506250848d1bfd1d1e03b83668d8f0ea431f86470b9a1a9c3528eaf1cf63b1c76085ff8d9216bc68a45e9811a018408393cb017a1c0440b87930dfe20a438f824d00724e642ff41a59d5e0d8c7634107807201dc35386a5056a0694036938d0552041c20b85e90e8e1b0c3638ee101fa036c4e18603136d1b1e9e1803900ee1a9c35489b306321cc449486fa8bd30aa41d484ab0c324c42083c10705e706bc977936303d5041e08381a505524e3403682b50072023403b806107fe1b0c17980bd0e02205c3878739162217a436347399dc203f42558bf101b517a635386a90bd11b1e35386a51d563a6c36480fd1386036a1ffc429085604240b9836506c626ca1b2c4271da90d8e35386a50d520c643648c4082e710ac2138ef68213109c74f4107834a0aa49c68039011a01dc03086a70d4a041c30c8df9017a1bfc3808829102e1e843c9810906ca250443e8551275a0ffc1b183610b5605ca1b2c08d00c206949c682a9020e18646fc80bd00da00e403b86a70d520d942f4c31912521792083c1a5271a02340308107085637e405e86ff10521e8421581a5271a10a443e4107834a0aa49c68039011a01dc030842b1bf202f437f88290f42041c084ce9b1dc212ac2d58ed6820f023403080bd0dfe20a43d0871f034a0aa403680390d4e1a6c35286a906ca0c6461e8c41279205e436486c71dda003408481071aae100c9c185e90e720fea5f8c70b1dad2c46154938d00da00e403b86a70d52))) (q (ReplayFast.packedGroup 6 0x101a0a3c0d701763b8409f81bb265e38f427481db0bce06340b740b78c7e003c06b80bb0c8e173406a80c90c961aa405b8e891dfe4c741ff80d701763bfc98e863f0c8e173435386a503863bec364938102ea345205bc00f01ae02ec31f86470b9a192c0a3830f067606f430180b7049a4e241f785e91c6a063427145e985de4e5a1f7c3ef26b64cac1f7c6a70d5217a205bc63f0c8e173435480b707de3a1c73b8e910632179c9e346038c7e191c2e686a70d523a4c7088ef705de3c342d485e9976e05d45f743ff861e381c1778bb70632352a1f7c2ef07fe0c646fe40b78d5202dc18c8f0286cf00346b9831907dd0cee9d28147801e035c05d80d501921aa40e1814706ce17a40c7c33b1d4d003e0c7800e8bff004436d88290f224c02007c00d1afe003c3548097054e17a60bb8268831f1aa40078097054e09a4010818f095703f421380da831f1aa40078097054e09a4010818f07f303f418bc42901b5063e30c86a9001e025c1538269028e05de07a8108828f18fc32385cd001a1a9c3528d711b2e361c90a85ff1b21042601080a7803201fa03bd315014d003e323863f0d5201dc0078533035e06b40f58ed71d063a6c7708e030942179c2e68ed503b616bc0bb8c54801f051c71081b3001e04246f84147835e06b40f58e03021312840844077a5ce00340c786190a660c5c25580771afe03d4764834f013b00346bf806f07ba020c03cc04b00924cea03bc64b0c7e0c3c03c86a50d520c6403b8e891c0e3bfc03281e3020a0bbc5de8bb90bfa1cf411140778632192c31f830f00f21a9c35483ef01ea02740a38c3d00ee179c1778e92828f0c641f780f5013a0fe424685e91d2637ec9988e8b03d2018c08288291d021c341a7814702b638d22f4c0f500de01941778e111b8238040f488290dfe0d3c05e8df507ba038404180491b39178e1fc89b306c63b421fcc4e925520bbc746409d86321a9c35488e911da2ec45dc83f700ee179c1fc81051d26078c614814b0e22201c37087490022095c019809d04d602ac6df44ab862e1864299863f0c8e1aa42e685e309563b5a2f1c63f0c32191c2e683170a66192c0c7830f0d520c642f18e891c0e3bfc98e82ef176d178e18b86190a660c64325863f031e0c3c9d283ef085203d403486a70c7e1a9432485510952134404343ff8d520bbc7028e1100ee4ec21f7c00d0d5235c46b192031b2d0c5e30c85330c9618fc0c7830f00f2003435386a51ae63a6c7508e771bfa3aac03480f505de107405b83a905d630a490783dd1c6e03846d682f18092020a175c6a70d4a3a9c3e582858d922fd205bceab1a9a1a9c323863f0d361a943548e9f0b9a02dc5db8bef1812301418b84eb09ca1b142f186ee84bb192c31f830f001a1a9c3548d711ac635fc90a8bf0831f063c30c853306ca09740c786190a660fbc1ff836500f20a1471e83dd05e23a72142c4a1075214cc97385e90c063a24721828500ca4f0c1b182eb07ba02f417880e11b71180e18c84a10d4e1aa420e85e7126630f427481e91c8e20a437f80bd01c236ec1ee82f08bd339341ee82f1031a36fa12ec06b0c9618fc12e43ff8c7e191c2e6836501ea1aa42f48ed71d063b5477086fd0b5e179c1ff45e98c7e191c2e6806b0d520c642f48e891dde3bfc2d7893124cd17a618c863f0c8e173435485e90bce3154995935a8bd318fc32385cd0d4e1aa47498ef71e1a16a461d8c5507ea309a1b3c3190d4a1aa41b385e718ba1b249dd43678c7e191c2e68ef71e1613a41b34533a772080a1f7c18f0c3210a41f744ab9d063b5477085af0bce101e0ed83ff82ea31521f7c42707de3b5c77d8eff06321b249c043ef87de3b6c78583190bce4eea1f7c63f0c8e173427483ff06ce076c2f38ee086cf1a9c354831906c630ec74985a91e190d9600686a70c8e18fc3548d711afe36246cb83190bce30f490a84a10b9a4ec46c3425d869e0c1c0a88017252506963d087450e3e13a400686a70d361a943548d711afe350c0f183191dea4f3412e418f8d4e1a9430c818f241e00346b980f51c3601ac7539347067506267508eab083a39dc03287010e06205c40387930fae06240d28ea683133a84755841d0312386a19dceab0c8e18fc74f85cd016e36d20c7cea10c323aac20e8e7700ca00346b980f51c3601e49738e37031e02f40708dad0126012405642f1809203d40358082831f3aac20e8e7700ca1c0440b8793031e06962508e9f06c202dc1d9418f8e06201c3eb8eab083a3a9c2748532831338fc74d407980f20a7414d8e8280f301e474d4109886e02ea081c061017a018438088170e1e4d440a2407782063842006c07725660424006934e82e74f2c72a8e968213186403b8109271a0aa495982f0821304243539327031d0426006833b00ee03640d2938d031204240b9418981b2034c30c938d05e21a9c35480cd00ee0624015822b0c8e18fc1d485c285e7023c36f42f1801a0cec03b8e2f09564d9a084c1090bce12ac2138eee834b036403b84ab031f186403b92b3001a0cec7178e1705e24d9a081c5e71bf902de75585af1ced01e61508e7680731e3c378400f836606dc705821d1c55003600680e701ca00e4007818f00f238ec0d28ec080f3023401c800d016e063c00781031dc201dc17982a900da1ce41b284ab1dae16ac3d188170f26) (q (ReplayFast.packedGroup 6 0x1e430c80b71afe3b5c74d8ee10bce051c76a85c31dbe08ac2d2801903da482472f85991da6161c69840b78c3201e400782a9271a01b400686370c8e18fc35686a9016e36247508eff0632051c77785c31dfa08ac2d2801903da482473385991dca161c62640b78c3201e400782a900da191c31f8649016e03d40a385c304560064013808307f2070c1f384a8828f10a407a83dd0106005437d8543088d02f61da84a8816f4e346fc82a900da003431b86a70c8e1ab43548d971ae610742f38319187a07a44148805016e361c3038d950b4208ac90881ed1b06165c6b68587189d02de20e800d0c0e16946ca409d8d52019c4978891040e399203cc00f271a4b9c036800d0d4e07ac03c8d7f1dae3a6c71e8edb01ea106c27486191dc237e42f389b5013a3b542d587a110521bfc05e80e1256a36ca053c0bd0e06201c3eb853080f3003c053800d1b1203d4036807900fd029e007861903b603d4154938d00da191c31f80b7028e0ea42e180a7045502de07a806d2569020621a83ec801f02dc040800f1c2e38740068d6502de08cc70a41a5812e47fa040c081001e0694741425d855e185212cc069009a020a0d2ceaf04763b7a040c6a70d4a02dc9078080831f13ac27286ee831300346b9921506c63642040c0b7001e00340408d891d123ae40b782331ccd020600780b70102003435386a5031209640c78d711d1a01a427486c9137e0d940d2418f84b2063c03281a507fe4e7499f41a5883a063c04b93d3035e023435886ad0d52069406880c504ba05bc14880a704cd097600692151b224d0405e8703100e1f5c9e04259831e00346cb816f04b1063e04b800d0d5235dc079816f031e00640248e2904cd063e00692231aed062600780b7001a09740c781891ae239dc19d82f0831f003c35880b70102192c31f86ad018606ec18782b7050a05bc14493128313003c04080b704ba0fbc20e864b0c7e06240c7830f07fe0a121b2c0492695063e05b841d031203b40498081001e0acc03580db031e0cec1b2418f884e063a0c4c065001e02dc12e808127a606bc04682b705e236b4071818901790fbe00686b10d4e1ab43548d971d564e9c785816f09d20a2473a826d15ad09762038e9684b33a4c1198e74834b025c35886ad0d524b44132408184ba1ab4358800f034a025c15786a904ca09a40f78291016e03b400c863f0d4a192406b81bb037a1854040825905d7003499f8d7084bb1ab4358800f034a025c15786a904ca09a40f78291016e03b401093608103008400c800d0c8e18fc6bb85c907ba02020d2c00f034a3a2475c823b1df906960d2800f0c7e192405b81bb037a0adc175825d00920962175ce971cee08ec75442b7801e0adc1788406856f1ac4356828d0c9618fc187800d0d4e35cc74b8e771d4e37f427482ef05d62b220d2c00f27a606bc046800d034a36247448ea100ca078c18c938507fe095e7508eb90d621a9c35286ad0d520a346dc826f01c62b5c12b8ae10e8a20a437f80bd0a5e483c77d41a5801e1a9c35280b7241e0fbc20382f106761a9c352920f001e4f4c0d7808d001a35c412e92151b2201940f1841b034a20a437f877d017a01ac18c81af011a4adc174815101fe05e439188070e920adc12b42f18632003c9e981af011a1ac435386ad0d520a3412d82f104de038c56b889115ba13a41fb8e8d017a078c9d4425b801a1a9c354921504b6356a203c31901f61a9c352920f001a1ac435686a91aee3b04274892902de0a2472c8ad704e24b746d843ef8d4e1a9490793d3035e00346b98e971cee3a9c032841b09d20fbc1ffc04924490fbe35386a5241e3a9c07d808d1b5a038c05e8703100e1f5c0ec85530a610d9e38180bc86770124034934a85e31ac4356828d0d4e1aa46d88dbb09d22b5c175d32102df013491240b7a70a003e006863f0d52192400780c901aa068c05b8e211c4e359470b809100ca0a8430c85331c5e4e249cf826504d2107470a8d9f04d6006401f816f00ee03849ac8e130a5606ec12cd22f094d05be0068d65081a482471140b7801e0354064800d0c8e18fc35480b702de35fc30c82591d3609a4017833a84b305bc30c93791dc218140078e8324323b5c0068d7f016e068c06180cf0bce0bac1b393cf07ba0bc4032800d1afe02346d980e1017a1bfc41487450106096402682711cbd0d9e43d81c485d7030c0dd809c82df05bc05b800d269236220b7c619016e003c06a80c90c8e18fc35482eb037a0d9c9cf8269005e0cec0b74367801e0bac0de864b0c7e0fbc1878619016e030c067836707ba0bc4325863f061e0d9c963933a85d7192c31f83ef061e186405b83a9001e035406486470d5207141758269005e0a1419dc5c524150a1600686a70d4a35c46b18d97242a3644177828485d70bac18c85e306750bae7558e771bfa0bbc17543ef8c3202dc1d4800f01aa032435481bb0386076c1ee83ef00320124134814687df030c0678082828f3a140a389b306c64bc20a3c4e9028d0cee35386a917722ec42f38e2c83b700346cb92151b2235a41b18d73273e06346ad416f801a356c0c68d68828f36ec0c68e46816f023400780d7261602ec98880b71dae3a0c7708ed524320d842d781471c0604140ed85e71d3605bc9c48e5f007e17fa0edc63f1d06035c05d8ee11daa16bc32385cd0d52) (ReplayFast.packedGroup 6 0x1bc25547c5834e4c0a3e1c6a326d11ef602b82128f631a7493d407d80c201f22f9c69f0be517be34f85ee8be31a7c2f845ed8d3e17b22f5c69f0bd513c635084f089db1a84276458d8cae16322c7c6570b1d05e60468178875f019c1d743ad80ce0eb21fec09107f90eae03383aa8767019c1d943b180ce0ec2111c0650445052e031814a8293018c0a4414580c605121fdc09107f50b9632d82e485c7196c17142e78cb60b9a236c65908d911ae32c846a88d3196423442e18cb60b82200c09108011a2e32a868a8d971a74365431d8d460c72279c6a109e513be35084ee88831a8422043218d460c8218fc6a3063d1a3e32a868e88cf196423346cd8d3a1b322c8c6570b21162632b85888b17195c2c541eb8cba07aa3d7c06b25e91ea640f88108f47207c3fa4719903e1c623d0c81f0fd51c2e417870a8e9f20bc3a74729905e1ca236ec8170db91e7e40b87c28e6f205c39b4787904e4be23bdc7870ef51da63c387688eaf1e1c3ab47438f0e1d0a397c7870e5d1c763c3871c8f3b1f8c3f047938fc61f423c6c7e30f791e2e3f187b08f0b1f8c3cf472d8fc61cb23c1c80d0ffd1e0640687f68eff20343d7477d901a1e723b8c80d0fd91b9e41d86e68ea720ec3fc474990761fca3a3c78510151d163c287da8e7b1e143e347398f0a1e3239ac7d910111cc640387d68e47201c3e2471f900e1cd236dc8290db51c46414878a8d5720dc355470f906a1aaa385c82d0d551c1e41986aa8e0b20c43554633902a18ca381c8130c651b9e407863280231b9c00846e18dc2004236ec6dd00211b6e36d80108e030c640d7829d06811bfe082806325a91bf603693948df7196c9bd46d78ce64a2a34bc6750d2d1b56352928c8da7025c93146d1812e4982058c0930161166632f8598845301b4114440581321012204c099081108c60368230845b01b4116422b80da08aa117c06d045d09a604b826884c7025c1314265812e0992133c09704cd1b1e35286d68d8b1a9436943278d520c9a361c6a50da11a6e35286d488ff198423f45058d4e1412283c6a70a0d142635385088a071a9c28143bb80de0eea0a8c06b02a1021e03480868157024c05540af812602ba2cbc65f0b2d167e32f859e8b37197c2cd459d8cbe1672242c66109091206330848088fb198423e44838cc2120a041c06901051a5632e8694865b1aa419643298d520ca2192c6a906491a4e04a91ec830702540c14181812a06020c3c095030d142e353850a8c6f0fac007407f812e01fa006c00d266d1816339926e8c07013490d45ff809e48822f4c00d1b19178e0068d888a6700346c1452f801a35da275c00d1ae513960068d7089c700346b64407801a358a1fcc00d1abd0fde0068d6487df00346bf43ed801a36521efcf4103223c8a1b2c1bb06c701ac96042f18eca0ade40687528313042c0c4428580a202b212dc3330511095e07680ad812602b210ec06b037605420f5c4d5246107a60f4818d0316403a0f4d045032242b20c4c051026505ce0de856303b1051e3ec8782816f1af41a8409d8f0a1ea2019c04d24a9003e00793750d6200cc1aa40818202054c0a24033801e4dd4019800f010200346bf8e4500da494a040c033010203d40078e4503d5020601982a9271a01b4007800d1b1235cc30c8d970102364436485e7001a08746b18d690d4a2a9c0a9936f1abd020604a81c107f101fe3548d488067003c9ba803280f300346bd4033801e00cc76b80950d4e1aa403c816d043a192c31f830f030a3a6c2f386191dc101e615392f68067003c10e864b0c7e0c3c0194077841247ea019c03301ea01a404a86a70d524df2019c16d030a087404a800d0d4e1a943548d711b1235a46b18065054202440d482ef0c32365c20e85e71ae64ddc9c4939f054e09a41358d6d1ab600ac070803f00ee4a441fa81c117ea1b246c8400f801e4e3403c8e270a6602047128067083202749c28e1d1c42387c0068d6501e64e3470d829d25ce01b40b7807f1c2a005c0198049009e09b40f48d9f1c4637c4071840d036601da04ec079001e4e3430c853280f302740078079001a35fc079806d00fe012c024936b1bb1027603c818901e602dc007938d028e05cc0d792e700da1ac41a8808700fe006400b804b009202740f4825b05d24adc3c187d90e4a095c6ef81911b71095e35386a5241e095a12dc06d0c6e191c31f8313045a1a4c1ef85c284af06bc9df84e906c639c20f4c06d03760bfc0a8409d8312003c036807901e6051c358835100fe4a74024804b0032021c1de86ad271a05bc14480b7063205cc0d792e7056202041158229013a168417482ff26c64adc3bf87830f02205c3ec88070f261c943a493bf03d2399c0ef825683d306bc77a841b09d20eb49534189816e0c640a38079001e4e340c4800f0d620d4412d801903d1062600686a70d4a365c907818883d34e340f480ed01261ac4356825b03da0a24055425b81020ac4036863f0c9208a417f936483d300346bb86b10d4e1a94356828d241e096a05bc079001e4e34036800d1ae603cc05b807e828f003c03c814701f20aa4036864b0c7e0a141a781e8850b03e40f5c06d00fd07a600c8015272a08ac184929b03b706ec06d4147801a0d3c6bd40b7809601246e781911b5901e63588355001e4e34036800d0c6e191c31f86ad0552))))) (q (q (q (ReplayFast.packedGroup 6 0x21340e78ed3a1423cbc768c23d21653b262ba82511d8f0fd42f84ec588d23b061718ebd8ed21efa75cc093012e0254811913b04de44f275bc4530a113ace10288e49c3300540138212903f1a8c04b80950642386440f4eaf8bee0a32755c251064217b4754c7830eed3a9e1288a029d4b024c04b8095204e44ac0ca908e9d431e0c2f64e9f921e0ce45044e9d8af2194a74dc015004e086274bcd8d0bd93a4e0ba89b69d23026404a84590a92142a730c6a30e15228e04c889f177a228a726c6a31c99397e04980951cc2397c8538191207d3986730912e9ccb1da47324e8b81260254745909a9d1b024c04a912d205606548484e8ba26e065481a4e89804a005409d4e87859248d2742c099012a3a0e22c85089cf7267425989ce8ddb1bb42344e77804a03240a84e7586660afc1ac4dbb9b761c12738c9ef08cd39ae35e83589ccf14543554e65904a1a2a730d093032a40b272fc18b031a402272ec191208d396615681f5045505169b692bd028939561548e469ca3196c3854e4d84a220ac996831c9c9707ec0fe86529c8f07b4115440188320d841d993c50801391620e83610b5e0eca721c5af0761390612291a49c7f0a840db930e9c7b19ac3664e3b81f206f406d48399072206271bd1f90d1538b60358e2c9c6b15d42c74c5598aa0eaa719d01102ba3fe2716c06f094938ae21a86c29c53015c09c4e238f3a1c3a710c403201d387e23284c49c3b04040828ffa9c2b018c9644e1380b600c2708c1df04e24baa707c57f0d02194a701c42d1c05382e2f6824d0649382626584d1073d381e16a83249bf70ce422b91f124ed3766056828c9ab715cc2c549f58e921f9a420c79d108127262ee86889333149c35f48d98a4e11f209ec10d030104de09e8017026d21e670389991bf623644fa887909a6272243ccdd9011a022c6ad8e09039e21e2704c72f0fca12bc6ec855c9c0f23644fa84cf1bf53816229847c9c070dc41dd4e018e5e067a6ffc7a10ff90e9e2fa86be873b0e7400d83a69bfb49bc32085989bf723643e589f49bf30b1c3b482e093f71a744f7c78d0e1d2776296850f0ab1257e292845308fd23664f7881b11b227ec421895f0bba27724f7c95f13ba1fec6b689ee9bbf1edc3f485890c5a119a4bec451099611fa4afc95f12f9365e229848292bf14844af881d11b227ec32a869d0e09356e6ad819e92bf365c4af88d913f619946ef89c9097a49d22f7c82b0ea617ba6fac6830959370634183089b2f23644fd86651b2e377c4e48dc111b227ec3329275096626646f8c3951bdf11442404ddf887e23644fd866512be377c93a4de78e0e1e0c2f8436d8c9a16642cb805b06da0e7a6efcdc1095e12dc4cc85271bbb114423f474d8ea61d326e0cdc11bb314844be4dd3865e06026e0c11f11b227ec32a869d0e1e1cb46e04dcf8af6165a6e6c7530f5537161ca925a9b870b141714dc1811a022c0cf4dbf8a5a13c26dec08d0122354c22587cd1b771ee42344db98cca49d26dbc7dd0fbe1edc6dac81d08d2188c93a4db38afa15ec0184db188a6140a6d6c4590a0936a615d92fe9b430cc435f4d538a22354a6cfc61301b5236646c894113913676265856e9b2f12bc93a4d95825e067a6c8c67b0d3536363c1870691b3146c46c89ef0d3e19ec048808f10561d4c2f78d898bf61b126c3c6ab0c3e49d26c1c82b05924cb41904d7f8cf635ee2a4869a9aef4e2c34448d98cb623626b9c2c9064135c60f782629adb02440478d549ad3195c3834d65840e09e26b1c81d0ff9357e9c592749ab704bc46c4d578852111406d4d558aea17c26a9c44b09e5354604980ed01b5353e00b82129a9b0154056434786320d1a6a5c057043135266a581ad1a91352e6a590ff036a453a6a5c1b3035e06dc8824d49836206bc8914d45837a03ec18b4d4380c61f6491e814a9a63197c10c4d11a71e0d060a3834098b300ec1e183ad18ab00e403e4c4d8a46060c00b80ac9877007c0c14c2988b2140a613c1bf0226060227ec4fd0d252fc633d86c497df06cc1778144977b116429185390a052ee608681b903012ede0c092b10236140a5d8c3e7010d185e30b86be8b7707cc3de45b58b6a16ec3294b118b06194a380c2ef0e010dce1ba83730ca52b761b7839e95af0d3435f4ac9884e0eea553c45108f92a1e3d487cd09d926fe0288826936b184436149b38ec60b924d8c3490d7d250633d85410d3524ce02b924e925f070c0a84925832a40ca0edc06b03b523a61ee80829123186c35f487d81b2111a43dc35d075520ee02d839e906f0b2418e483587ca0212419c6f125be203a418c02f043120be0f98218905b4ccc370d23b0dc120a62138446904f03c4056481fa65a20aa40bc369073d205601783a090273714999481183e6086a407c1ad020a4cca145c57323f50a1e14586bb050d203691b858e90171f24276480986d20e8a403c0fb03b10dbe1b7836d0ca5201633d85410d851ffe02592228ff31c3c3ce85568fef03ec223473b8e7648ec0a546ff82b21bfa3fac05304ad1fce02882568fdb1a0c187430d8d060c1a182c3050c8a0c323f5c1050295040e03681028d9f1a7436746d9889a1b623f1c08f267916ae04885aa8fc3108c9e047db854230a23ecc41b26011f5e34e931a8fa31a748f947cb8cba48c23e3c057249502060d380808957) (q (ReplayFast.packedGroup 6 0x39ee30586790d85393633386889c0711446a9c6830ca5269e0258084931f15d42c449818c461894762492d8cfa1a6a48ec4590a06380c25648fd8cca1a22479c5790b2d23b63c587ee913f029444ac7070efe1052447c6830945215e1c883990061214602a80b09093196c76a48479f4a466c1e1919c903f15e43ebc3b50b911b8675780808dab19cc34a42778e0a49a41704081810209dc49f865511da39dc496808104ee24fc0b388950126247405290690bc210fc48d46338caa12f428d8d5e84ef059c05bc6750d2902060b380b7024602040b388ad130e02947538093012e417205bc0b7059e020413b863313aa280c42689bd0a1e22b4128884d137a05d440f46978cf21b52319c08104ee22b4501898713aa268c34b82510d4618cc05282788d2f020475988ac8c67145c32c91f687e3081c2c8427782ce1a5c0b380c9017e009400a827703b204d47468175019202fc0128015113e1a5c0ec81351d490cd62b986570ddd04b60658027045102de0408167122a02dc09688fd04ef059c06480bf1d0a1af40ec8352849f388c2ac412d9206032405f8025002a02540ba869711f221440ec8135039e049c84440b782ce02dc0ba8277111d048e2698698816f026442b408182ce39dc04c8849066a02dc481863310ae23e428f88470caa1a8c0498089012e02540ba86ab10561cbc3e48d5311e602941f890272032067c0ce824f025a048c37080808c67213447e817504ef025c04a87d7228502de73b8167016e09dc42688cf1dfe195435186ab0ed23b849c342778caa032c01380950a2a05d416786a321fa1aac3bd831f05de08a48a040b790920cd40b380b70caa09dc319898f130225be290896e930309441678e4d103e0ce40ba89a71d16262a319c251059e024c0128015012e147c40f905d032204d48674277866a273c4ce884902ce02dc04c8093012a147c4c080a520563a4c745850714123a7c13b40b782ce212419a86330a4639ec167865504a2143435186ab103e1d5c05b8ed09cf7212419a81670c66148c4c08e931e1918ce0b38975014a024c04b809520ba3b6c81543378c661e34233433582ce3c2c19a88f9109a23f40ba83368faf094448743378aa6032405f80951e12214219ac84902ce39dc19a42778a561f5a05bc0b7014a0ad413b43358cd2146c2a986550d4602640498089012e0254387870b0f3a206c90392751cf60b3c28d82511c9a450c88d905d236e0cdc19a809f031a4b2c20d855a9cf7024c04a8e7b109a3a4c772902a9e17146c32a86a309663c2c4ed812710a1394693a8e5110353c2e9c584569093223c785889d0a3e2122786c099012600a400a80952056452c2069149087e0e7a785c1670196009c426889f0452223c73b809502ea43f48a082ef228d3c260ec81cf2259228e40d9281270d204e40981d29093223442482cf0caa227425d812905c61d9c3b4878d104a11a4903844b11453c161718f038ed2209493a4eff8a4214544b84efd8126005404b802704320a3a143c093012e0a3414385f91d353bee26b847c9def19a48fd4ef58b163bc63b887649d5f0ccc0498097057e3aba777c2c7024a0b8a776c2c705c524b6496851b1dda206c385869f12713bb6334845723d61a2c25784b31236175c491893108a202f633f80bc9dd302941fa904c92fb149c4be4ee5814a2602770c4dd109a21ac09288ce9dbf427c0c68ffe8fa3195419c87d09c0338043554edb84a214343518655121e3a4c33485250a4639ec6af4ed98a4607620b3c16706253b563b186fa9da305d44b84eb990364a0437d4eb78aea162a752c9b704a2397a745c099012a14f42834e5f812e3a9472f818d0322428a72fcea50126025c801818b207936d60498097012a05d40528eb9205209b481349db8a2e1954259870f0e0a1e346da492987ea17aa459c4b51117112c234416782ce219626787ca909b026404a85251d6d059e0128015026602fc9118e77012e025426e816711da214445988f905920b8c28f87670e361cb43c6884d10ca3a2c06580270452026422588fd177a3b4448148658a3e032405f8099038e07640cd817510af2ef447e484d9cbe41fa26ec4dd109a04bc43244dd824e0494464416789ba147c0b344dd804a005409980cb004e08a473b80c9017e137476b81d889bb219405f80152446024c04a8ed909ba056c0ac81cf1e86134c4c744dda14241d417790a682cf009400a81330196009c11480bf244639dc445885711720b1c17187670e361e344ed8929038e0d3c0b3807b1236137476a9077047241ea76aced502ba0bbc864416782ce3cec1778f329253026404980951db22ef4494844b1d1711a40ad815d1e5d276e42b80c9017e24b40ec84b5039e05ac857807b09aa246a445c025002a04cc0658027045202fc9118e770192024c04a888b13b63b5c0ec8ed91d16135476d81751e5a05648444edb935a25540e7807b1e5d3a2e7458175135a12d40e790ae9d170254796815d1d153b668398ff9031a41d276bc67509a649ba76acf3b02ba439272fd079063241ca4edc2cf012a213443582e302ea1d7c839908d265a0bbc18f488b9d0a009400a8133019202fc29181d911163a4472f89da91170b3c065802704523b5417187670e363b44748888b1cbf0ce472f4ed1896a073c0b58ed121413b5605f80152446) (ReplayFast.packedGroup 6 0x19ec2a09079095a247422488670a22119a90dd21503cd47c636591f124e9485608f897c9c47388c2ae51e989fe060a8b2c63b0c6a12b28aec1951e39456e2b386bea0d7084c2ce4813834e204a821c19520d53b8e0ca905a9877065482a41e58f6e119a02fd04303ce30ec0aa8281078600dc1e38101023e01b402f8ee3108a4af48ad897d0a8214e4430888710ce1964225869d0a22119c3da87c909da13bc20c8361035a4ccc38687150db61e641d9866b03ca062c8ae5035832a062c81a515b85020f241e391e8a247146c2ae4f2580d601bc25280d3019e3c92885c3bd01a6033c037806b0046004c252839f1e4b257c90a85509877079c7928ee302ae01bc03584a5224614e49528c3b2215448e4369105097a2202885c0691e293c9603481e71dc63e1c95281951e493b8e1de80d301823b8c22350e7834e416608093329eaf06d499942819eae0a0477191229f8f100c4af839e9eaf3cfc1404ee38aca38b21a0c3cf1dc50a0614081e71eae4a94037806b22160404036915b023e494c067801f2062060418a916503660a841778bef06821c4a7e2c19503cd3e0e06780c1003e004c95380aa9eaf030400980ad0502079c0ca806f00da416411e906c931b03940e9428180d201bc0f3898d1f060654790806900de030400980ab04d63d5c1408fbc9eaf01a4037806b1eae069c080815326661c3498b806d1f56033c00f829b03c64bac18a8181245d0a060608013015601b403780691f560a0413f8f9704663f1a140c0c100260a04055498d80de01a44c68fe91e7f033c060856d03b12636034806f077a008c009898d08c611941cf8fdc931b01a4037811f131a3cfc9528f209e7f01a40378c3b03223dc24c6c4af00de01ac4af84a50a7244144c684bd133d3cf601180130a4e0e7a704c64d0905079e037806903ce38248738f3f00da01a490d8f3d1f523f8c11d8fc50c3244ac93184cf24f5486e034801f00260f040998f469e7f486c79f50f180d601a47aa83c11ebd439e87383cf258601bc90d90f0a58f19fc25650e780de3824961921b21cd4b0e70483c30792486c8744e0983ce0ef4011801301a603047048446a5831da417341e783ce4af62958e2ca56f1a2c8f2d28305c5477e1e283cb1fb947768f291dd07a2477a8f2c3cd079e47928f0c3c307920f1c8f052b5846a46ba959c20b05ce4aae778859083cf486c0f352a99072210a953c33103013fb67f683bf1fc54a96060801301594a8e22888d8a54319c4937529f81a601a40118da7253b18dc2f152918cfa423a445c51111153c0e7819386a1f7189417150ed90364a047765097a12e42ac0c6900c83cf4a340f3806900de3cfc87790f107a243b42b0910513a2175494e41e7877a034c06081e707920f1c87c90fb0ac2111a0f3c06903ce44142698f43077e4a4479e41e780d23d1494681e6a53b176c4e39293a49627120f3c06903ce0efc79e929110da130c4e85291877a008c009897d073d079e0348f430ac2410a0f2c1e703ca1b9a946c553208549ee2fd806f00da16942e385e113e5498e7fb83c11fc921ce440927525121a3c33188770bb621ca930c5790b31496e326864109513f267e48fb0a26715cc2c45043877a43922e5d28105cd171e2e586410b8d40c681891330322410a818c195031640c21d3c65f074d494e037806b22160554855524b8cfe41e2918c6650d9548be0c58f70a44b008c00985f50741446e33c911aa443062c7a4521d81a6008c202521b803e004c099521986c20fea61dc0cf1875485633d913ca413206c901d28105c1480610486fa9147228c3474f639e2a3cbc787818d1e593c569008f1503223d8a900c19503163c4a8ffc20b0b21441e2fa85968d9f04e40ec806b00d2441a0a1c50f0d9d05060a18141259947ce378878f075547b62fc9246a36f19dc8b0c3110d29455e10c914f8bf21afa8a5c60512b931661ae8c58a29301bc03584a8a28f3bc4170512f81a6033c037806b225e15428a1c675227941de036806b00d2450c7a6816320ed450e036806902ba055c799513d80de01ac22884a8a27723fc11089c6a25f11642545107a14a441c79c806b00d244b60a98f50a20f01ac85280691efd4296852815902be41f2852d0a502aa441a39dc73b044544ae00f80130271448e06780c103b13f261198fc8a23701bc036860b0b9544160f590e4a1fb07641aa50e581a603042234873a0f221ca86dc23b1f21433e09293869efb3dec11d8f7ca14f08f412291569d4b0cbc1aa4e9f9d3e3a92851c2451e613b4e03680691da5424e86d8f37047a4312848cebd270d423e036806b05aa0c3a83fc239046a45ea83dc8ef0442257283cc06f00da41ce2bc85c8a0bb01b40358304a08f09a413182d5208b0cc4193503f86ba0efc1d540eb809203aa41ac04f106940f691c83baa06710d41dd502da2c208e48af502b8cfa1b12814c1f70451406627481788fd706b43f54f0d81da02aa785c45b06f2194a784c01902653b9614d82229dc306cc0a540eb81d6020a76dc39b00ae167221cc4d11c5a10e276ac43106f21012768c7070f0617aa3e7c7830f9d3b163a9875e9d670cbc7034ea79d4e04940978a7a9d4f28c40938b7a9d4b2184097884a9d3f049c09288c49d2701b4115802701b53a3640d87e90b113a2e2ba8577198d3a16354832f0d7d))) (q (ReplayFast.packedGroup 6 0x4de61bc836b0b2d4c6e0fe81ef0b314b7615392dc907f4c6c41f53778c9a19042515375837e044c0c1536ba4ea4da640d92810f6e4b2a983c69d260d4d9e40d868aa6cb206c34750fb8e161c1440d926921f61a2a9b1c57926ad4bc69788468a6bf27bc235535ba36e08a42e353598cea135425153578ce6170a9a8d26905cd4d3e2bb8de6a697172c40d534980620b749a3c45d0ca54c169a3863126094d1e097846aa68b19340a6811ca683053499fc45d02394cf602d8218a67734ac2968d16a66f12bc25140778bba01da99ac01b04314cc634d86350d7d4cbe259846ca657197435f525da4ba1a3a994cda9052120e641c92748be715dc2fe85f2a64307bc2ce50eda1da115a98ec2110b394c6e40e8842a6331aac6f387690c5e0b8a98ad26905c537b66f28dd70d9237b2989c7a90ff94c4632a865917014c2e0dc80daa60f1c2c40d8842a60b04bc1714de78d3e379a981c69d0e16206c47e48bb804622ea6b1cd631c994c0625884b319314bfe33291faa5fb206c34452fb825e0b9a97cc12f25e94bde7e6819aa5eb11b4978cebd05cd253e011894ea5df2dec5bf92e78cae4b12972c65b25894b86257910aa5bb0abc30e52d783ea0ab413452d587b6171a968c6710d354b3e12f817d01b54b1634f92c4a59711a4964c63105c5360e3518d82a58b15d46f34e018cb204bc70052878d3a19946af5277a7161a3a5a1c6650cd22d0a915c6a30d3e2d3a903c69f0bdd478625884b316c5477634e869f1755429e25984b5146d227e290889e9bf719b46fd405f8b9e017a816d0a7205938fe0328e3e9a8706d46a14347853a0d1a3bec1b90ef940668f091dc916714444594f2583624062701c6611c05390e2108e429b7f143c6df47e3853a1f8a2d5c4190b551f860db87e08fb3019c3ec4efb8a1e48aa717c5271df521160e088449c4b07048f44e1b92fa3c926dec5111b79385e1978326868b023435380911c4e4944712808f1c364e3470b83451c5e191c31f9286a2871a9c3548187005a4ac406b840b001d413632a920691bb133c8a144fd838213f244dd2a5258602aa3aad2770eaa022c04885f70bea237444d82152099226e2fa85f71135412e993840508a60dac24147558eaa49dc045808f11ba17dc2fa82151136412a961c0190036363613180d908091d5646e85f70da21d5496180d9055e10141b88d8ca5871b44131802f080a10c42168d8d8d3e024404785c710f236342bb85f0a4ef03c42fb80ae92c7141432892489137082410288a48eab226c35c80910116023c93b85f513ca082c13c87550f16104c1bd83870706266c4b192bd899a2a9a953c08d011e35ca952c0c5018e098c0178404a51b10dc15780daa50f16bc2e68878a4f749ac17152778bee229a931c69d0e0d494e3228324a497082c13c522f83da08a26c6c65b1b1925fe383877f0821226e2fa89790bee022c047889b041625fc13c874d1ad9489616a8306a443223c1b248dd8d720234048808b0bea237446088d51ada20043c587932442104c1bd8383070e22f4463922f119a13cc2249224a45f1ae446e85f511aa35b4400878b0122022c460922108260e0c45e8387118e0dec2299225899a11f2910c5211181487e2e982071ab5486e154822e98ab00ac00b821880034b14000800918a9459e0f6822c875f0d741d7513781e202ba772c1e31dc9442e33d84590a92128a878d1d323b2179c8dc5035870e38d272ed0351cba44da821c52708fd408628a8a769f8b1a042bc85c29f072d740978c749ef73e2479481951e8d3cfe1f380ea9e7b012c90f4f1596320e1c5814ed980f62aa2746c4530a09235e0e0813c90ef145494348738ca60dbc433c58100611b460fa86d0908b10bc27f85508efb3b640c14745803604ca233c67f0b850a06154822a80bf199c2b9805e83cf15cc2e7805f9d1a1a2a011c06b03ce0a04011805f08ce0f1c1e4912488cf01ac034811f1eb60efc7aa92a51e22442c716806b00d215940ca8f4a80bf01ac03480230502033c060805f08ce1d140ec8f4a8e8b0f240358f3f221d119e011828103ce119c01181e700d601a495281951e21017e011828103ce017c1e4856d00d6443c233c3c9032a01ac952902080bf15b403580690046101c14081e71ac23d2c02f915b0e8a119c788474580d601a47c1922088cf01ac03480230ada3f147a5405f877a4894878402380be3cfc0f3846705020f241e1802322ce4a9482144678046017c0f383bd08ce1d1488284de8e8b047c06780c100d2007c0098451090614940ec8183015a3c52233c1e7023e25f43a241e58a22112c2334023877a017c14081e7023e034c06081e50efa0554011897d088d008e01180130746492c0368069108a219c2d48f3f1ef5219e4cb812911ad21160348f3f1f111df602f877d09a644123bec74503ca017c257921b10da21cc411879d2245079694681e48e8b3a7c0f341e583ce054c02f886d09a6079c0a9886d077a069c1bd805f095e040414080230026220490d83a310c24ccc38a8745108a1df493a841f0a62206c288844b03c92116331866720f221da3bec3bd00be079c0a9888124362184011801307463cf442281a706f612bc080828100de01b493a881b104220643db877d23de219c44392770d9617ec21082a50b8e385443b80e50b4a0f4a433c06f00d6) (q (ReplayFast.packedGroup 6 0x3c5632c86ab0ed204bc78a8e5105ce12dc10593d6a63304bc20892e4a5df278c69152e5999a48e610582e69e2b04bc4f182e7041632f26fccf151bf141ae5658d8d15893c56332869f0cb21c2c40d870f0f1a1aac3b4812f1e2a41ac903c6590e1e1e3435587691ca20b8c25b863108d610fc1c38aeaa0d72be442182e705c6161c9ac4f159e2a278c57b4f158cb21a7c387878d0d561da409789e305c63c549ac4df98cb22c9c6c68b0093f705c44fd8de5a7aa376e017801b20d5375e32f8e84981b15dc2fe85ea93f713dc60689fa9b1b0e1c34f93cc93f727ec0b886a90d3e19641f5870f0f160cbc9958b9f16e62afc1c38d11814a104a4fdc4f713f6303635e84fb065127ee216817107d63a144fd86390c6a2fec32c8b7525ca3b442fd85c293f71a7c32c89fa97f70e1c2ba869f0cb21c143d085dd0b1127ee3878b6d15721e2c208c0a5082113de0b883eb049a363491c84f70a1a17bc4fd852119564f7457a8b67195a32cc2ba8d5504161ff43d0858b0bb64f6a4fdc51f09ed17be32e8e8489ef13dc0b88d8d247209345fd865b13f6196c368824d085a0fac2f74bfb87d605c41268d8d247213dc97749fb961233fc65893e519e117be34f92e7269e17bc67785fb0b8d226e6fc86aa89ef05c46c692392586093409d889b13f62fec097832f0cb210b435483eb27ce4fac99584f709f6372c6a38387278a303434e870f0f1a4cdc2364c0d965e34446064d4795fa335c5ec820b0d3a0b1c4d94bfb849a0fac5fd4d1184164e5a5fdc69f025e196498c49fb87d647749f18659085a0fac9038de7258a17ec2b893c326ae2e7a44dc6d1049a10b41f59383272a04bc32c889b0da210b41f593eb1a22148c27d8d47070e4f147768dcb17f630344fd932e9b970cbc16a83269a8f1a149df936a9a230c54742863b1a8e376c6e58de51b3214143558067083e022c0b6872f0ed2066c6eb8eed035603841508d10a7d72c8c69c8cc90d3a4fa6052897ea72b04bc126869f0cb24b143878de7240e1e3431685770bf611a425b84bb09664e5421f8a64a70747749f18659240e379c96285fb0ae24e0c9e152dda5ba098a9f3cb2d1a82335469b93e584161a7405291f7a3ee09e29f1c65927c53636015802d1b194f8e55e8b9d16e20e1c998c0a50e1e1e2c2095239a58648e4017906b86f20dac8355239880a4c6c91c49e389664eea0b8c1710a1a0cc4354933113c54f2628f8cab8a36148465549e38662278c9e453e180a602b24f1c17107d6093435483310a1a4cac28f93dd13c64f7e2908cb2a7bb148465849e38d520cc4286932b0a3614846558cb513c6197c6568d550ffa20749268842a7b710fc63053d98fde1fc43b4878d26b20b92970d2e126d54f4e2fd86c6a79f12cc9b54e4d8b9e39320b8c33102e24f2615f938585120a340298826a6b711646fa5305870e4c129acc63108d547e62c491f911f94d463c6846ca5cb2db45b792cf8bfa3b42965c605095e4b2a941d2830d1137b610082e09ba305b46d6417182e2301621293790809278e2918da08dd711840bf850482e3098412f83310d520afc9e581710dd527861048d5a8dd70fac4f189e106624f2c9ad865b057e301467f8cfd19621a7433293cd0d561c2c3b4881b0dd62f9c163868b0b0e0b82375c65b0dd637b2602c65b049a0fac96249e386624f2c15f826104be1aa44f18171a65613ec8238171279d278e4f0833104be098415f93cb26b60fac216824d25ca37441c3865b025e37b49e289e31a82302c34e82c70e1e0b943c593d293c7196c1c3812f278a3bb4606869d00be1c3c602878d08da278c2354ded84c2097c198904706aa05b427d81c71b42066c09b872f1a8e1aaa6e8ccd719aa04bc3328dd117b20b1c1718769104a49d425b93bf087e31aa6e8d04706aa05b40e3819b0e5608249a849e3889212bc9c249e186624f2c9ad82bf085a1aa46f689e319e234e466489e513c204bc6e88bff0cda4b3c69b932b09ee3bb43b3878d26b24cde33a9336a6b311b41c09359192d4b3e0978eed0ed2209493a84b70966325c21f8d1e9bdb0cc49e5935b0cb60afc12683eb279105c621681709ba3098412f826b0132411c27d8da1026e3a9c6f28ddb1bae37446f6841f036e0a643ae843101ba4b3a9ebc43f18cd4f2e35493310d3613ec70bc6451c2d4d6e12683eb23ba4f2a0b8c67302e24d6a9eac42508094f4e209820101360a429e8c5cf0d1505c62188ed5045205c29e7c61d084a09729e5d2ef0cb24f2c9738b71070e4f36387878b081d4f2e32c82bf173a4f269c99206a78f0e1c02f53c58ece1da43c686ab0c5211aa9e1cb9d269e2e6a982c6ab0e1e1da43c69304a7834b2423553bf99aa12cc66053bb825e4daa4f7c9ef08d94dae4c0936a9c1f1aa416a8e0e885b0dc42168404a4a7494c34d53b98bf63b429dbc5dd276b1a7c2ba93b1a46e162a904c2c724113b4634f85751da14eb62bc93ab8cfe194a6d0c6a91b41488691084a4a7534d2c93a53a7839e388a9d2c4bd098229929d0cdff1c694e7e3fe87a1131d4e760868132a737195432b8b9e97732ee42b749678046259a9ccc11f05c54e5e16382e4a72b3474257867f09461934233468d82521a329c4c6690d154e1633f84a2a70719fc2e653818cea128a743c6a30cb63a1a9bed3872506210a9bdc7cf09e5) (ReplayFast.packedGroup 6 0x2bd45858521258a3b44967824d0bf64d5c32783249ba31a7c32d8cad19e61484382926927f22f8c7538eec959f1ecc1bc81710d3e196c2fa85f707d637449e38acf07d632d43328dd69bcb1ff43d08d5a9baf082c2ba91fb0bb631849cb843f195537462fb85f5159e1a7c32d8b0d15ea14843858bfb90364e0a567c3eb195a2c1429093968f6705c42fb8379156647745b38521014a17d45bd865712fe2d9a1bcc171085a17d42fb86b907d62b3c73d92d106f249349708cd51a6e1ecc5964411a43a17dc35d80990d8e494c2188613254a036a1bcc51f0d3e05c4567892d0cb217d42fb83eb06f204bc382926908223c545b7d23927292c8e1638bda882304bc28f892d0cb24ee49e98ed086f3147c34f8e7b0cb217d42fb83790e16206c2088df916de375a208c51f0cb210446f243798a3e39ec32c85f50bee0de455f86710d8617ec9f743798bee17d473d8378959f05c421683eb17f617d42fb86b9159d1ece28f87b2959f147c32c8b231ba204bc567820b20d64b0466b506b825e147c9974acf8a3e2b3a6e8c51f23ba4f8a591c51f199234e45ce8b23014a1a746e84e0f9d8211b25fdcbfb1c1e3c56052851d0d3e19644bfc3eb12fd2fee5fd8e0f02e217d48358f15041604bc28f869f0cb22bf278ac12f0a3e1a7c32c83eb0e0e1c3c38287830f1a49a460692e50cca3c52835c5f520d54b2e097851f27b238d2835c12f0a3e19648355207a6a21fba707d2071c1e4fdc5fd4e0f82e217dc5fd8e0f243a1ae4359812f0a3e1a7c32c86eb0e0a49a42808eed1589481e0b885f717f6383c34f85f5164e2be432c851d0e0a49a4387878d025e481c9658b24a40f04bc28e93db0cca481a707c3eb1c1e4fdc9fa53f985aa3acc33b83110da20c1a9fbc51d0d3e19643838771041240d29fac6590bee2bec58085fd0a3e3b42707c69f0cb217d42fb8af9164e383c5904bfb8d3e05c42fa83eb17f64fd49fb85f50bee147c9fc8b73042a081c09b8a29024e430c2ef81eb16a94fe632c93b7840e4eda9facb6d014a147432c897e9c1f14744fd45018d021aa404c8dcb1d6614049618e4b1c1e00c25fdc1710bee17d41f58ab9156214741c393f517f62afc30284af1422049c23687bb0efe103a5fdc1710bee17d455c8ab10a3a2fea9fbc51d1bf14fd62fb85f5157215d49718abb0bd61ff43d085d30b114fce3a48818a7e312bc95053ef9da237929f6c4b317254b3e58292cf160d4fae0928a78a7cf3bc4173520988b2223a74ec6831d3939c632c8e7088af082c9048456a44b1b4491247bf8f7e1c740b553e585ce0b8c318862508d6161c34553db825e147c4f1936b09762a329ebc24d1d654b8e9718ac0a6b319c43614171a6b205c29e8c5210d3e196c76887050bf649a4361867117d24cdc58553cb8d3e196c6568b05278f14849f453c38cde195c2e79390a77f104c476858ea65f029499747b3870e02943d953b99dda2b2a9caceed17a94b86097851f25c14d6619793caa49b147c5b88abd173a2e8c1c380a50ae6104c3d687a10b12173c2e88ba903d62d826f2c69f17362e7c2bb87070ce21e0c36185fb0bd5375e5b98b6d0ce24ee436144118d3e147c32c83790e1e1c2c3c5881b08222dbe5b78b6d12c7199c9e8437995722ac49e38aba82e30de42868dd706f205c428f8521196a2d9c57a93dd0a1a258c2f78cb292c732b410585750d0a199492691fa86f305c44b18379161232c40528cff16fe0fac34e84f78cb625fa1bcc1711bca258c27b817106f14d3e02980b086f30fac216934f0d3e4e5432d93590d561c3c38387570f161e0c60683791d664efc1058ed10bf6187421282b5080a09ec01780a50dfa171c65753bf87d610446564379885a0fac5828b0b160e3b4433985fb06f2170a9cac69f15662d9c5bd80a50cae25fa9a7c655269e4d649ca93978d3e1954387878b08221a1432a8cad041649349da53958d3e1954385881b160a4e0e33285dd0d154d6634f870f0f1632d42088b0ca69f195434f8ab327d22d9a99bc20b26330b1c1704df9870e19643878705258a1e2c3d0841304e240d24b1c1711bca05c427b89631bf210b41f59318a65f19641058387278a104c172877f0c561c1a98cc12f0cb22b3c98c80a5265e1a74355870f1c021da43c5816d1dda104c1c38bff05aa492435e8daca65f04bc32c8d3904160e1c9e282e6a633332466b820b25831a7457ed2c10d552b3e097865915fa2c8c59783870d3a4f143878eed0f1a2b3c236846b095e11244474df987d647746f293e292c705c46f289629b871a7c66c8cd113f71c1c3c18c0c92c727ec27b817112c53636197932a8f6704bc20987ad0f661ee4397846b1b2a11240b6850492c704bc34f86590d561da46fc89630d7a13ec6e1924892c7363434f812f26320294700816d065e258a98cc6590d3e1c1c3c1870f0f1a1aac3b483eb20d6303491c92e599964b2c663506b8d3e1aac3b492e49b1b04bc32c869f0e0e1e0c387878d0d561da41f5906b1b1a2c9c5928c0d25962c826c6c6591b1941ae34f87070f0610b41f58af916022bfc7688c0d0bf62bec9ab837986f24f526fcc6590d3e1c3c3c586ab0ed204bc1f58eed1bf21af427d924905aa41ac91c841117a941ae32c906a9bf30fac6fc86590d3e1aac3b4870f0f160fac98c86651e2a02946e8cdd11c01)))) (q (q (ReplayFast.packedGroup 6 0x2dc49dc8abd273647749fe44138cb61494229850502fa198474284110bee05b41f58ac7082633546a08b2d27a61a749fe44138cb61494229850502fa198474284110bea17dc216816d0dd60fac28d8501095e257c23e811f06f62f5c209869d27992f5e32d8cc9111e351a280c65b0cc2149474285f5243a17dc22983eb0a024a1c209c65b165e34e4052820b17ae047c241837b08264efc3bf86270e0d2f5e32d819f0e561cbc93486ab0c560b92280c65b0a4a114c3308cc919ae1a749818bd70b9e2f642808cce998317dc6d04b1b8cb61cac39792690d5618ac1714ac79a5a330458d869d158d4dc62fa859e92ff3bc46ad43778d5225fa03bc07702e24dc4928840906ee49ea9b8c17108a601dc997c42d24f54c562678604a4f7133c9c051f9899e11f277bc2a90c39370e18983529137082c44d4d778d0216043294cd38a361454683407780ee24d25eec07b02d52dbe368832495f719343218afa9657195498a4b238caa357a57dc2250b992bde32a8d76954f12bc553497f85aa380a03bc69f02e219841f584530a4a14140b68e850bee17d403b897f27362dcc55f8ac78a424ff236ece850bea1b724bfc65b00ee05c422985250cc23a142fb869f07d62b1c4bf857515f61c14973824d1d662b44163820915ed2bee0b880770a4a1bac3308e850bee114c282817d082225fc563865b243a0fac1058e8b0aea196c29284530d3e19841f587051b862bdc2808b2295ef49a43d082e527de163a4bfcac70cb614943308e850bea17dc34f8b25199602944bf8cca959b0b1c092927b033d2b1e33085251d0a17d49e986dd887e132c562407780ee1b740b884530a4a14140be86611d0a10442fa85f702da1a7c1f58ac7159a177457d81710cc2149474285f70bea0fac34f84530a0a05b436e8ac70aea2bdc33284cd08fa0dec71b4af795622b1455784af15ed2bee1f581710d3e114c292850502da198474285f70bea1b745638655276d2b3632a85f70d3e2dd49f48ac0958f19549f18b6f16d901de36e8171158e195433085251d0a17d490e85f708a614140b686eb0d3e0fac33287070d561dfc3978bd7159a140457d857500ed2bee56593f917a92b3634f86611d0a2f5c32a87070f063034355872f0efe1c1493485f50bee2cac973824d1d662bec7458acc97af195438292690cca3bb49e58d5e95f72f5c99b8afa9657331c9fc8b20958f195422985250a0a05f43308e85082217d490e85f702da1bac34f83eb17ba2cac28085750caa0fac5638e8b15a619a403b4ac78caa2c042ee8ac69657198474285f70caa1a7c382881d19a63a2c4b18b2a9d171a7c9f44cd38caa334c9978b0097bb33349fe8b2696df1c1c355877f0e5e4fd236ec5210db92bde2ed91f88dbb05c422985250a0a05f43308e850dba4ee42fa843f158a12bc9cb8575082217dc5ba8ab116aa19942ed868910361fa4103858a958b1494229847d12be0dac02c83a08dbb05c422985250a0a05f43308e85082217d490e85f70dd6148436e843f15ee14045ee866516de2be45718ac50bb6210c71b881b06f64a042418d63823e3bb25b7c52508a62dbc1b583a100b225f25b7c52108fa120c257811f24ea206c9408b6e97bb33345808c6f17ba15d410585db1ded2bde29284531d16501c57b8d63198e2bec1058c690bb647ea6b1c3eb181a1ff440e8d631bcb0dac9ea4d6388fa38bc2578d632512319a57bd4071d1633345808cd304164dc236ec51b0a4233149e8851b0a422bdc105866107d619946f28cbf0a022f4c16382e10dba1d9440d877124ea12bc9fd4de58b9e379460653159ca21c143129314a81717d447954098cce34a2a03c6650cce334aa02c57d041e1662a00c37b023e500a36ec52508a65002166c2cd0db9500e9f38e34a8031fa49408e3527de0b9a9ffc81b024a1ca40cd53fd8e1e0294396878b27e94fee292845308fa0dec2ee898ea7f302949fac413033e4fbe1bd811f09054f8e5b680a515714f6e28d8b96a7a7148428d8cc2a7a3146c2908cbca797047c257847ea78f146c2908cc4a773146c2908b6aa72f14845b653958a4a114c9c1c05b00ae120a6edc5f51bb5226e32d889aa6e7337c2898caea5834b0413153578bea4bba9a8c26306494cbe2e78ac6a55f14b495753218a2a146c66d52efa6f21022972c2d5065938de71b898e9ac730342e78d62a3f30e0c8fc52af981a4abc83552e18a22147465c52cfa46e263a3cbc5110a3a2da239ac7350f2d4b160948468a58315f49904dd18ed23742926c05b074541ae2fe866b0d953c562258e709bf30e1c6ef4dd7840e47ea6e8c62505c133de288851d0a2e32da655c12926d52b3e0158262958f082c9da47b38a3e4bba0b8c171126913de0938a3886f3191432785c282e30fac0b885f70bea0de427b8e7b125a4b443d98b0916fe33c467b8be719fa082c33793728f6739ec34f87b3158e32cc9e88cf2958f1a7c73d93cb159e14849cb8b0727862b1a567caf5195e2f443378dd68f672d9c5bd8b7d166e2e0429093c289ef0de40b885f707d61ecc5678cff19624f7434e8b09014a13da567cacf0f661a7c32d81710bee0de42fa83eb1ba237e49e3820b0aea17dc65993f917a20b1c78a8cab087e3184537812505c61d943b885df0b153c5634f865b04ed37e632d842d0bea17dc35d83eb161a) (q (ReplayFast.packedGroup 6 0x102400754dba5ae536c2e2531ba63609a2a6dc60f04d1536643e8268a97b4c9c007544b8afa4c8295ac683289549de8c692b51fe946ce1478291057609a26c1c2511b0545f61288274a25b14e46d650a5a30a41a413891b88f2f1e5c5bb851316cd3dfe8528f7f225a3ce28bbc5e124ed3b1612894bb1d8a17b262ec6a30d3e3172832c095012e4922711c5191c45418604c94bca09f413c8d9906504e245f2827d04f04da09cc830504fa09e09bc8bb4265854e09926a9c4591aa5535e6ed8404a9ab17d4a05944724c151460619450a9a752cca54d4a90c39534602d8596a99f507c25984b7299b175c646545583de099a0f8c64f03e25152a65cdcb062553260df811302a121f6062887c9a9f00ac6a754bd86d600c2981d303182e12dc6175303896652f2841c65526053d6e7ad90af1e86056484154c78442339a3c3c0050f0d443615f82909eb73e1c7ad815f22193e1e0a981551f0d5306a5c8abe9b4f369c0075411a82212f4a6053118cb64c42a62c43307753fa61e08fe8a987510428454c197822f142598bcca96752cc30e54bf8d0252c4329507f8bae32827e1cfc31f2641fc8b854bd897a304aa5dc2050df552e65a8825117514d1e3419346a96f2ba42598ae49abf19546048d5ea9630b5ca5842fd85fa194aa5acaf1163a12c458554a9818a031c30a4fc3a9523f0aa59c42b088d52c616c8030a95f10a422354ad856208aaa29d45314be13046395453897612cc5315419a37a476c18c9150a3e319948f85183a342460c11a8fd0a81f5064a07945319d552ae62d85fd18ad52a611f82331f4952967e991bf04724692a51c68308ba0b643295417a94a528ca0b4c35986a1bec5c1488f911e1a0c3288306a94f196c6c14bfd97fa2fa2a52cca71a0212c469754a3896e12cc6494fc3a32a41fc7e1400180ce0002a50c14f1be9043e08781110ca55266a4c9195047a3f0aa4fc5d7138d527675c8842a937150c0a784aca93308ec1228fa4907f20fc9185497951612e46444a15a92e12dc25d8a14a92f2b942618a16a92b19fc2e2492f895224bc25146eb84161baaa49c5750bd5524634085c499ff1a7434f8cfea9170e1ca45548f8a8239eaa46c20715653b06760882aa9170e146365489870a177c1f853cda79a0c92a43c5770bd939461638e51095e521c23f42778cae09da3e7c5eb0f9e13c29dbc69f0a264edaa43c11f24691406280858a90cf19fc329857f10cd13be31884eea90b173c6ad4dd78aea375a6e1c8230f3a15640e38dc29073199441c52878cae4a1aa41c37b228f451c71a54818cae082ca398704a87714aca1d54738f4249a417382e1023e18bca398482a8ff13346ee481180b620426ebc5dd1bad51f66e58c00a40f0e1c9039034a8f714b4544539fa73e51c275ecebd08d551e61c3838518c9202e40587e6a8ef133c6ee547584122b02a39c37b0b1d51c62ba85eca8d70824a3552cf8d3e4b3aa37c20b23fe09e43ab87f0a8db12c41c281e4a8d74c647788eb6a8d3082ca33d1471d6d342e350869f1a153a8638385751d41519611085b2a8c71f3c2f54277841609da207c3f5081d1e6e9348f1487a7377c3cd83d28f0b1fbc3c283d2a8c303cc04353b58cae4ed2a2fc69f0cb248dc81a545d894e12a42198550a8b7014409c5459856240a2459c2c71165515e0948e0ea8ab165c02d8212a7971aa49e55453897e31eaa28c0d7088d4d662fd852b26b1513e32a9286a89b10bc993544b88b6194a760c7c909dd22ce0948ec11165512629585eb0bf64d62a23c05b252f4a5c1cf54458e1620f436554438d3a1a7c6a05441885e1012a1fc8210f0216caa1ec579285d50ee2fd86c28faf19fc3eb5439856208a2a1bc2c7246950d60f793e2a86712ec65554318af2166aa17c3b508cd50b6295869aa85717d4930542984024c862fa859899ef33dc9905427889647d2a12c019005e0e7a74ec65f1d39487634f921ca847361c3b482e10c5618946af541f8bae507aa0cd419281d508625984b70976298aa0fc5e118ed5076334866717c9506e92884a2a83312d425c8c90a82f33b425e8c7ca82b33b42608a8297fb2ff42588bcc86cb0d9490954138bae2d7a8f0d1e116c62e5c2588b80a3c3504c8f084bd16ad504e5ad84b716f150465f084b71789503e5498a6b09622a0242cc02310b150369f783249813199433486671811501e217843126b14ff6350869f17154fee32a9276a7f30c9c194809727dd4fd604a809706514fbe16d82dd006149b61948327012e191493652358cb648d270bce170d354fa6350869f1a2d361e4128d86a7c70a9c131526da4da0ca49e6c2af0d894f2e19286d30ca54ede41587c923e94e6632f86a905b615f432952c9a59213ba705c5770bfa382a93dc4490c6249ea9c0c5f526554d2e10282e0a3f311448fc532f8562172293dd399090548960f98212a43b1a743508d189e2b081498c4e518cd239426d0c6a11e2921ce354803105b621ca6a3d2251d65333e09282e69993133c6a04bd9839e093a5ebc45124f52cae0b68dca958f2cac30f862b1e091bae42186dda3f6206c31792028a0318948a34413895e12020b8c171126905f69a5868e82e305c433085250dba05f2208c1cf033505f60b8817d08a64cba0bec1710a4a114c282817d02da01dc33083eb1d0a17dc2fa84110826) (ReplayFast.packedGroup 6 0x4236846818d214142768599015031a4272881c205040e2e7a880d101167a081456551018412081c55548c9809a489244ec8c9113a082c4ca50ff8472416a7f5c22f04560c040fb4f75805604ca409c10b00b204ca3cfcfeb09d23f9a10dc4e10305074e0e3852703a60d5c4be805908f215bc21485430266009400f926683a7071c2938d9d12fa071c3308527252a06343cf90ff06aa0cbc46b81c70cc2149c0e99295031a1e7c87f835500b20ccc35d85610aa6086c0998d4f0b32204c2bc9210902703fc08588128437016401183bd074200bc014802d06d2086c8818f75078e0f147bc4f759eea0f248a84813a202204c0ac815b1ee9204e07088132201440e7b8913f047e4512880cf4922060f1c88050ff869222423cfd14307ed074e0e986bb038e1e7c1aa4887910e1bda562cac50a111e7e0e986bb0d5a149c330889083a7149c0e3897d08f215bc02c92950aa6198474288d70f3e074a443c72309891e7e0c681330216544c44341d38a4e03840c681c712fa11e42b786611d0a235c02c85530f3e545437b871f03a606a40d3924f21fd1e7e29380e1252a06340e3897d08f215bc3308e8511ae154c2318f751ede06a40e987330f3e1312a8bc36108320eb2a8ac03500f9544e0b2815b1e91221e0708f75220600d40d38159110e074aa88c0a5143d543e0c0950b802e542aa86c2cf063d4ebe9d78eb30625086e02d80310726086aa85c02d07412ec607b8bb0aa13013410c82130bf2165aa4fc1c32419506e0fa82ad04514d9e917804d018a488a99ccd1d19de12cc699532584863cca39ac36b2881181e2d283b30e6a181a12dc5f704b54a4e158822e8dbb14ec21285028a031b7431085008dbb1b74345428b8cce0a2a948c12f0a3e4daa93dc4c12751086e02d821aa4eb0ed433f8579281650ac1cc93530b91093e28d824ea48f147c093846ca27715fc1db85c88f7f1efc2364a19a27628642598a16a3cb2c2c58e84b5143d44ee26084bb160544ae22e84a8a2370cbc194835503724f32872c5bf07d141e628a870a9d43195429093068fa315d43b887830fa2162a746c333264938f6919941a9c5b195c7504e1b8b5e169c8e74dd983ee08b26e1c1b520b11c2620f903e82631c343848130995710641b083aa94171094056801b080927e60da814a93e70f9c07b89eb8ac252ba4ebc0f1084a02b400d840a93a3149474649cb8bee491a4c1c209228d25ee935819a92ef14643854911825e3bb2484c4c11e09241616782f4910f4ce403e485382da1f0a41cc395220d034e33a883901a6238433a868312220b1c068867b14161a744b384cd1c36260c08f85192469034e41c867b0cfe1a0c32180d101a6033c4298023110e27e4484895d0d3a1334716897b0aa2146447ac5251ca1221e41c885321ca034433d868301a6033c2668e2d1c36154408f8e0506f60e5444382c711ea25dc8f2896291eb1494321851900be27ac34e8e50910f017c4824853803e004c45d84cd0266386a41cc8f501a227444e58e2d0a5619ec34186750cc6213c43088870a2e12cc41c92750672214c1978dc2939703444e880cf11ea03040358069003e004c26081391395274606788f50cea0344060806b00d2267c8958881096a272e0ec8f5a91eb19ec33f86830cea23d44f988e112220344505899f019e0304037806d00d6007c0098881027204a40ec8eed039e1d7c83a90ab214247bc2d782ef1c7923d6257866311ea49d4411879d1096034446289c78a2e073c2ae48f581a212bc34189c711ea145c655884e938f198c257927510364a0474f8eec938b19ec037806b12e711644b949a9899a44f24b9c5490959255e28f846c914305540a98f8890db4a0435182c90dce1c2c286927a81a303444e8802303d6255a376c6ed0d111f46a388201049a0a22068c7d1138e199ca4f93670fa2271c06080130ff603442fb82bf066623fc2fd89cb0aee17b41268dd881a3034494087d1293e03040368013114225cc055886d2276029482d492b8bf623fe2fb82bf0c3903463e8949f138e199c345881923de1fec4b989d7138e034c068806f00da01ac4e586150aee17f483585eb236214ac1fa913b1bea11644d447d18fa2177494947d180de01b42e3911b0bf6275c4e5884310361fec86788ff0fa224ac197867f00da01bc2e385fb0b9241e432789c5064a0934a3850cf80de01b403588d18d025044327830e90db4a4449588d1219e21b2704ce090b39541e2fa839511e554162df94ac868f06bc1a350e782a6439aa81c6a5074d44b6291912ca80b17e4a024c5d8d3a3172702c5251c094e6e32d939a8283018c0a0550180860f141ae858708ca0e32a7fc6570e1527be32c89eea9fb144c38254fba4b204d2a7cc12f270d53de02c839ea79b03ec9b0511f90ee49ac9c350e18d8a0abc9e683290232060a782c1251e09367e3088d9e9f9b1454225812708d23f3443b4e3b855638ea7e8d0e11fa2055488f54f58a5a1ec2a79ceb304fa0d527f4c04f01093f8680c8fe11fd23fd2a78c14d24b553be0a684a9298a129aa76c14d061553aea589346a9d319446e054e785621872a72c6430c8a0472a71c57b0726165aa70c59f0b3215ec1cf4da18a223682438c871097a130442d487190e2130c4ac54df8c9e190418445bd8b7a194aa08c6810b912ff6a088bfca9bb))) (q (ReplayFast.packedGroup 6 0x243c4f88a09127216a419c8fa6814339dc06580270462033404b86150142028c08385a9121627f419c8930820f3e842f38fb281473ee42f38fda8143032c013823101323f5c7ac8fad20820bbc485409f88a2132c254409d8d2a019c04c8093011200a400a8097012a24548db8e770282028c6a480a11e923c447a78f5d1eb213a420f8361013a16ac1fd8f61081a55847aa83e10741027614e83190f4e1e9404e874b25b60bb4792809f00161f8a050d1b71cee05042d08093004a025c04a80a11e4e3ddc7e08319053a041c3c893171c223e6c0c887611e89041e04c8ff106c210641d940a18b4202640148015012e025420f80a11ee63efc18c829d020e0ecc1d8835d077a3f7c5eb83a2820f025404c8f73012e3efc0498f230f224c5c7088f990f8e0f7a050c5a1012602543ec879125a6041c0508f130632041479241078fb21e54398923b083e06cc04b80951ed2041427487eb020e0ce429b40a18b421f64986841f0366019c0448095053a028498780e31ed604b430c85c68283168404c80930112025c04a8f1f1fae3dbc7dc80a31ea602847ec40a38ce6028c2b0926e8147033405f81eb088d02860d6810506c210642748d430fb210043c8879525a64ecc91d8f2507f64ccc12982550142028c0a04f659f2e1b8248ac697141e23944f48015012e009c04a891525ca24fc10c82091f2a3d9418c8f8e922b27a400a8027122a3e5c49f8219067208247ca4f97812e025478dc32f0651041e04b80951ed23f043ec81071e491e7e78d8f8f04e63ed234acf970d2a1e7c3058fdc8f3f1e7c5014fdd812e3ef404c8fe71fde179c501479f81323f9c4f4879f087e261cab1896907063f7234ac6730d2a46dc33980cb012e009c04a82290b92193c1968166aac700a400a8987074a0fd47b8c84d13791e7e4f480cd019200a400a879f0aa221344c383a513460e1c7ee479f812a3dc404c879f137a3eae22c850a9f2f032c00a802704563eac11b82191f2d558606680cb2542181430a42df805e00b416f532b8bee4caaaafc69f0a421c2aaa8c5dd2a59552e35286be986f145428d8c36a63b17e41cd931ca91b0a3c07780aca6ab1524363532f8a361c2a13fc27f26a9429e8538b80947f288c0978a3ea65310d40ed520389d22e328a4c1ed2a09429e1c38b7299df1fa4901862f0b192c6677c85c494ff19a4732931894fb2e441038ab69063016c41883a2932308241028b18910f18bc17047c1910e01f221cc78f0f81079e4c881e702c2392425781e7132229f425d914909824cbc32f86b70cc21acc677833b02de03cc0438a7f214e3a9caa8843901b24ca433081252919429e32f866119ca08245bc4cef9322079c0b18d9294ff05bc7364a7d824e552a0f3c1e70cba1984145ca81025e28da0f3c4af0cbe1974330828b1456429c5188a2f08ca12dc4a08a271472199467781e714650a2e4c8955f025e12bc330820914fe0a2c53e8cef14be29be1c18a6e94ff198453f805f14f929fe257866119de297c25e8a7912822a0c3328e3714fd557e32f86611d4d2a3e34b8a8e807300e4655555d8bfa2a92aadd38b12c510e621c80daaab303c46a6555787aa3baaaaac1b320b126d62a689b4a603322c9808c74aaa702fc0668446aaa318d431d81bd0376129a21cc53f0871553e67384c114f9553651b820b1535552e32e8661170204945405547896612ec547532f8cc213728a4c6350c7645224c8c4af13224cbc2e985dd0bbe551caa58cef8c6a18e41da85c30c76128c21b84a90386183c2218ceeaa971974aa4caa102522e92aa3c65d025e2d8aaa2c60f2799550e307861ca65f12bc4c8865f0cba4cbc25b9542a65f12bc4c8865f0cba4cbcaa1c12f173d4cbe2eb932f2a8a0ed4aa155458cbe19847c1532f8cbe19847c1863b0c6a12bc25184a9038618e4221842919de4cbcaa1c65f0cba198421f933899df01ac33084dd01b5264632f86390c6a1974330863b2a8e265467989910bae17846778c752a865512aa3c6390c6a1974330863b0ba617742ef8cf9133e268c63d83b52a8b12a42e184a3038610dc307844301b5550e32f866118ea0ed4677537b8d020c3a8fec7cf07ea47f4316937a8f9f0fd428987ceaa830b24a9fc251064154f6104949ca8cb19bca32553ba526486c30e5539837a06e470b4323864613f49e55537821a3892a9ac51f246954ce1038eb691af235c28152fd841614026efcddf25f954c62fd902aa65f4cbc2e1481580322052a8dd51b1bb954be24685c6aa5b0824280552b8bf24a62a94c5f90b3153aea7580309c7710dc71d51978cf6153c34d4905844224127e4d1971f923e728cbd197047208d48bf5197a2e608fc8cb552783da352a375c6650dd5549633086a70a4a1afaa91c52d2461548635c86bd05192ab656d82091559547e6d3836b001d204e2288ddd102611f2405c511089615d41c3858907ea202aa8ec97d0a4e132ca8dc05908f9546619c82cf0639544e02880b0822304340888504a3c7025c15793cca04b06540c59024a35b0abc134517ba2f646148df8233234945ee8bd8241046e46528bdd17b047645c28d5c3830b11451632c851f0e1544c626c926ea08341048d585a5235941062d485a723c540be817819103164102817d02f032a44c2846d08d200144fe00d8082a137404484d818d215d) (q (ReplayFast.packedGroup 6 0x68c06a81029e270a948044f1184863ffa77fc2e9045124e621d8ef88e770aa411592551ff2013c80585a104463ff407a901505d22ec480883cb02b6021c1ee900d127248f41d741db81f2076a111d007202a05bc7ff8241069e4012005c2b12651001e1ee913f241500160d9806305de001498786df2686002c1114005800a001c39d46e98b420ef41da900d00ce1ba20f1c2930552400480481e305de088c95f87ea9df706a48044ee38486405276fc3b11da30f2480a4e8b81ee3a267878e5f848a405272ece4b04d1384e03480f501b536d6047829d261d0a5e14b829b200a4c248014d4986de384a657d00705fe3fe261dcfff048240125ebd005069e401a27dc2af08621014993802f09f609a46608262958f0bfc8034ab38476405250bc4ff24a128261a78ffc93fb4054019c23700663ffa4efc5af06ba10841d949598d3e25624ead40f28a650844e7c4c3097a29e24d6c4bb09823392249c4930912194a24fc499093e07da4d1c15d02c6059483a499d86620c924cac99504e209b480f4995a03609bc8894989943247924bac4f7150525c6a588dc092df053c4b0c683094d256e4ad8125024e2aca4adca17025e28424acc6a10d4630f221ac2b10b7e10d48cb8614928b00bc0fc9321074924e60d381489263016409d4925924a46148d282351fa52496492823d046e3e4a492d17104863e92491c56b0fed245648a89231e3a08ec78c4923847a091482a4915a0ce43fc794490fa9325292485c1c109ea4ac2459c16711f2242c7bd8ee3047222ca485c90b047a091461d490ba2ba08ec0ca8f1891f340b47be8f8889ef04bc27b48f183e20852461c0f1295d22fe11b823d1f3d059e84981671e8e08e486548b3832a419a0b3c16704763cca303c865026d028e7e488b30c0e028a45cc465077e297a459cfc90482090c11b8fa2915f2d6c9c38c16913b03d4043488d809e020a1d1c019005e0e8a442c51f0a4232ba435c451275521064208efa90bf080457e41e9825e54d2014c44b024e11a200ec029003a07a44788e5f1d5e22347cb88b904a2237a26ec25109b907a600e8029004a005409981e889bb02640498097012a029482f902707ea05d449c41e9919e230c46f83f503d10cae72e909a84a7147c4b7401d803a025428680991d063bfa00ec029004a0054129884d026607a41958125003a094c00a8025026600a40f48ac7109a007419584c112fa26b44e783f512e90cae435885f07ea21fa0f4c099012602540f48885124a44d2129c8b309ba007432a88af04a622fc34f870b0e1e48d4382881b0f1a0b24163926927ca248c47c82e706562272459c8af003a137432a88b3117f267425d887e916717d434f870f246a1c143c6863105920b1c93482e70402167c1bd846b1246028447c48af803a137456348858132024c04a81e9213121d60928ac684a721d425d89948053032405f802903b1027604e89750a1e25c204ec5130a3226b2014c029003a10fc2f0801d0bba256a014c0cd0052197c2fa8eaf04a6020404e8885069a369c90b48858bea03340658015004e187430a82132855094e354832f242d02762b2892c803b032405f809d04a600744ea88af137a22cc0ec8885109a268c25a88f1039e22fa478c84d1d1122fe09390ae9167026404a8489091a142a457c01d14060074442825313aa073c06480bf03b222bc1fa8986915f02640498025002a025489a813303d1216e1ca92bc8fc70fd4a3184ec8d2b0f54414401d813a00a40128015004e00740f5903c82cf08f412290c4803b00a400e8015012a46dc36a869527f2059a3d3c27104de42e2129ced7130e094c3d347d9865e4192129c51d0a26094a3d3ceaf115a261c5018095225a26f41fa88e50cb63a2a3d2c6571da11e7e05284148d2b0ccc1978080813b1a5404e474b9dbe422a390d039224e064484f4695a36e3d92303c23d048a090c8b7409d813a3e5c49f409d9406027412182451d5e22b48be875124d21bec47245e7a61a32aa2d5c2d520c902767b291b701390cae04b809505aa0caa273c1912075027604e89f71406009c065822b1eca02fc00a8097012a372c757893f115a094491184e6813b027429bd42b002a009c757821289cf3ef42d48fa0880340c484b43fb8f3e0fec78b826d1e390fee13782711f210f7e2fa861c825b25144e189891b6a22ba04ec12d0139094e7b889a2825b02fc00a9222820f064417240a1812e0254972409d8142027408391b713ed041e05085d3236e27a2051d0db1f19028604e86950142028c08385a913ee0504096926e8283032c0668614820f032c06686150196009c11880991f5a025c0838fb30b4a27c2096c5a9013200a400a809703d6133c4b083a307823eec7ef8fe5053610641b085e70c0d028e05185a913be27dc0f581408147032c0138231014627dc09692a08283177c4b0412d805200540f584cf12c20e8c1e08fa88147032c01382310192009405181511e99028e06580270462025c7d080951ece3e9c18c829d035a041404c8fad0d82028c09683bd1956139c3ca412d8052005409685d1078a0f044f48faf1f52133c1d1412d92d223c49508ed7099e256442d88bf1166254a051c0991f5a0d8420c80951ece00a400a81790e424c341d583bd07820e847d440a18cf6191406580270462025c04a832d0142) (ReplayFast.packedGroup 6 0x8aa004d009020612ac80680ff00663fe40bc89f90e2a1e649768109200206d408e8ffb0232018c14b802b0dbe36d4004900307660ab42d08dc10461040e255900d01fe00cc7fc817913f21c543cc92ed021240040da8063052e078c36f8db50205078e08e8ffb0236366c6cc8075200a0aa47f585a10e0105e6084900105d200cc255852b023a3fec08d802b258e08b2084cab3200a12ac8068109202e16bc0bc80331ff203fc153900320120bbc4ef89f882f300cc7fc8d430956403408490170b5e00cc7fc8297000b00148044109956640140198ff9036a0a5c07f82ab0846042408e8ffb005a00ac0478091200605e4807410982121b7a0bcc43104d205fc205411da01205e408e900482f3078c80b801f004a000c15585e503c605162159016823b051403a811d200200cc7fc87db003e0094001841701b603dc70e414580ea078c80b811d200200cc7fc81ad0956403407f802d01b20abc804900305de0c640a28179093d078e08e90010fc21c94255900d023a40042d780331ff20a9c0f190028e4b12ac806811d200216bc0198ff90e4a350e08487008fc32acc802472580663fe408e9001021212ac3f0900c8e0312ac80680331ff203fc00f80250006037406d8429084a404c6a1900e823b00ac08e870100ea0a04802470182da0474380802b0e4a127a380c4ab201a00cc0158421202e0ac43808230823b047480a47e18842127e0198ff9011a06b407f82970dbd04760b684ab0066007c0128003023a0ac43f08417093e036a3f0c033095605b408e82b108463fe40d6808d00c60a5c1b3923b0fc21faa08ed4e506f2170c326811c8957384c80080331ff204242554e139c263c3c25582e900561bf45f74e139c260ed400b80849c4300cc7fc8025000603f48048ef905de4002709c4ab05d200cc7fc8e1302124002709c02b045912ae21380171c2612ac0428f0e9c270f7478784ab89562fbe72f9004895700cc7fc80ff005a12ac15582a9054e405c80090092006384c1ed90150b4e3b9495c83dd0e263c3c7198bee9c270eec2d08ee113bf4afc77244ab804a000c25547e180563bfa3c3c29701fe00ac36f872585d208b2380c2d9267d051639281470e0100ce0a28787200a0aa480089fd00663c3a3c3ce89028a031400b9222828b40240898ffb022a03fc015814513be4b6c3c3843708621f8480947878f0e40040128e13202905e60bc841909c2102c8074e13800608ec11e90051c263c3a3f0d00f1e4a0c643f049df828a044c7fd81af011a0a5c3c3900100ca108c1b38025003e000c20b89df01b5387611c8f0e93bf03f474590048847007c012800301ba4d820a2c1131ff61e1c800801f004a000c80b842301ba036c2138429084a4034809900f09d205123f0cac72005051672281450fc1108e80b81131ff606bc3c3900100ca023414b842306ce4c3c398930d1c3a40344ef8e4320160ef47f48ed11e1d38760898ffb0942404c3f084e109d23872211c1150226108c210901324ae403270ed251201d2b1e134904504c51e1e56387868b8316e42e08652893f03f407b849e95f709147874787805608a214bc2971e26405a14bc29300560a5c1349003053a402214bc0250526007c14b802d002e00ac6cd8d9927de117411585bd8b6e16f2151d0450da20cb214bd001003e0a8c80b800308560a5a3a3c2d715f635da39dc2ab26c11bfe072816500f918263049005202a03dc12c82411ffd182621480f70006405400e8ef920020ec611b823b1ffe180c8024371a5723b92019c23d2029000e001900106e23c3c80a83b1006640121d8d015000608ec8004371a02a000c1a3c23d20010426177900880eb03a40738ffd04463c3a001c0031ff2030c06a80751e1e488c00c8ac7045101d60018ff901aa401c1b882ff245d000e06a83b105d20424787800300ea056403d90171ffa0dc40dc81bd03da391c70e90132a0a168480689f9083e0d1a1d8c0c301aa08a400c81ed24460dc478741098212089409f90150e7640141208fff009a08642bc92952a11042606180d5021208aa001d0151e1e035412182451ffe401c802922f05fe3fe40018a0886e33b8c7ff43478e2a1e641d841c58e1214d40a2c7310f2901d680a81451ffa06ec7198075200d05160b29007202201d62fd80d5047a400403a8ff905fe08a411781f9092a119a03ac1591ffa018c03a9009054a06f480986c9084606e47fd808d034603541b382ed277a1d1c30485a1045e396417483472005040e00490030766168472c40039e1e039480481a301aa033c0648d9b1b32040c80b849f04863ffc80381ed245e39541b8830105f60ba42d085b7201a194c1e481c5202607047fd8e1d0dfe051438a923b20161e6437b8d4900fa118400183ad0832388224fc49f1e1d040e7878103093f091480241039e1e03940818ffb0382404c2118f132012068c06a80cf019201846cd8d9904863ffc80381ed245e071472a82e906020bec80685b90ca6046c6a4900b26da05143c386f086e303542df8e46838b03940d183c9083e00041528299202e186480241039e263c3c0e2900d0842040c12181ed1ffd07160e3813f02da07146cd8d99093e04147898f0f020610748078f1106e2068c06a80cf003a3c3c6cd8d99245e0ba40a2900b00b6484483094b10b724d1a081c105011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c124ccc6611331080e35486a72286080c5a78175171508c6199823092af04bc4ab486d825e147c0cd405f80be0dec4b1881b10da20626a1c67f095134161868150999315dc2fe85b2995f195c32c8c74932b15b43fb47318e62265480e4c599bca2ef21b2c3650add30ee16f8372925f12a4085892e97df016423c94fa97af11e409b4b89a2b2445c0ac8fa495f7133c93f4ab38ae6119a504c6591b7507de0fb94ac93fb19a44fcc65527211d163a2869a8e7f1cfc12449df8412270632d87070d561dc43b489c09387082c3f492811383221c2c5498383d6292249cc66524f5235e75c8db8917f17f4a4347e18c9e0b6416b8857220d1f6e18b858324ca3c223e2d1971b3d1e1e2e7866726451d161a983511c761b12277d285107a1dcc3b784ef063d0dd621783748e7706040c381c10a051cc604d8995222209cc88c472596aa0e1c5ab470181da02ba374c51f25f110e620f8555075610e4262431d8bda3aa418e462784ba0c92304c3330bee54922f2c8d71d0516be086858d8372060a2bfc5250afe16342d785e507ea133c68d45e58afe149429384cf099a179492189228bcb24d46978aa9039e329c76c8bb11f0916be2678cd88b1b33242bfc57f0b1a1334536458d899a12bc286887516c916262ee8c9a8aff149490e84af0caa14348bb44238412108c173453589662bda27ac04d010913463518b22895712ac8d89191046a3fda255c8bf1f66090c8ba449f970e2ad490f8b8889170e1c4c141139b963acc0898e59061d119e1c385888863189c8fd43b1868e0ec433386971a090d1e1d8834710090ec61a386650c4a18841d88d0f171e17741048ef505c1108e778858c882f15fc1db85c287630ec4332866917ea199c68a85790cbe270c4e086631516170c1dc83b51912178403d942b28164a542118fd2876319943338d150af252521a3c665068e34243328b8f0bf6199c68a860d1a32105ca15940b00b608042bc865f138619a45fa89c10c4a198c31083b1087e32242f082e10eca1e0c211913b296210c4018820f162e17b41288c410d520ddc56e4431a68e4a541f6442385f60894a8f8430876319943338d151a32105ca15940b00b615e432f89c30cd22fd44e0866307621a1c2f08c89076a13441c890731d9652fca58822508ba35221d8c6650cce345468c84172856502c02d85790cbe270c3348bf51382198c76783b1044a16fc2118431a68e3522211c65105aa0b64a4d8c41235a06048e491b9063245321d8c6651386199c68a866917ea27043319073227652c41d844178cca2e3c68786250bba0824a3343b18cca199c68a83b5191219a45fa866306162a2c24a84c323a90d1e3058346875b049491a437586d6102a1b8c6d126f50d1e33389411a090c5e01687448603049c0928b7685fb551caa74007800e419c828826d20c50bce35d8350854f3f44153907d02c63d42153c15d02ae3ce214bc65b1b0508c615f8350844706e40ec41078592082caa08251020e492a0f1c2c71e09069e052852123ed05e632086431b89052e78a8b78828b1d8c78a411d84a25462084c5dd1a4503763278641060d00ce09b8f7e801304340c14007800e46d4138917e800f09cc13791788003001c7878bef01fa0002001c4f50305000680a8001000e2bea000d005202a00042d080328003001c787800100da0d1a000c01d000e3c3c00080031b36366411e824320023ffc8038ef9152207b4180841705f600246a4900b084e403462c80dd141101d60fb822a8067001c787823d0486400472a8ffe800f405403a8007202e00740348003006600148024103809e488a03ac007202e405400e806900060ac407b80db028a001e80a80750b42169480680f7000d01d603a9001156627f48024075823a21e40848103201a108480a929520160f041ae83ad0f3203dc033801d04463ff40018e5920060a7c77d82ed00ea24e4802411d820640542fd801d00d200042e3811d009a07b4018857f08cd04762fd81030b8e405408480f7003a000c49c8c3a82134054081900d252a402c1e08bb1202210841ae83ad0f2a1cc41118ffd0c12404c0d585550a6a1b248044103884e405400e80690002040c802823b048240047ff804d03da00c41b483752a11040e80a801d000603d477c900107ba0ec206ec159195d03660a8848b092e0bf2004c0e51ffa01d45eb400581fa1cea000c02d0956403408e8ffb0002105c20f84192026403c27f840a800300248098005000100ce5599000800b037480084ab201a00cc7fc829701b2040c80b85af0009036606c80dd200212ac80680331ff203fc0598075200a388415582a70296405c80187130b5e0dc2081c0dd200200cc7fc829701fe0abc804900303660bbc17940dd82123ff41118f0f020616840198ff900c60374154900500ea0a5c1569003011e40240d9930f261a12ac76f900c8213037408182ad2006023c14b82a9200a01d40198ff900c640240d9930f25da03fc00b87c51e1e1ba4042410381ba0aa4802807500663fe480481b3055a400c047878681bb0024809800181ba00cc7fc801f004a000c6a284291ffa036c0d380f71e1e05640049013023a3fec255900d00663fe414b80ff1c2a000404883c3201e402c27f840281bb007c012800301ba0c5a004c109200200ac0bc800900ea401415487010b42) (ReplayFast.packedGroup 6 0x391c94a81ed1f0e16dca844f879f1a4d9c0269223018a3e1c7234f8d809a488c0628e47252a07b42dc95089f0f07b47e282189f0b100c0074f7f80a608627bec69d0d46317a7bdc65b0a3e04bc57e432d83060cb27bbd22d29293dce04b928c9ee30cbc1924f6f82e236c2772cee524593dae25b84b315d13da610588489ecf081ca3a4f618a42319a6ccc69d1b313d7628f93de8f4f1e9c0004d2f9a0212d46974f5983760d4a7aac20b0f0d3b862fc8ee1280a215a7a9c6450c9e17127a8c2091e9f48044bfc5d312fd3d362e8857323553d266648ef89e57073c25a8fcc96931a843518b488237061c9589375023600b406b83bb09593c9e32b92ce863f1dcc3b7831f0c621102792c1c125612f7625f8bdc8a9b19ec1b4854d07753c8e32a90fa9e3f133409b4cc9830e046c0168cc89d9f175c2f08b5e99931a0c66492b126ea035c0e094a11d9e0eea78ec6670bae1a2a66dc17519b53c662578ddd13a93c4e0928a509e2304945244f0f8a5a13ba784c54312dd3bfe113860f2929056e0ad8f2a9dc33b842cb497589ee25d40928b829df704dc6bd81329df3193c9a24ee5a98a496a771c6b70d6250ac2bc8393021e236a770cdb30422167a277c1750a2a13ba76fc0cb12e13b5604684e90836029a765d25912610c061808a77025e28b236fc41d0dbd2d1e5a38ecb14492d1e0928127168d1c9e28a819b0e561c9c93487c92591222e848888a85170a2c093812517012ee62658bb912f927be8a287dd0cb20e0425889ef0aba065444a4ed1a166228488747b38f662e82767c6b70d6217062e0830e9d9704bc0928a4c90a7214c8964ec1aa16120a150c2a1053a464a75cc0d322791ba610086e89d170f84908925a923b2474744c491184e36b23d9c7b319e92ee68968539177138ae322863d0c96194472e454d8a9a38aa741c64f0c8a192c3288e4b29b51cee39d8508999304640c340298a2200a2335c66b1991044e16c811290d719844354e5f8bba54f236ec5230db9365628f8d949c8308e47204e33883248621a3c553068d105e33f84169187157c4614e2381be545212dc2bf04b5388633f913a9c03055c6e14ddf899a37c25b0c5f716c136c62928db09b0f0f9c4d34d838cf626d26bdc4512a3935de0f794d8866f196419b4d53866646ca5d5c65b28452ea632a8d86974719649e24b9d8a3e38025cac33329e52e2e28e920696ff055c7c34b718d4e354a5b0c33322192cfe341949a957b0cbc9364a3585ae35da482c51f13c5237e32a865b1719236e02b927c908304cc09b80591c091f9602a836b0741000e0e0810d00051e161b492d88e3b14641c384b31bbd189e260925d24e515662a48525221610b46d84557895e1f2a209c66f1209080e6c18b951c42080c5d4841316c23a0c3e58a35099e073c03d8b7f024e05ac38e87e50ab9104e10181eb1751080e3c28413040638845d58b3f0cda477459144139b0635ec5ca42039b062e543c291dd236e2ea432a8b7104062d8425e8e5f1c45080e3c28557173a46dc5d48559082617ec6c18b951756080c46d88df0fc22af419994051c6610ac3138b8b1082548a313c6830cbe11646a98e9d1daa189ca568fab184e0c3a55ec8df11b6155c5ce87e116e21e145d591b71752156432a84130bf6360c5ca91dd0cbe080c7108abd265e0294387883d0e5a548c5c58d531daa3eac0b68e5f0339104e3c28bab0aae2e747448e8b174619ac6c18b9523ba388446d88df11fe46dc55e8ba90caa175c7608d4f1d72441c3268db30a6a2bdc02b841316fd3ae647f8abd1d1246dc5d486550f0a477475c4ec18f0a47742ab8b9d0bea167c75cc37b113e2dc2754c22b1caa15f42cc4e8ba81650ac2bc868100b623fc9a985c49d13155c5ce85f51d1250ac2bc861d15225252744cb3f0aae2e742fa8ba304423a245d4861d2a7607ac5b085d91b062e548d2834f146a073c8af4e898f0a2eac71086550bae4c1a6bdc4c114691e165f8861311be236c2ab8b9d0d2e17d46c18b950f8a030c1618785175228d48db953b039e4f3407b88f88f0b1a5c5d1844316c23a0c6c18b952512208c3ce867b146a50b493945579c42195c2ab8e8316c207ac5d487851af61c2c40d8e890c16258c5d14e8997e21e162ab8e8316c207ac5d486571c424774385881b1756210c2ab8e8316c207ac2ee8ba88aaf360c5ca8e211d1235ec3c2852b29fe1f742ab47859d1235ec3c28ba91c4224b473d8b3f174619a42e78af69af719ec6bd93fc9d131e145d48e2123ba2eac33285dd15ed38ce6c18e5f17291e1671087850c0a28d46c18b95039e07ac2678b6116fe01ec7194785974615cc0f58b61146a176403d8b7123560e0c3c24e839b062e5425f8a349cbf073c51a4e458ce64d8c83992611c870ac491745598a56156271dc16d0a11156651a8e211756360c5ca85591752130492f8db88ab3360c5ca81eb0cea49bc5b084af099e01ec5bf81cf1b062e5428b85590fbe1c64093816a9c670e1409387be9c43360c28d8b949c3b08940ff4e138a2a05d47604df98a3a37e26e0c3b50cfe114425146ed824e1bb26ddc655260d366e2b9946491b3197c8a7436586ca23626ccc6570ba215cc91b91aa9b07360c76b8ba89b0710fc5b08d990bc2360a6ccc43f16c2130c51a4d8392822eac8ee865511fa20745b88b4f8a42)) (q (ReplayFast.packedGroup 6 0x4c6a843898026355a1bfc0131a890df6009926681b7004c06d4031802600c219bc01308a90cd60978127144d0c6e1c38a5c85df082c7bd40119afe0042169d4f916b50b462fd9492849f152449641238976048a0f1c697191904d6aa88b4481a346b436240cfa4961d346aa40c18d2e320a010c0330e0a093c40e852b1c9a0082008ccaf002203046358c631822318463380cf236e2efa067c44b019e1a5c63440cf826a15d42e9866f019e17ec7db40c1802232bc0608c71182631d463c91b7002619c44a9865d0d4a2f0406884490f8a031481481e318ee1814305952f1cf5078e2e9946b16ad03461fa851300660b4416940c1802232bc06091b701a2078c6428bc3059e122c5ac41e3870e147417781e3236e2f2a0f1c44b0066078c34b8c9c818314740198c811832325c22583f5063614ac27687cd0f7203042bb82d10fc654c45e340c1992a0304302431b806639ec4968c95178e0b462bb82d085a71a5c63b42d1859e19bc3d48a870ffa51220f1c573059e19bc9f8833681a330541778c1c802332bc068801118c104d61648b54819f00cc3d486e70ffa1f9ca388eb7049a0944100825b15c50046631844b182200cc0088e7b0a56384a008cc6d089614446338949128e00cc63485730b9e199c63593b5259e1c3c4158335019e078c023837f0f261d2416982d10bf6004427985b10f3232aa068c0d10d2e17ac09a8c71190e320c2e786670e3a250463f41358bd632bc09a8c7b18ee173c3338bf118f215d41fa894d12a217ec27d949306fa0e243fe87a10f46356c2d885b303ba0c6c22780110f320eac20f85a382ea1f3a18dc51300660c6c3f141358066112c2f88ca3193e15d409a86430bf6168c81588ff179a2bc416793131d91190e2ba83f50a2600cc3f194930a561ff44968bcd059e19bc3d441358aea112c1c38033131e04d43f386630cfa1b9c1678bcc8be317742f8867b026917c664e86670e3a250464745eb995e320463a8c970bd61a5c64a45eb87ea112c64c80330aee199c2f585fb20562f1c16787030f0617c412888ff15d517ae1fa851300661f8c2f5852b0ffa24b43d482cf178d13ee1fa8f9481a3306460f8c1518260e1c28e8c1d07ea368406887a486371ea429582cf125a2f02177c3f50a260e1c22592a1095e07943dd87b50f061f24a49935909d9078e2ba8033019e1bbc2fd831b1c5904d61fa8387101650ec7ca40d18bf60342091cdf926c903464029302819f00cc29a880518c903065ae84af258a299204fc66713f101be2928e8480671a74019869f194901b61cd8edb090501ae058885100a2120a034cc7b29163262019c6a11afe1a7c64240238d3618d432186c7065e494c70b852309f6140a010ce7b1835007e1129490802700cc01084d30046004c8a581eb0041004e00980210066048c2d081eb00d1004e03580130042007c46e81390066134c74f8fb480d700840f5885880d3008c010831120f500ce88280218066259c06080330042253c25d9291117500860608023006601ac477802101a2130433481e311750086293806b00da01a41898021124901ae060802300661a0c03580cf00de027c068806d061e0b1445d81351212199c34b895c826b03440608023006625ac3328908819f008c4a784bb0d06423c48c80cf128225ac45d866501a704a478140cf8d0601bc036806b09be238425440c190b200ce09a80c1087e034c06883131352423c0678033116a231479588ca806710fc06980c10626033c84789a90066143406882ef123e267c2608e9f1e06199c867899685df12d409493cf1276222c4dc40cf935210fc4e282ef1a61030621f80d3019e030400f8013026a26a43674135887e034c019850d01a226a4425886113c62202019c033087e213a019c0331b6e007c009813500da01a41898e9f1e72431c11e90e29b6f01bc036806b0d0637d4470c651061d00ce21f929f00da01ac00f801300661a0c09a8e9f20ba0bbc8158021061e3ccc31e83490c2d0bbe00f8013026a3a7c06080cf03b214ac068806d00d244bc25782ef110223840e7927321423cbc3ee82350b950bbe74f8db70a2e0bba6dbc01f002604d443081cf1da50bbe6db93bb24e6212a019c43f019e03040ec801f002604d4036806b00d20c4c74f803320fa431c17790dc9a6301bc035935a8043004c0108d3104253cce03680691f723ef479982331e6d3ef611a823f21893eee0ac81531ab934c6199929f0026008469891569f7301b403490b51e6208e485c4fb580da41dc8644d978a4a365a7d9c6a129f902ce059807c9d7320cc711484f899a3ae2177c06d00d60bbc182884e9f5f15cca1f4fad84024e827d4c7e70fe24cb43ab8769020d3e9e22986928e8b0cbc9fa87449f473e8c69985df193d3e8e2ec85d319310de632786450c9619442e4945906f12e8e5d182e30c5618c49af4fa1aa7608847d84dc58c82190c26d8dc49f37197c35493992691043e330810f08e6236a7ccc57d03da16623e2c7c517e13e564c78f939bfe524a53ec04b01050bce179861c93231594a57474b932229f2390c7210e953e4604a930a8e431c840ca818b20453e3e938861c9f1b0294000432d865a4a3a324c6830952496c32486511f0d121629384849f0f4ad4a75438d88ca01141c644618d4e194c230845f006101360269223018a) (q (ReplayFast.packedGroup 6 0x144442544fb8a362d6a277c52115c51346647851918d5115e25d86ec863f13ec43542d1802200cc09a8ca719322f3460f865705a2324428d8457063e321c36c882a863f0ce4a7a852d02ea0c7c41e4457826a2f3460f8b6318f60b3c01981e885a3307c0088ca719320b4429384571772321a22bc51502ea1f0c3bc872d12fa132c951811f12cd0b4663d82d1190e2d8c488875f265a214a168c2cf0cae19b4019817508961f0c3ba87a90aea328a09ac6550066162c44b82d108ae12bc268813509de151436c895f0ebe047c415851b115d15162a2887489df0ce42578c8b1e1e32045ae86d912be1d7c6b14135826a3062268c58b112e0b4426884ef06720b4c29585dd255113be19c84ef0f63149c5dc44ef990213bc29582d289a3149c60c88dd1772236a22bcdb9103620643b984d10672543436c817508ae2532268c4d118311b360e38e8c89a3134430488b489a3236c943436586f60bde26592a285a7149c228897d09960d92168c8970b1613444a988d7260225ac1678339095e19a432a82d31cc21db440d883d05ee0bd44b187b10d9a04fc10f82d118ed0b4e1678339095e19a425982d30eda206c41e82f705ea258c3d886cd027e087c64682d18a560b42169d28105a5235e4a988d7123225c6290851f18c1151632a80330a89246632a8e6117f5235e63a88d70f861dd4934891892a73064609851f11bb17746dd44d1912e162c46e895309a225ae28f851b18e5134633484d092a736e440d87730f8605b46fd852b12a6148c6d649538cd20a8c268491992222d7246ec58b112e36e440d9281182624445a248978b1619a400880331842326c4a988971926146c4b54897802230842938919095e25f444b92a31772047c644851512ce1cac93488dc9233004464d866914da24649408eef16c9259e0cd81d3033d254e0088c7d059e00cc0f48b649233206c4e448f588a62b1246eceed16c9235e0b6912d1299226e35c861c912f05b40ba912d1911115e19c8db910361dcc5ac88d708ae20dc10087cf15cd21d672f8b588f9f093412d458b80222f3c5e3858b175d034e25d80d28db30ce48f7932d0f6214ac36c950c828714b40a146d982da27422a2c1750a2a1512349c12f256d162e72f8b328a8b20ac99687c285a317ec7bb42a38a3e145463842559c96099a0f1c2d503860704151830e80434dd4187401180220084011c4cf25410086008866100423264011869703c62af46518b6301822f347d1946a81830cbc33e892d018240aa0f1c021002231b464c8609132e321c5e68b6319460b1c1fa820900bf0b843b2878305a223fa011c953004300443308021065e017c011867d125a40ac6e580c186463aca011c02100221a5c02f802310ea232c01986550e0a20744b1899f0181041e78a8bc6804719842938023157a041c349818300123b02083c32f0d4a1514a9c86c70c2e0d5202fc05f0041030632a80332ab62f2202fce8d002219846608d831245008643a86550066250412a805f125a265c060851b10561c1c382932d056e49a401081e30a922d640838c8483c724b42a48ae68043030428d80208183305c57481e316b6323c2b985cf04163ea42c5405f84aa250443a8655002200cc02f80c10f9e146c415932d112e0b3c36c889b16b2114c29282030aea09446f3832107d638ea36ccae70a4a1b6244bc03317862ccc56184530a4a52023e7c971178903060198c15175e2d1446e845311e9008632a8c17149213040e7802080bf00443048c1516b2017c06046d980662abc57384531ca1095643a8655006624644b3892d20561a5c29585fb132e05d428a882b0e0e384c3e4932d0ee218b431884f10642024412a8eab04063274105948484ab18b444b8aef15da09543e785cf22661b64023858a932f40ac309892d1d5e0dfc7464967923221d401989670a2a265c34b93c3133f00cc5af889b15d925c6167869712e1265e0198b331ed22b0a4b8cae9191a3d545ad4967923221d40088661139614340ba89670cd200cc4b5c5dd13f1259e15f83330bee259c5994919826a21d65ae89411916146c532891910e9259ea53895d849a4e124a9cc9912822d8c60f86570066324428d86ab0ed248024a8c51b13f1017e2b9866700bd253e1bd811f1bdd017e32a805e929b05d464049498bae32524a3c25128e124ee0928f22923f1f9c3a994708f4b11443d2491999324e94645411182222102477c5150a42318a470d3cb2055237628d8c1691b7145460a48cb8a42146c63248c5a35a0a3245dc205040e2d7245acbaf15aa115c5a2488183e64cf2439c1c10a920b72008c01110cf3e5c371c32f1b06465c3d1837d0dc521862fb92171d19216616187a28a7b1b143228f7085bb13f40c182dd2795008e29e8022821f03bc05740138026043a42bc0131ee5213e0098f908c93004c3244461802611823a2c0130e89212e0098f869017004c7cd48058026236a3f0c0131dc51f360098ee08f8b004c76f47b580261f823d2c01310cd1e8e00987c48f27004c979474d80263522002c01300091c7600989708e07004ca5f46ef802636ca367c013275d19be00995448cc7004c8f14643802650322f8c013279917ae0098d9e8b67004c88d45b180264182288c013296113ee00993ee89e7004c9fc44ed802621ca245c01310ad11560098da8889f) (ReplayFast.packedGroup 6 0x165c2be82f286130c240f888f4923300742cf859907361bba47ad4df0b31225e327889691df13d47f4859e91b7175c2f08a6685e70c1c11594ad057a0bca468c5f51f3252b447f8212916b15f418794ad1caa187244bc1f10b3121d62bd8ee48e070aa47f545b78bc241fa20bc685003e502ca15805b0af21a042fa865f003a170c20b94e308a2547c38144178d02197c1cf836d09be388420b83b70b6e128a420c3f513f5013602683e8907b4994a5147f9849a069a367ca8d096629ea365c5230d7d16262ee86cb098216222f2c5d72671042672c8e470511007e00f85e50211076e21586190886213c1aa4109803a04241978eb3003e39642a5843b03b6110c34287f90d9e43f23fcc01f02123acc72c82d51b9606fc3f641db86a20d4c18282bd03b51b4e2908cac8213042400f85e5887e152a2edc5dd0bc9162e351858a8213007c2a581090bb600743099197132d176e00f85dd0bca176c365858909821464a2746cb8bae2a5a343d4e900e9186e22884ac885f274421785868bcb175c69a45db8bae331a2c4c5d71a39042600f854b088610ec00e810906fa07647c74109803e152c81581090c3a226c35d85db06aa06ec0de84cd08a2484c95e41098b1223fc81583490211176e9e485c50bb6513c351861f0c5627247828b528213186c00f8c5d0bb61984a928935001e1afc28685e5029e042434384af003e152c49a800f0caa1c2c41e866101aa1a0c2288feb095225bc18783d50a560b14240811f246a1b2c1014109821213044e446cb8d9641ac9718dd71735179632a944f02124e9c4e445dba7921714a2789da8b8b175c17e458985e60af400f801d0a96265c17982bd029e0074182822b003200bc38e454b8bba17844a44371888e1fdc07e83568447365ca8789d0803f007c11183711d6610fc222843d0a961b447108897026d0dc61b88137003d0dc634b8c5d0446007c21f843d0b12199418b85c5095e21d2111c01f026e0dc46e585db28a206e474682228bb7007c1b886a90cc2372c0868eb305aa1a047d380090ca618244208f6f0da61b44a974371803e04dc1b89451076a053c22884cd1a85171618b88ef080a161e22985250bc90dc600f813708a2171400f86970b1219943408c5d003a04f42ed837d0fee161c257837128ba0534099951b0d1b1af41aa4587803e0c5c9ea813d0d2e17142c4866518ba161c47784770a11176e2288429077227442ed84a28b0f171434b8c5d0b0e007a2e2c43b088617142fb80d28b871834974458791de04f41b8c52511e9034e00e837d2a86036a00fc01f1d66034c222843d0a961b4471093d50b0d034e00f83710d2e034c1118589116a0c0e34e830285670df430e42239d660b5434084430da20c3c0a7922711b5034e1978eb305aa17dc48c82610886088a00fc3710d2e0074069843f088a10f42c4854b042a007c2e1854311a20e2200fc445087a152c00e81d501b60df4337822705663d4c00f82668b87199421f85c30ade148c34645c3887e12bc2e1468d8bba17845328b5d0d1a31d22a5c01d11fe183c2a580da8b87513c2f089708a97075474640d38d2e31741b880d30b1222d4181c6651491034e18186970d0231741b88655076a1fe410a85c5029e152c92d84a519ee483c2e1852b038217ec89b80d3133e1c2c259883d2462259a524d3c916452466a288a868b8b236c00e843b0d02265c1be866f044e0acc2e2858104cd236e21d801d132e23461be860f1f1d1fe622182bf066617dc524863d05ae3a0c46e430386e21a5c3428655003a12bc26f83db07ce10ec1f08ad5132e152c0a78cf7243a4c9c468800f25ae0c0c295944f0ff20422069d13701a50c0e46882250d020074256830311b618ec2e1884b0c32246410a913700b9152e22c854b29412b56113860f25a9161e5de81fe88e32c9c0528ccc81a733dc238821501a6161c3904ac5984e3eaa4edc967021213de27b89da88e33a9ca2789671a1e314c4458ba081a74874069862308e1034ea2785dd01a511c63328e7112cd0dc62388def08e2365c34b83710b12199434e85db895e23ba00fc581003d11c61b886972a1611c44be8429003a51442a887f706fa114c2928de50a12374c1aa447192fa11c20ffc2d503fd11c61b88681003a51442ed8ddd0d7a11c425183b906fa1fdc1aa4a87803a23fc30785f11d19176e1b884af0bb523be59185e111dd176e34b85890bb6513a1b8c371138b11444e2437193c61a5c21f83e107aa257ca4f84511a8507fe6e58eb326ea0dc200fc225003e06940ff4a499d1a088c0ec81bb044a4dea111c2bf11fe2374746860f04462b1a4f1c4cd1b8127262ee8a9c938b133424049b98cc2194c357847e9353198435384530ca5267e3a58720866f198419b8702932f10ec4b5c44301b5259e2ee8cf4923317dc48c49538d761872181c651060612b24a6c333051d246619988dc8bb74f442ed88ca91bb0a247bf828c8b1317842c448db8c9a16e425648af8bba17845328c6718ea22bc5ae48759af621d22dbc5bf0b6e350c0a7830316e24d7246bc14d026522d634285e10bba4c02457c51d2865225e6bd84cb10eb0e849514853900a120a40cc92d086e40aa324c14d0c911ea629c920881a72e8467a8a9d01a6314a346c0d30d1a30e2376c22528211b6634e869f1a71162e34f8c4e8a8b)))) (q (q (ReplayFast.packedGroup 6 0xc7c00986550bba236c3858705103649a478a8a31209a175246dc69711b5175621f8b90863f0c7c484869f0caa1c14934801f095e27ec2ea85dd22022cf45ea81a705c20b9c37d824d0c620b1408f8bb512be0cbc5f6924902da4eda4fdc69f003e17748808f7b1679242600f85dd22022eac59e48db8bba1b622eac01f0bba2f8a18fc01f0bba2ffa09ac53905a5004e0098ecf0bc200cc2ea8013063e04d44fd852111b6149c54848db826a0b1c33494cd1212236a548c6550e0a3944934864d28524c62405c16d1599175600985d500263b3a3a6c51f025e383a18fc0130a9504d600f85d71791004e00e801f0e9a004c09a85f90af254a4a71931d1522202c354831e952319843428527248a0c4c27a80789017004c09a85790bf2202ca94491981da0a32405c333057e35dc3d2c7a5296504d62f08013003e1a142fb874d026a0cc4354899911fe18343fb8e8c802724643a680131015227e2c3895e9017007448c86970bc21d34a15820128160e6c1bd85f529c6007c32a88cb113e15e4019865510561aac99687692632080c5578b65023a19fc228880b1689227e0198ac3113e2efa4cfc52118dd246648c85e1006619542ee8f610ec617745758f1516b9246600f85e10bba2f1a16ec1c105b9234618982308f4b03c414645c38cc21e92009c5f52816538ca15801d0af219fc4be85c32a3e004a461cf99042522d628a8cb8915f04dc000474d916a22bca15940b00b617d400f874c916b5354457474da80a1d34710839e9077148c39d474d9522550c11441f183e20a222a2c2c703d111be32f859508dd036672c883a809b0134839401f803e0364352867d0e9a114432f801d0bea538c46181f3116a197c1cd85950a8922d606c919715d200744cb801f01b21a943a688c30cfa16dc4a088db133e22d2461c5f50d4a19f42db93211232193c2be814d11a116de228865f003a15e451a94a30b6d1d3659f80d915c619f4352801f0cbe250434d94cf16a622d42ca94a30e9a0b5c0f681f309360c3a45ac0d90cfa1a6c6c1801f0bea230c2cb857b116a0eec27a84911fc2504a5a9c0d915c6360c8cb801f26e23fa400f80d9264240ac2be94ad003a0df405148d191a252b481548c391862cfe06c801d12d7465c6c18ae912d5117622e89c891872b8c06c86a5003e00742fa8b3f29c6230c1cd85111c0615f43778a87029a2342461c01f15c617d459f845101b219f4352865f26e2441c0f9864f150e23440a688c291a319f418748c381b21a9400f865f167e114433e8ae326e217d4a71801d100a37bc496849111a11d3606c8ae91b06465c33e86a5003e197c00e805b04261d3419988d908aa0b5471588c32a412cfe57185d5a83e236c2ea943295d3184c81545b78b6e0cde1c983368b6f15e4a1885972a5616da571c69701b12b562a48c28910b17e492247a9977a10b43d448538d3a1a7c69f483b84560aa414445b78cbe00742cb86ad0d72214a19bc57907360cda06cc0d9087e007c06c85b70bea20ec44249db802e0e6c4ed891893f7175c63449dba9c6197c00e85970c9a191c3208852910b538c22884cb12fa35ec430c9c9026520ee21e8445003a15e477f80db08a2132c78445b781b216dc41d941f003e17d432f833311de236c25d8e8d10c215b42f4483b93f6007a2eac9710baa22122dbc01f01b2276c4fd85b70bea2b54a12883b0036084ca70483b803e03644ed89fb107616dc56a85950bea5094543814f088a007421e80db11de0af40514ad5829e111400e843d01b6199434e801f13f617d432a85970af64f545648bbd057a18742fd8ad515c64ddc295944495c712bca274ad592e2147c2ea937293b7007c06c89fb0d0617d421e836d13b615846fa83bb2422373a4fdc5791dfe1a0c2e185f5003a11141b6883b01b60edc59f44f78bae34a206cc9fb01b2007c2fa84f7072a20e4a7193710c82234420b8dde89ef036421d84f6950f08aca568ef6949317d400e859f2896122a27bc68313f6007c06c801d0f6a17d454384f70f9a50145248a8d829a0c3a27bc01f01b227ec543820108861a0c2e2801d0bea4a64468814f06fa036c30e82af1d664f2427b944f17521da461a44f798ba13dca279409164513de62e944f09ed2a1e2fa801d0b3e16641cc86ef029a3a2a524ce471cb252b472a80c512a607c2502c5d719f527ee00f85791dfe03642fa88f3003a1ed42218d4d13f617d447f82bf066650140ed8ac7051927ee2fa88f3073250ac34082131f32207a4edc5f506da21d4254910706d220ea4e4c68329dd20ee2fa910710761662237c46f0ca5267e26084c32999105e085813300ae2462181d44102e107c69f0828c81b3105c00f85f501b20c0c179899f1d1a07c432689c91266165424049c9803e053448c499f803e236c43a801f0bea23bc502801d29c6441c1cd89678a22380a0f8c5f5220e16641cd81f11a9e04cc184c68308a226e2181c4170b6e1a144ea830285e7490c3fb40d9803e17d420b85b70d0a197c25784df29c6114434182f306122344499814f029a259c23a85951d0a3a247c280d892cf120c4a4c50d289d234600e88b5220e016c28888d1061d22d62fa864f11690c262fa865f0b3e166423a86471362534a179c683003e17d41188309029a24640f882f300b6234418342f3803e17d448c823103e2) (q (ReplayFast.packedGroup 6 0x3ba276dc0130d0a0c4c76d8ede9dc317e41484edfa30a46fc11f8fd29db73fa404389a701e631bc1ac4ed3862e04f2439c87317e13b461bd879e9d9f2d7c25e8b929d93070406d4ec1840a29fa688c5211a2135162598d449d57358c14280c504d13aa601090449d3f39443774c7d9cb20c92541ca8318fa12ec5364e97950e0c3a741d3e30649397e29686268a0b148c28242fd85fa4fea728c0c9017e032c0668e932446028a0fcc1f90dde032c11544618dde118217ec09f05f9393661583f5187d38ee009868e9c5b2a241fa8a74923f247c75b4e17a08a000c34d4b1183e62c42709c2cf2a7d383e6cd8e098bf62fc2502ca0527f52f4e0ba8bd29ab7356c4fa8d9a9bf71a9472580d0940b28144fc4df98a42145465d4df1840e3552119d1af231a49dc1198a43238937568aa911502b23e726e9c0a51975373e07e84469b8334d41aa4db981ae060248ac0a5122936de28d8d2a87a70e141e94db38a3e33f2616c51b1a4120ee2908cd08447088ca85883a80d330b4034480d8cae203257bcb0b014a32ca40ac0a5206d0dbe40a836f0b0529260d286c4935b195457b8689135a147c524881a9b5b1e9c85b4da98d7a528ca3f8f489b4318846aa4cf78a3e33da502c6670cd228126cfc69d0d42346a69cc0d526a1254e6518c6d07ea321a398c73102aa0fea390cd390e423d1a132c26512a51cd622282588637297c18d8a648447100c39a82232095317ea558c5e9aef1a74a224d63a91a0a22616cd631aee33ca570cc2d014a2b826bbc381070a332a6b1c383070a32ca49fc8ad04a224fa6afd3d50a15355e17e8aa08d971a9c3654cb78a2a146c65b4d558cae4ec26a8c6a10d4630fa2e2c69d0b89352628f90209a8b12ec54a4d2f954233e425a8d268ca334bc55446458c8a19446ea4d4386e612a2530d47918e50d8e1b184a6948f2984536852d14c50a8e25b82a3148d09ee052827a9a7f150c29f837c846b08d47b14d399da2057c0ac908691f33f8480c91df11f110062008f63078640bc0008d39031a4252098c1010262416269cd0a9078642aa50aca15161612e450f4a479b762a0a1b1c0d706c5228623e86b90b391c864508f5e863f17d42be859c846b1c8411a831e92cb1484a7f49558a4e49120aed1a102ba445a2d2c5a50b4e16a48e845a5a33a16948d3494b84b646b447f491b857a098c7b84807a42e201a44cca452106291a26ec9651296246c44c84dd12a934d606280d503b109f613e94349a633e4c75b4035806e00d400048f9a0323fb20e9c8f903a6245268ec0f7010d2ffe1288bfe99ff47448d385a923b10a8e81084c30545259e37789669493557c5244cf78a2a338a666c52115e92ee62908bb8998f114c4e8836b0a1132e60088b64951f2a3c54a453586f614d2656d2151e4532a608f8dde994b04bc5844c9d8d4627f264dc62d08d51a4e3348692851f025c049828e991f03ac7d24c5998b20bda646c5770bfa519263fc5f71df931e628c89f898e319140684c6f8d7a1aec7044c6b9e2a2c32632c52113f9267634f932e85b70b6c130899c93a3114ca6189d08d270b1c3494c63945612cc5174c6184124c62629c57910d5313e40d87e906ca263a61ac51b27f530ce87c8ff502be45aa614c0a504a2418a0bdc02502f521d62bc8874983b196caaf454b8a963e8a218c61f086125160f689449827004464d4c118d621ab4148807f051d2ffe34f8e968b673e5c2d945358a424cc228bc5170a692fee06a90e097f30aa47544be38d3e38b24a2c0191289071620f81c48fc7144c3f14bd38a2647f2424c6a3109110be21794b497a31474a2f4643a7ea190a5e0c1b9089d2efe1639468977314545b4442fa96e3dac25e8b02827b161c20280d7027a10ba537c38514dd088e06b82229757194c1b7847329ed2a0e25b84c315050dd6007925106ea12b25d4cc5d27f5115e00986a30c3e18a434f8c3308ae295a5a9c4d725452cfe2908ccc9573207ca1c943c8dbb135c70284530dba227c1c78404916b148445a4a71823e365a524c5151951276e28f852116cd26b628f93dc9293149442d4909858e1d32429ccf1120a347a369c52114e11b1e1ca937089e7153c36344e7866617dc0f8417b866200b400b864309e6097c0bd80da8027004c00f868511a10de631e8378863f423481284e72251004e009831f003a179622187a28bb74b84656851319b9162628f86d289ef10b46f283e8863f0c7c21f8012863f13dc00985db121212bc2c4831f278e214a2edc589063e176a2c4c4f7063e004c2f284af0b12242641c83951be215f43de93708bcb179400984f7072a4dc441c857d129217d44ed82128bcb2ae4a2745c58d3e33fc2598d2c89ef0c7c4d684f7135a171419786a9063e004c2f283a70a1a14a452482010d3a007c2eb8a0512122cfa524d3211492193c0bf8326967f4fb45be4a0597f212cc5f249ad863e4f24429c01f1abe175c42946cf935a1b3a27bc4f7096628122e2cb3f063e17122f2c5dd0d0a179259fc31f2792317400f8d5e95c72c0428c8b1e9597146c2908bd2957317749e84a918c1e171a4fdc62d0b1d242698c87690caa1aaa18fc01324ea0c7a46dc51f0a422f4240fc67f103d0c7e18f80130bba10fc9e845d58a422f5218fc31f0baa177455c88db058e48d40928a1a8bab007c2ee8aca863f) (ReplayFast.packedGroup 6 0x27409e8c5d0d06114443880130cbe51740a6823500df37bc08f806e84a7130c54a406f9e4601ba11ac39b0726259a09ec89f12be38141b5813c841b01742178527007e12bca15812c830321d4990410f80ba10bc087942b04a5043e02e803f095e10bc087942b05e61a34096409d8d061aa416a832f18a60272087c03f085e0174257810f12fa35ec17b820d02660094130410f8a4e0cbc6e5835503aa3e9c821951b27390176342803f13aa10bc01f84af00261ea45418dbb054625c201fd42b007e0afc02e803f085e004c32f85f50586021c08786a526e24c845fc80dd136211d493b410f807e0b0c04385f500ba10bc009865f066e0cac5d4850d00f22b5c009803f085e01742fa833706560b0c04382bd021e197c0c0835307360e4c35886bd025a2fbc1ab8cc91b52259c013823486af2134744871c866f17d432f83492a4a4d5c90e800f0d7e14349fd432b865e3acc6e595250da24dd4182405d807e0afc02e40f9826e46f48c6907121f209c44ad405d885e00fc07c805d0bea512c15e859d045603720c0c3530d76167a02ec3370d0a03e4217859b0c8200fc323865f0c9a1c0c327830f184e043c09b834f00ba137c195405d866e03e4217859b0c8200fc323865f0c9a1c0c327830f184e15ec2be813706920d3c08785f505861b2c043832b092a053402e40f98d0a03e401f94250302137c15e8fe90456460a0c0c0f924b23b2c19b803f0d0a3fa426f85e906920d3c217810f074e14a41958181121613e44b740f986ae00fc07c834f069a509432f85f5057a1b2c446822b08064a741d3856923050d5e1ab9425007e10bc15e822b01ba4c821abd259284a3b2c19b803f06923fa4087865f0bea1b2c15e8187046b08ac11a4337807e10bc75993e3284a0c7a01fd42b007d09861cd83930d0215e432f85111352100c007833704c20d5a230ced31b2d0d5e16b8e1c84c31a043688267034a09540fd8747093a4dea036c2d516e207fa01fc03f085e01b4129c20d02ff0bcc746406d80da09841798356813b0b542d58eb31b9631f4010817f0a4a0b541bb8683025a1bbc18792c3092236c2036c42f007e197c2fa825304c20a5423086a515d219f449684b30d7a123c4ac842f0026197c228812d1fd61244187864f0b3601b41c98511013a4fea259c8192a06248c1aa44618bea098432f842f052a094c01f8461091e004c35e8c5d085e04b42598c6f023e1a3c40d928127f64ee49c38c3689671ac432f8bef073636a474f9320825b11446ee951b0259123e35e85f508a6227c6d8873b0922123c01582d91d2d118613082f306a90a56354832f1b960d54134c1b9100d0986217820d007d094e21294d6841b25f46bd8451099604b618b8860807f04b42178253007e17e4199828928963a3469a8268807f1a14217812d04a6137ca258267226e04dc0098585209e256c00090c121a6436401f81df052a038c15c875b0eb21cdc98b820d11464baa129c683065e094c2fc82911d6609842fc8113065e16ac16a865f01b23aa418784610152489c74642538d06372c759832f05aa1b44187937508b24e646e08262825b17d43f6865f0b3a191c0968333248a15ac1aa405d80ba00c420084dc825b1a4c3f6865f085e167432784b3026e04b43208ef92562150c08d412d8d261fb432f842f0b3a193c2598941026e16742bd857d002644dc222808700ba00c4129908302591a4e32f8693085d12ce19786cb065e31f425947ed8bea5094222888d150e028a349c6830d96148c3d48539065e2472259c2d51b964dd43f64321859e0c82217cedb002650ac259941d085e236c5f3869f13f110bea15842f16c20cec57a442f961250ac76d84b3283a004c2178efd199910be76d942b289608b42598b09002636ec5d3842f08863c22217cedb2856512c11684b30d262c240098dbb174e50743428941159610ba5d3d137196a2c347818cfa96133b6c25989db285650740098ef68d271a4c5b0833b28562bd6a2582bf045a1a14767469395ea50ac76d84b3283a004c349868910364a0478a8c1d16112bd676d89db174d1a4e7718af489673b6c009869311b63c3c79584b709662d8448180331e09240e2218d4d26e112ce79584b3096e3c3c76d869311b6004c3428dbb17fa110c21f913712061e8c6624bfd97fa25045e74f2b9e1e3b6c34988db27752606097898126d21a22787c6931e1e12dc2598b33087e2cea787c6931db6236c5d34e6180264fea5d3c0131cc11a4e34980131db650aca25822d174e3c3c4ed8e609e1f50ac0098685096647845b58b9308864dc41108d4d16c2416c0528ab6974f250400986931db6276ca258f0f285608b43428ba7057e2d8419d8ece974f1a1489b908316ea2b045d380a504420c4c82b4f0f840650ac00984b7087e2d7c110894116ca210c9f9866a9e133d943d14cc59b762c7c66280a5040a4142349c0130d253c160978f229d7b04bc75e89109e07088410280a520913bfe07a82909d9f0c4c7e1406f80de3b3a771c66925063c52565c68b10364a0478a934b159618ac4fc406f8cce4ee432a8f1d13f2206c40e8033097a01ba730c6550d1e206c771870a80df4ee45b58e611f662d2c0378b849dfb399478a4ef793f23b8e34f82029db71b1c76d889d28563b8c76d4ee98dde4c82771c68524360c4c4924edf840a))) (q (ReplayFast.packedGroup 6 0x280a470c39907221f1424548db89b649fa3e2c14d0dba1f1411548a3923207c236ec6830db9227e63d851d18d922366a786ee90e30b649a04861872a38ba425cb8d157e2dcc5a8820329722f4a420cdd31629208e2908cca8fdb287c53a8137051602bc7c647e19a9e1d823e8c5970b32016c42547a98cae25da3d3d26b03411d6e0978cfc8eb304bc58547478412081c557468784124ed233bc209040e2ad2182c6770cba1a1c182473780021e9c13990cc8e3b081c1048a108dd7049450f46dd85b253b2369cb1d039e287a358c4d924fd1a4e351869f14ad1a361c28b668bd30e8424045c58d3a35522dbc44f051916ae1058d548b37392c6b1458b8a4232da2c4d083147115a6126939e8abb3514a0a455998c612ec2608b788a7700bc99a4501842a027a09ac25b026a2d8227cc5150a362c3a273c02d03050796009952d0bba139c59a8669013e0804345881b0fd20792273c0130a42027c100819689bb4ee44fc40f981f246ca235c38708d512ce33e82d5257a12cc70b8dee8967198433e82d508a24af435e88e0893b1a8c6aa431b94de0c6a247cf230c3e18ac95b447188fe546c23e950b026511762e98d9a83f707ec63844578a4a331a217c52513a1105e016845c87e337149454365a4a2003a1abc69f10810d4e3f0940a866f14744f7432b882e04da0d8c1b11da90c8e15f84e685fb19fc2db40c18182372a088c5250222257a175c45124410b7e381830e813f004c04f4295849e3aa2106c20914fd048e25b8980813f048c04f8b611d5e03c43d1413584be3a34a9c8d83089d027e0918135052a083415186972aa24ee491582df013e2aea151c697125a40ac33e832f0b563acc6e581e3022617ac19192a503061ad456a4295826a55441068123277200fc09a829505460b7e103819685472aac33489f9032e1a8c1038aac826b048c01f820d026a0a8c34b93d105be162c32a89f90d561894333876926962c8216fcef70cce2e6a151c92d205619f41978eb31b960c8c33081371d4e37a209ac20d02460a5401f93d1054604d4334910110922ed209ac03f27a20a8c9e889f9159604d2151cb3d193a2d3214ac68504c319ec1898744841b250409141358d462b6a091c013041a04d4091803f2aa21b646918c3509822a72129c387259508361298135024600fc36c8b3f195a1b647828cf4826b08340918135007e1a1412d8b61049a08c418982952aa20984304884310361dcc94082a3270e35cc092937e8547294c6218e5f18710a5612f8dcb1d1a490c5e042238a4e114c36e8ed304461182106c20d04a75544091420d826a048c12d8b61041a00fc12982618b123a9c9be8a53286630c2106c68504be08341898dcb1d1a095c0dc81d7089e005c62684250306330429d863b0a05083673a81d5087a113a091c20d007e2e845ba85dd0a42048c5cc8a390982073c34788230f3a1572091c20d16ea148401f8ba10bba080c51c812317060d947934253866617dc15f825b16c2266496b833b05d614ba106c013026a0834101884310420ccc2fb82bf27261f42106c013007e3a845b64135841a554409a4197886236844fc4135826a08340cb801f1ece10c45ba86550a4248dc0f2ceb70405065e1068135032e007c1304197826a08340cb801f10860bf440d4197826a083412981e5003e210c411871b10361fa434e9137052a081c1f894ff06f62ee42298e051b2e38bc257811f134e2d54514807b02d6065c78b42959086206c34e896483cb007c0f24253826a094c10642618dd60792129c261003e210c40d869d29fd083601f8135041a2cfc2388b271742081400f91371b4a24ec54e420d826a00fc106801f1086206c94086650d3a195414a825313f24e5c102921505cd083600f8ea115f104d6009803f026a083432a82df1ece10c4195833705464cbc40d4337a5fa2e62195c43115c6270456042df807e04d416f820d1086206c37582fd8d3a4ee4a7f42df807e04d410682df2aa22ac216fc03f026a0834332869d18f21d2c2808ab6841b0b7c421881b25020bf41068af885fb210c40d92810cca1a7463c874b17224c645fb42bd9de247fa09ac13505fa3d9c19582bd0862259440d82a286573d9c2188ad318ca2c0217ec135007e0b7e5d08c031d822c9a15ed2fd16e90a8e34592fd168504d609a803f1086206c34e829504c253fa14ac5891b750986aa889da84a74f44385420d96da3c545ea41e5aaa236ec2908ab0826b07946dd9551026a2ee20f2c03f1086206c9408dbb0baa1b4c7779396825b03dca59410f85be3c2a07cc0511d5501be323859c80db11b40f28300807f00fc363942b00de00fc217806d049e14a4352865f0bea110c9b887a3021e0e644d88e5080db01bc03685c52792004c17e406d80de4f24217865f01f215e4a94806d08ae398207cc03f085e004c096892d0cfa17d4990890328962ba43278b61150e098c187849101f104b603793c9007e10bc009865f0bea4c84481944b0c9e2d845d4891b0529043e2fa932128962a1c06e409d8bfa15dc5ff406f887e00fe217805d20561864a1585f5021e10bc02e86a5007e12bc009865f0d0a275443882950ab204b404e89590a1a01ba087c94100bb043c15f805c827b12f4129409d88a20e4c4e4823480bb0834a28842f00ba00fc257820d285604b428686af0bea) (q (ReplayFast.packedGroup 6 0x15940e18b5522b1058620591a10276466c1df80410aa6055c43d879524761c8c40784c92282027c0868e288277010409d8523067a46740b08403233d0cf609d847b087224c20b0ca4902c2058e3ff8fa482c329246a69057081646840ab816082770cf48ce840b23424a547d283c7252a3e94aac905700b2055c71186f10dee4b7c391835308c604ec085810d02c6445a1a9c40b234201042a9815709890cf621c893108e6484433f80591d021e141d3833d06a510e621c955920ad10e60859117021a45040ab80ff077a0f6475c8fa481ff042c88b810d228206b407f840b2342055c999923b0dee06348ac931f1f4a2d9c711440b8f5e01021f4c33b20ad0bae7d281571c460baa19ec01d23490bae82b890f067a2492020c041026d068e48e887a831329f47d241739c46516c82b404182ae29240b9919b0312467c1af80411052111ca5791a31b62068c6c388471b06291a0d1d1a3233a118c0ab91a1077e10e41759158808305cc0c4919f077a466c1af846302ae26fc82b8041081a0e2c3c487390f1e1be46558e23233a0f747d24189949210942238189099a46820c4ca49084a111c0b98463095e38142059251005a0d6c4df9057233a12bc1de815707d237248ac8439169a468a0b9cde502e60f8c7d28a490d2a467423c91a100b2467c0ab8161104e415a0b9ca490d2a467423c91a100b2055ca28887d0f26467c413905702c2020c7d24163901e45020b0c3c702bb0d8420c91f31c45055e524816122b2055c7d2817302ba06ec0ec817302ae3e940ae91a102c6431c0858efa82e7062482b81571f4a037c030808b02c24564524856d03b205cc0d191990fe60ef41ed83e1233a24748cd835d07564c3498782a50532469c594c61923291fce0b09159149215b4a2881d882af2ec40b0915902ae15948d191a1252a466c59483dd234a467438487910e2237240b790c72a0245c20abc16122b2055c6e490c682af46840b0915902ae48a488b418982c24564524833b1f4a1fcc0ec856d234205740b18189218d1fce19d8fa502c245640dd911702aa1fcc86347af899604da0dfc4952339058652481bf1f4a058488b81530ffe431a0b0c1bf1f4a2ec40df8fa5149246840b087af218d2ca65248086837f01c40e3815f218e2e2408581bf228204cc028818d20ad06fe03881c71652057c8638b89021606fc6824b2980e2071c5c48ba920ae2ca416a818d184e4502594cba920ae01c40e38b8929922ca25d4c071038e057c8638051249e2e225d3c19522b12e960c8914096ab06545aa90c69747128488b4b9b879e46925bfcfa5233a2dd61e491a496cf0f448d24b55831a450408691e8969b06347129140965306348a04aa18922445a524c0f71f4a03f47209194938f0654863486d9f3250e2132cdeb1bd21afa0d2c1a504c920ee00f92fc90272ba406d47a78d92463a3cdc11d0f361dd23bec33514be04945ab46598cb22e8a13ad4bd0d7d03b613a80ed11a11d4628d81251dde073c3d3471b85ca4f643b3858f089f1e3464d4275965234f434f8ba50cb603b4603883b028905a632d870481db03b462b8ba50cb620ec351876302d22ca40768c5729762e920b4c0ed18ae2e9441d8cd1154204949c387670e5a1e740b4816d02ea344c3048cf9225a349c69789c683fb145442441fba5ae2ba40fd8819125a0344524830f038607bc746844f16c103b634180ec82d3066c0cf81c7014a3a3459440ed82263acc12682d51b960cbc3548e59061e2e9407681691d1a0d5459482b51d0609d40fe875106ee49a467c954905cd05a65d28aa1027e372c0b681c7024a0b9c3b3871b0e5a05a4436819b095e33e4286881281db08041028209165234cc7468b6111b203b43be4b439d4e07941454b3f825e2fa259acce119760e04643473796e6081457f47318cce3ebc4b1463f839e448a31bc7310e6e36b22d8c0191ee914be3ac8abe87df01fc8818209157d0616a3d8aa880ff440c592400d8036021403f800f003600b401783eb0b62003429983c107d901fe00d80850d5200bc5a684e500fe2d0c59a407f803602140178b3f169a139435386470c7e14bc03f929d0c6e0fbc2759251001a0c642e485a9057e06141288aec8a5f2cfc00d8085047614ba5a6c6ad0dfa539c1144b43843e388259fc01b010a0fb259acbaf0442306a590c6ad11de0fb24fcc6ab1ba227e2582c48d1c891ede94087b716092c3e100809e961304940e7911e88270ce4209431d86720c72582c2e30c624b12580c01325fd0bc6102917d05e252ea57ac6570cb62d72571cc8d04050846108820f006100d601a807c85bf190432782df29bd19462ae865095b72c340528cb495af3a3419988a295a7327c65385fd19452b2e033809108324c3a55dc4d5010e0214061801702a12ac6582820516f5183630685cc955b007c0cb4aab9a2608845f94a9d802619944fc4a95870e40d410088ff04b62d842fd824d013651c46e6841486af144c1ab4a6f8cb62bf24f7ca1f04a229624edc3b50cfe24ba4e8c201139319a498c8769104a2666009868a82b73d6c4d1815b16fe05847a5415b9346056c7974977a836028a4b7c5f712cb0cec77f808692bf34e40c1832692b34a4c7db493f80c2019c7e7493b9cca0b9a491d54d143d24768ce841f2345246649f8a029207007404c809721e2) (ReplayFast.packedGroup 6 0x17f412c917100861b6c0f080b5031e450205ac035233e00e48ac81bd276638cc270919903660d0c18a92b08167445c02090c702ae029a055c041218e055c3ca923b014f55548cc407da22e467401a919f0082431c0ab8fa5006e2dfc03e8caa807b01048639117006a467c8ce841902ae00f48cd840d20ae0cec7d28847008a21ec03ec7950f3248ec37c80b320b100f68ce803922b22924aac9057007a3e942ff83e31322129201ec035233e055c5ba815c807300f40d58035233e010486381570312466c0228039014e02ac1de83e707b63e948ce80e500fa1bd456540ab8082431c09880a7031202ac8ce80b51e7e211a055c0a7007200d48cf803d083606ac0488495021a445c91d806301560d9a05ac039007a06ac01a919f01c2179c56540ab81ca323a053c039006a467c0c4919b007a106c0d58091031a468201cc0b50082431c0c4919b008a00d48cf8157014e445c0558fa50172038c24a919d108e00e2071cfa5233600f402090c702ae46842aa8465079a298c2428a5e8173010486381892336011401a919f007a106c0ab83bd00fa1bc437b878f0e4621ec8ce83db2342155470f40ab8156465405c9193053e18648d340b98156465402090c7032a09fc82b40ab85324662053c18923360104863803d21ce029c7d2813b20ae03ac02090c7020200d48cf841b02ae0ef41ee80e32339029e91d86f7016a06248cd81570171012e1e883c9037e468201ec035233e010486391a3007a46840258419233a029c0558fa5006e1bfc37892df09420582055c035233e012c20c919d07ba010486380eb0261029e8d08b671f4a4a540b1919a809700f48d0804b16ce3e940d180a6809706d48d39199035200f48d091a3006a467c0488041218e29240258fa5006e03940e282a101fe215a025c1b5234e46648d18041218e2924142829301560a8442b81c100950a4e8d18067233a018c5d1428581d22ca2055d1a3036a469c21b9199035200d48cf80910082431c524938f0dca04ec82b80930092062c055914104d6070406d82ab057246520e2c061038906d60da80a6838b4ab437f41b5836a55648cd41b5a3320a940d4803d234200d48cf8091031b0104863818d1f4a06541f441a3877a03aa0c6c061079a0394956803a831301048639559026100f68d18429007a158452484468263065482b40e181c203946479056807b12348ce8035233e010486383bd092232ac01e9116814f04ec82b403da47a439a01aca49006a282c82b4035807a2ec404d80a7233600f40ab8fa501be00d424691a3021a48ec37b80b9a6da469201acfa5014e466c01e8041218e055c8ce8847006a1bc43c792df10f602e448e90591541038e7ab87150f3221ea053c0a7007b00f482b8a49141500f602090c7174e01048638ba5007a3e940ab91a101c646741e38e230dee1c8c37987110de21e3c1f581892346010486384ff0806466c232835d207e0ebc263838d0842173c39840e387d600f40c491a301c6285c8a040e380820644863403d885a467401e91a10082431c0ab8a490106013c8cd8def117100f68ce91a10082431c0ab83bd01c6466c8d28465007a445c09891a30e121e543918191098e450400f94c882631594914403da33a0d7402090c708ca019c0e3803d0116055c5248e7d1cfe04040c691a3037a068c81f83af0172169482c8131105a215c38687150596464c388873d03be0e343c384c68347119401e87910f2a1c44391838b098a146493c418d9c0248f438441899f4a037c8cf8041218e3e9401b8157149210940c48447077a01f4378878f1bca46848cd8709085a46720c4c4251f4a06242a991a10082431c01b815723360f3423287c083130dac2024039807201f2086c041218e055c24a810c814f0f842168425014e26548ac4173811601048638157149204040da8e150526213c5d34161a1ce445a053d19d084a29240b081731f4a0f9c4f984472346029c1f4417382c2467402090c700e205cc378878f032a415c4eb955909fe466c42381a282e7039402090c7006e46740ab8b7500f90586020804b218d038e1b5804f07c63f1a053c4250aa6292409d91590ada06e44278293014e06dc8cc40a7a342022c04c80a701c6465400291a723321b240e28de52335029e20f8067261e029c98684e10e12100c8cd413b8082271a086cdc3222d03fe02090c7037a07048ac804b83164502020c13b008203fc17b804b222e042c09d919b0816468479e8fa5079a05ca07fc04b222e04ec8cd840b234201042a981570dee1c8c17b8f3d1f4a0f34264813b0096445c02082f7021638a404f404b82ae012c0869141031203fc41982ea81ff29240258161233a0f7407f828520ad062609d919b081646840b1c3cb2349012e09d919b08164684524804b077a0f340c4404b8096450420591a10082154c0ab8a49101e1c5491d873d0dee1314231816302e7055c0b9404b809604ec20585af1c0a04da025c40b234205848ce813b233601042a98157149245640258fa500761bdc39184c508c604da025c04b11d100ee01d86fe82c301040b0813b05ed05860b0919f14920a1482b813b2336102c8d083bf02ae05740b1416194920a1482b83a900820cf488b8161123a15948ac818d2a6e450219ec40b234204ec8cd83bf0082055c79e8fa51c461bc43c787092346))))) (q (q (q (ReplayFast.packedGroup 6 0x3f0a0a0d42b128205040ea85f0828f051c83683c71e51051e1e283d11e410516a888a748277197c9d6413183de4b72086cf67164e08145d0410387de396a025c71d009504061038c0081ff147c4c040f5a4862652071c28b115d03860938125166d037e32f88848197080c0098e3681730d5c10140b59bae080a04cc3730945019605c806516062f8419980cb19ce531c04c8ce50ba62de410482bf0bee02d4a9d91728133019458185f917c2032ca638ce701320ccc53c81eb18e6176403d9405045a3ec427a8964819702640f58065160617dc04c8ce916f231cc0658ce501bb23cc9308e4500b6205a065cbe10bbe51aa05ac355016a02e68db8098816b339c5f09167298e29e40b780b518e6176403d8fb0816b07ac04cc09919d6004c9e48dbb19d9026605a8ce516f202845f08ceb007e080453f85d7013102d667581e5014333ac0508c2f1b9605b416a8eb300ca2c0c7468a79038e2de405a8ced0d2e19f472c8294816b007c9e493ff10850286675801f00ca2c0c18a80a719da028442140a7857e17dc1998819125a19f45748e8d037a07ec2db40a190362de494093eb270d01969e4806519ca081c0508ceb155a0792050cb79014e33b434e93c9236e01f45f0406596f202840f58065014209ac63985d919ce50ac05992992536369a032c0a104d602d433980b300ca2c8205ac0a1236e2f8478a87650e820814a6381eb049231cc03d8a78816746dc2fa865f0c0a15e4a158e4511e2124a050c0a719da4f2467580a1003e36ea050cceb17c20284a15820113922de2050cceb17c2339c0508f1c814f33a45bc80a70d2e339c055c5771c123b12053c0a704d630bc55e869701562f84496867d03c6044c2a4818281570ba413040a796f233a48db8be11e2a1d7c99680a71c264b442a48cda814f19c432e826b185e0cbc34d88731579028640d92810295026634b8ce680fb196c0a24065a4de17d4a15940b0af20e641eb88c30b91012e50d8205146100e61178679205100de12882cf0639001601b814f0096001436e87b51a0900de02580050d061ed41854005809600141748037012a025c0448093013200748348fd32372474c8a680df0536243c01c8619224247640d681050dbd00e601b804b103e01f40028097003a46e414d8fd3012641a406f8095229a02648e9806503d6243c30c8039120643c424a84a110fe47548eb84c1036101f604c801d012e27c4487861921e1012e01b83bd009616841da893f00fa025404b8093013200748348fd32372474c8e7914d01be545c20c930d239206bc6da407d8cbe012c2bc804103da2ae401b80792946122ca05404b8082459c72380cb03da2384883804103da39542c994ad0c39010601b9371264250ac2fa839900fa010449288f5029a07e2020c07d264250ac9b880370082028c17f8e8a8083012c02081eb007e50ac07693210c8e193401b865f0e06028406580cd140618542fe84aa814350ac990864d0c8e197c381807d26e20e64320864f151a1bba03ec037264215f4a15822d124a07ac189404ba6e200fc0f580410d8e340421f93c906f62eb4024c12f0cb10106990857d26e20e442fa942b007e00dc0f58d83080a2a1c0518041232e0df404b8093003a280c4c38e91137a02844a683f5123246ea020d3210c9e110c02087a2808b028c0fb804500923fdc11f9190809309141208f9e808b471c7e582432301010e1998ee0806f4d340f5865f26e24c84a1583d907320f9432686470c8200dc37794f11bb20c4c91180f522f500de9a685f5004a00da020c7d90dc100f6012802b0c9100e670d8cfe806f167c2cc8399020602fc3774035818a0aac58c4005800a00f401a83d5233500d600283bd008600d437982ea806b01048638039234211940218fa5006a467c1af8005006e0ef48d2824322e22924388838b081a4f8482b4039800a0f6c01e400580863e94002919b173600e48d18043007a0114086923b0dee0baa022c005233601048638157234237bc2328a5e807300148cd80431f4a00f402090c702ae123424c91a1090211941e68a5e800b010c7d2803d006a467c02090c7149246942138005222e353482b80df00720f448d0848d2346106c0b98ba48073010486380431f4a055c71186f125be029a002c03d2422109c8d2801d06d2010c7d2803922b206ec250849500961a640228005121d01168cc91a3007a49048d394950d861b242bc80dd194e0794609404397624a5401e83dd0072456401a8041218e010c88b922901d62ef482b93751749010e02090c72342466c2328035233e0d7c022803d07ba00e48ac8a49234a0f2c0759057081a0e2c3c492df1c0226448d1403d807a00e48ac80430ada15942b591a3009200d48cf8041218e53246ee8bbd228213a418040498072456402185650ada223a021c03922b200f40dd8a4903b100f603e803d222e00d48cf919d015632ac059870d276638cc2708043234613a48a0803922b206e41de8183002e48fa021d19d006a467c01e80b30e1a4ecc71984e100fa00e48ac8a49037a010c42b80492282060c7928017005a0cbc32140498072456402090c70322415c02482311e19010e8ce8035233e0d8420c9117007a02ac1d980b30e1a4ecc1fe85771c661c4c0a38cab077a01f402090c70202019c0488a491cfa39fc8d386010b5a) (q (ReplayFast.packedGroup 6 0x289a01ac5850bbe00d45144087946e199c101857503ca004c8fd89630402206c3fd8087147240ac2fd85ed049a3acc512894704b62842043ca3712c6206c3fd82030aea004c33391fb0402021c2fe87cf0bd9021e51b8665016a2842039c1eb146d00d6518809b065e00d451b81e5013e381c8158201049a17ec48f8202806b026c51891b71f6e288c2fd8035009601cc0438383144e1b5c6ad8a3280e73edc2fd91b7144628ac1c3807302b500d605780351455026e3528a3101be051c100804b066600d45158157144e0e0c9958b610a1a4c5404d8a33082a23b47a64157806a28ac338928a828f055c06f8a31144e0e0c0a38a2b073a00d410a918a828f28c451383830b221f9c3a480df028e288c7079315146500d6338803502b71a5c519415783d6037a0a3c8190622236c358837081bf28c451b81e5013e029c10a40af866602bc703902b236e080c12685fb146e1774587891e815f288c0f28a370ce202bc04383832516289a057c5df2542136c51340879f6e17ec039860b146501ce22e89f5226500d62b983330a3a0e1c23387e70ee21d2401a8a250d8a17ec039845d144501ce7038569040500d63518d68802b197c2fa80150d962ef4199843d29ad005676b801480531df40b340158052021c00a81948053021c00a843f02ae058c0c781370516037c0a3803507f2062422285f50cbe154c01481c902b202bc6438073079243dc842849521dd02be0d683f5035d01ce20d8061012232ec68b8b8d190e2cd4670853107e601cc3a687d505960b32014c28b026e37e485890af22b60ccc05780e315ee210427492f70051051e0a389a302ca4dd485884e92111037e0ab828b026e058c0c78091006a10fc00a80871e5e3d140e481cd0836037c7a1815b028e4dd42748f2c81bf04dc1458f3907f211142fa865f0ace456c06f8e85136202bc0d28f3b1e6e038c79a829d04de22a43ae41638bea30140ab8035002a021c0b18195026e0a2c7a041638bea30140ab8015010e058c0ca8137051642b20b1c015087e055c0c480350bea30142f181630346021c32f815f02b205940d88c8716c6065409b8c7b21e6222c2b38e85183d06c61e48195026e43cc87584952101068e6fc8a6b154a29d45448a3715520f3c1e8840f0f5a1eac3dc875312ae303454080ed05fa0b4a0b1c1890bea30140ab843f010e523c0b19163034629ac1e783c9239615348e641a382be056486f832b2239058e00a81628313021c2fa8c05031245a401a8ff3088a055c74680af20de05140af816521ea1ebc8f34189806a00540d1808702ae063c0d881891e8d06c67c4811f03161c849ba8f788347055c0c78035002a021c0d1811f02be1c848b693752272049490141a3810e068c85980150311068e0ab818f006a0fb4222843f02ca068c2938567026e43e20d1c5f50cbe0e9c7428333015e06940d181af80f631b20d1c1a3035b01ec65141a39c9a0fd46148b14831f38b45524189832a04da0abc0871d1a055a0b1c92d0625055e4a0803f0fc2055c0b18c09087e00d40098015010e06240d181ad0ade30cc286818e835b487400984af1359068e04381958a4e36720c4c15702c6302421f803f0402005416980131a9206240c7cdbb1505062600986891132206c94093190b11058e0ab801505a617d42bc805d281600fc21f929682af10fc01a801307da00fc2fa865f02c615e4a05805d294604cc0ab4163887e17d401f81311d6600d404387e102c617d41b6803f269e004c1f6865f1a9e4a64478818715921a0c329859508021df484e4163807e1f844be415792fa511a0a3ca8919c212e4643405da9a2166201ac43f0e6a4a549b8402785aa3aa200ac541002a009c02e852b0312004c69f80870a7e00d41ef883f087e00fc94c83bb0a8617d422280db0562197c2af8e8528aa096479280af0ac2055ca0c818f028e058c650418f99ae245459741638aee051c5b28ec515e5051e47c84b7028e074c56d415795c230840a3907080bb3b5c2a080151a7e10fc32f85f5289a009c01a855f1d0a3c9422280af0a7e062429580ed109618742b0825d02ae058c2bb805d0bda1ff440092690f16063c72685d92375063e6fc93870df6047c10087371bba4dc4768852e82c7335468b8c5b165a05d42ec881480bb15dc02e8c2b1c9a2b7c2ec80a520dd01761288aff0b462c5201ac53f0a8617d42bc867f0712183c01a861c804f14fc2fa865f0abe058a00ad44d1dae150421f80bf012e0c8c0498015004e084c02e89bd130e280c4728edf115906260c485fb0bea187400a8027031e2434a15418f9dae150400a8027031e243401f418f93ee283c2fe8a02831334fc0c4418d8af2502c02d821303da52520c4c5fb07bd05ce10185fd1759058e199827482c32f945be8f15160d057659f8b4082af307c6518af116c605062bb8ec4810f05041a585f50d7a10fc21e8445010e197c12c81d5069a3a1430e81570dc2036c158890e82af08c42fa88f1061a07b4a5685370cdd021e04385f50ada37f20a5c57b0b39021e043834d0281021e0a5803f010d052e1a581418cbe17d4365843d0ad609d2043c43f03ae021ca1580ed03aa17d432f8941028210f42b2856b1d0a01e406f94d7176e3f0c72c814b18be2b4c7b68ed900f655720a5d1c1230e08fc7ea4141887e075c04381410562) (ReplayFast.packedGroup 6 0x2f1a0d6c01f1085041e0d68107036a2f1c3588501193106d60838c9718ce06b45758c1305d206d464c84d9226e18140528c95042a17f411088bb20a64a4c8244107835a2bac5ae8c6715ea00cc64585190d561da40838c13006646dc54e8c98835b06b460c86a9182617dc0d78bc70cda2bd40da8c990cba363428681bf18ea18244aa8c81191614b44958d76837f2d740d78bc7035a30640da8c99025e17dc3548d8d0a1a0b1c0199234836b304c00988431036325c5ae8c1d18cd06be8db8c97035e32620d8cc55030506be6098665003e1a2c40d86552abe319a0d6cb5d03620b2460981af0df61d7c3b581ad236e2f1c336833905ea087c27a821514ca1f1c15f812502cd06b60d881af0df61d7c99681ad06222bec7c18137217506b66098bc72a32093412d8aeb035a325a0d7c1af182646dc5e383390402096c12688370eea49a40d9ceef14c906c618a8c1319320b4400f8b0f293906be45d8aea835b1e6c60941a582fe05ee2218eaf0f9a23fca0285f9002e10ac15f83331d1a05ec12b88c4832b004c4214123a792048c03240cb80ba0474468809b823a032c04d8b90819704745cb801f00ba0afc2fb833311a6032c22187cd002e23fc911843b07da2364746817b04ae5484157931a8197032c5c981950bf640ac5cc85fd0405065602e8333145e04745cb80cb1726199c00f8b5b09861a2440d87fb0cbe17dc0ca9451100e3a320cac6a704062e145b581898aee24a208eca2f03d60174199811d09ea25ba08ec1eb16b601ec0f58b5b00ba04745c985d90bee46dc7d08b3a823b07ac5ad805d0bee1b543028311095e00d403d93152792019408e80dd172104762ef83d280bb06245c9805d0197032c5cb867322c101760c48b9301962e5c02e80b3a62a019202ecb3b040606245c9805d156e051c12880cb172e18140f58b5b032a2e6408e87750f4252245c8940b285602cc41a945509d506560c48697172501760c48b93032a2e44a05837b01962e5c2fa857900ba234ca1586a90c0a12bc33982030d3e19746a788f1253213b42378449279239c4032419583122e4c1018ab716d602942c280cb172e18142578207042a06545ad86d700ca00d40938b8a832b0e0c2ef905110a2462a0c4c195034a17d40658b9716b617640c441a5832a2d6c2ec820317221d2c9dc93b4832b032c0f58b96831321940328137006a23bc09381b48197080c34f801301962e4c33384dc81971a5c5cc869d27722a7204dcb6b172e007c101809b20561a5c2fd8b9301960dec1c38065013e080448f8d31049a0fd475984611709026e1018575172e026c5cc40cb972e199c06541798cbe47b20adcd89128d051e0a38179031231240ca8c4302b6541c032415b82f2062462481951886502c2bc814702b6118c55c89450fad06560ad8bb316961774106418983d6051a0bcc15b1696051c62281eb0311056e0a3815b03d631220adc15b003e05e49e481ae82b7007c62286670d16206c3f4817900ca06541008c25007e056a0cac01f0d16206c940817900ca4bec5a541799696051c46d8c4902f2065462181a5003e258c4218c450d2e312a0cac14711b6312400f8b4b2a0e1b1c62282010cce24ea0bccf131695051e0a381ad1891051e0a38195036231140bc942a8363305c2ec81b114a206542fa8147182e01ec47781791f3906c65a581bf040206cc0d841bf8bea06520d9c195182e49842ec8c448363051c032812f032a305c0d881b314a223bc0dac07b1e8d06ce0ca85f9040a2b620d8c147026d06b60a393c900ca4c0c00989811695051e5a588651892305c2f081ad028e311433386891036311c60e8c24828f21946248c170bc206b4347881b25022d2c4328c49032a15e401f8201028e1a0460b85e105c20b144d48c37035f1a5c6dd8c4a828f21946248c170bc206b40ca8bb30cd21a2440d9281028d06b60d68557189106b660b84c314a1069640d82090b95068e1c185df04124aac6304195982e310c61283831696177c10485910fe21da478982e6831331242eb8bb311a23b0456c4179a792019410081eb0f96305c2578a5109ea2d2c09492f506f6502c528807b188a17645288065169604a409b8f4682c70ccc15f87a482b72acc6214157a50231820a3cb4b02034c64100803e81bf3bcc1e18eea8173004c07640b599a60eb2057c10115a1021e2ba880c806b01cc0578a31010e00d451b40af815e02d40398697146628dc3338015145e28a428c8ef6816b02d4057c01510ca055a039c0df147228a405c814700e602bc5194147802a055a05cc0df147202e40a38a2681bf28e405c8a3901be219451b40df8d0a080c51b8a2701be021c5188015145e195400988fd133a206a0a3ca37010e28c400a8a2b145e1a740a341579456080c34f8a2f03d6289c0a3c3371451037e04384bd1462005451740b983d628dc32a80871462005406f85592a0e25245148a33017228b206fc1eb146e021c51885f501be28ac22884cd29c605e44a48a29002628b471e820307ea479a06fc1eb146e021c5188015145e199434e8517016b004c51b40739462021c51b8073262a28aa039ca31010e28dc3028a2909a628c434e8a2f00e60cdc5134073810e01ca057ca31010e28dc0f58a27145614746cc40878d0a021c51982030aea1a5c51c809b961e2c0201ac03503d6))) (q (ReplayFast.packedGroup 6 0x365c3578a350d06018c013894a809f011c01884510cc2013c11280630d52252a027c047008638841d0805516c1011e1998031001225f4021868308a219842fb80470906365c3578e03107a086400d887d28a2358c0c18dcb1cb9011e004804310ca00c4027854b008d013e341866106de380a023c33308a21ab435783ed0906013c04140098bee010c0188683066611443308009008e006400d8051236630441bb85830b82011c00c833300a23044004868301b1018e2de88fe808f032401880471c06010c228866101f2018c2c185b511fd018e0048031008e380c06483330cc216040318ee481f30024341804706660366228866100c612a2064c031008e002419986830cc20734031c4770d7d011e00483330106032417484e30a66101c023806301b20d6c9b7834507ee1fac082870d0db607740ef84e5271a13aa06cc6a701b21a9c341845106ca12b206cd233001d0326021868308a211e425483690741002600480a980b2083a026c0c901f100260a78333009a002446b801900a2372c8d9404d8a4a38142488f6f1d11010e0188683066619842fc82d71c0615f42bd8231009a0a3c06c814d05fe259c05480512366010c0138525136102a601882d71c0601342fc8333051e03640a682350af6259c6bd823105fe053c2be86831b2e009c8d980a903b23a3206cc03108a20b5c09d8e03009a0ccc2fc857d0d060364187404d80620b5c7018595009a15ec228813b05b2365c0898eaf0421044e3418113023621c216cc04d00620b5c7018333126621d423b88d8809b00c416b8e0308a204ec34183330cc2377c1ca84cd1c5e01344a482d9126651744b081bd05be0d5216cc9491bbe00c416b8e030afa114409d85f90d060ccc06c802701f10b5e00786a70bf24bba107c20f026508662c18b11019300642cd40319d1a00c46bd864f263a17dc15f831480630b6416b8eaf0062032418b897c81930ccc16b82d5019217dc69a8e2b0432358a18ac2d705aa192c341833308a2198446e8d351cb90326757864b06660b6416a864f0bf208d42ce87f504620d3c69a80c8810703ac77f8082861b0e3c4e240fd87c21a0c0a680fc841f083c0a6868301fa3c7c107d50b0cbe053416c868317ae44ac43a842d001e2eaa07ec3d5225503462a48ac512e500a602680bf005217d414280fd01e2034410780f70d2e19f4352865f0c3a17ec990864d0089083e352805b2532353c11a839e81a319f4352865f0666010c46c820f2a4216543e882d501a100a657486970052075e1158e47063d00a602680bf03ae0a1407e80f70bea19f4352865f061a24b4187849b09220534883859f11f215ec4028def00510c36327910683af1a5c6c1804d0a9a0eec2bd9106819338ac1464025803a137c4ea8024817f02fc6c18447009b25ac7578e19008100f635592350ed20b24173820515bd0016341865f076a013440f8579287a00f40eb800509160bec17f80c916e2129434b935c861715cc2e98df085fb1a7403e42dd89fa546c9ce847e846f08dc99242bd857a4cda14ec2dd05390bd6233862d03f50bae104820515f103860708a3e85bb0c5c09b83bb298a11441b1429d853a04da168c1cf17b90b3e1c3871a859b0ccc99542cb8a1a11f49e442b98cb64c12155c4050e750a9634f81b285430b5448d429f824a2d8a14ec451125d08ce8848f8102aa42a20c8c6ab101a1da444340938406004c75b4025812a024c8a89071004a064487c4025a3aa009489282ff126608ca012c09320e2025c8de809522a2009417487eb0e1a4c5c14f90f923b6506414e8e110ec2463214fc09522a2024c0c8907084c30984525429b8ae616aa130c29f04ea133c526829b028e098452d84d5041a1a7419b429f8f9609d214dced704e909861308941028d098652b86930a3609d413091b7006a28ec343807d286e294c5098b4707e205fa14ad4070809098613a829b052a294c1f8820d04c2176452a4261852a294c14d82750ce644c40a386972856296c100826114ad0a6e01a8275052a294c52687cb130612bc2ec8a55281650ac1bd86e8852b09d42ef898284eb0a54529827514b6296452b8257002a051a14aca59002654b401a427594b200d413a955114a50a166c19197102509d652c8035050a00fc100881d24d209d41708a3b0c4a0a4e00f868a84eb19a413a4285850a28ec01a8a5913a200fa142c285049e293a142ca59002a051c28786a10caa1c1213fc381041909d640e899884d715cc63082090ba63bd2130c03504c2146c424426184ae1a7c52c8a4b1306219419b8a4c84af004c34f866512a1092610482e70846113c3b3420d94d2092401991b7147a21941068a5e82ff00540bf424994d6004c019824914da004434b801514ce298c33389508493004c421881b0caa557c52e422d84162122106c545006900f600b803c83f7147423541f98a421e7a0fbc513081d0786330895480770f3401d40fb81f626420ebc5810dd9074e16e8f24839b116c6a1411b9e4a046a0e4c51f1d79071655389d4837f0ef450a404d809a50c20dac1250a361042006c6a7001a53720d9c65513f106be08381af036628f400a8bc5024a0b9c3b3879d0f9612bc31f41b3802a08140bf8ac2835f28f400a8bc5179e2f341898231024a2b0c1028938820f3d840838caf00661d8c5ae81af0366) (q (ReplayFast.packedGroup 6 0x2a9401a828b005e4f2434f865b10be00d4145802f27922a0432c8a7515020dec1c39371153500be048809b031e00bc50f814501660a2c09b87ed01c6031406380b101de4c9c00c90d7217e098c13690d0816700bc50f809b031e29d4552869f006a196c29a82f6805f026c0c78a89012202cc2fb85270cc20784742914304c205d41fb8e27067610240178d52816702cc00a8a9a81672a0453a8aa527ee00d204dc035002a2a6c1048015153600d453a8aa504a62a0411185391edd0246100803501661fc43b4809101661fc43b481130136080401a86a9051607841418eb326322912089c201006a4f9c059c01515362a941008e3506f629d481a82f71501026e00a821481231bec130408f8ba62782046cb73014a2afa045c01500510226059808b0112004c047808d2712241a047c0b30026024404581e5022606b40478a0681230224059809103ca241c334808b1331024604580b3035a023410488e7011f1a5c048408d8166022c0d6801f011227b434b809a8113023c00a808b01661a140448f1d10f2541c04686511c75022622180890f45023e00a808b01663c7443c8697011e25b48f589d8811f02cc332808e82370bec5b7409b8d16199c43c409192c621e2047c9990165023605981950117206c048809b0e9e022c047808d0c12046c46a88a5040a09e208dc7fb0e9e022c0478d6d1aca229a046c7fb0e52046c6b6808d0116080c6ca899a8237023404588d51b2a264a04dc81b0ede1fec059811b0136079208dc08d011e26bc4f2897923ea18b4763409b8166004c04d82010ff61dcc3f48d6d0126046c4e18dcb114e31542c68b948137027c0594091813600540d280b30bea06640488131007d024605980130122023c8dd41999bb60c0a093ceb304fa02646b841018cbe372c2fa832f0d5209a4746409b90361dbc394808d0122022c080809b0bea00540a388b703320ccc05389431b7e249ca928126833302cc01f88930e9e022c047820104f1026e40d8101002a206c3b992a701361ca4046808b0a3606740e78034832f00540d241279b2a2482080c773011a023c08088b1064222da080c773254e4a04059810111d5046e10192a7126d044e75b8dff1ad9041632b86aa81fb24d49ea845f0a0902ce0598ed7016604140938a01016635b440188010ef6046c45580fd022624f44d086a903c1046e6b688030eae046a093c7550a42261208dc08b011e3592089c08d01161cb46ca88e2820b00544f340fda54e238a059c0b301fa041444180b301fa04144dd88e30236044c4d0411b825212d46de411381fa02cc08289bb11c6022c3308113141a008c3a88b091226030449e4113811a02440938dbe820b1f2c089811b020a133c4314105823604142878091011a065c2788dbf0a561f2c26786750d3626920cbc08d024f1f4c39781b482371f2c2578dbd0236049c01a411b8f9612bc0978dbc8227022c4668869236e1d4447d40fd8166274c4d587cb095e133c08e806510de04a46de40b39afe03f4089886f022602cc197851b0eaa549401a88630a361f2c257808d011604bc6ca872b0f7211b426a827f10b9044e8db87cb095e0234045811308c64f2408d84d5039e049c0cc872b24d21ee492384690c620b8c45e83811181046e046808b023a2b3448041138f96044c8db87cb099e022c463875111ed044e2678064820b1f2c26788c681670234048808b011e041408e89d9028e273495387770ef21e0c39685f31b2a02cc43c41058116041445b91b711d61d4442a4105811646dc08288e7122e1d4444441058a3646dc046808f294e023404588b1006a4ee43e181cf0ef21cb40ce40fd91c6274c28d8d7f141a1a74046808b0cb6041445586ab0e1e2e74397878b1342067c07e8a70820b35fc506869d020a18244d04105811a022c5ce40fd86f60244688898481f3130401a40d990760792064c6971a4902ee10381e5003e4bf49dc8196813334d475240838cb64e9a011c02300c70024189806280f3190c273832880c70ccc33d84510cc21d146fd85f7057e228c73a404d809a015600488d080a34e8c148404d899a1f2a023cd1f0c4e2a62018c5f7057e2b5a004c4510d0600c40218009008e133402686470f8e26e2026c0090cc200c40218047009a1a0c2288880809b4af44e286af00ae380c3ed84cd08a2235c05e40478cc211443418031008600240238865009a152c027c4f507d9013629d8b10808f0024021868306661144330804703e6013402780171af64e549c186b9004e061c15f88dd1d1a34d4823404f88a2198402380430d0620bc004404d88a2011c018866100c5011e00480430d06114432386af008e0134306804f2a4e120a026c00908a21abc021804d2a4e547c241404d8012114435780470086013401786470d5a1aa434183330b9a02ec8d68d4b051a120c3f2800e809b11440268da7009f1a9c3238683018e096403c860d05fe0dd2026c6af0c8e1a0c22884831b4e549c3064047876e0ee46d340098012011c2668451009a11f4a8d820e809b002402384cd008600c4341833308a2198435c86af0a4e149423d8e03009a12cc16d804f0b060734a4f8098809f133422880bd293e278a023c4cd008600c4341833308a21984a3f830d138a0c2435c86af072e03f414785c30431002601884510cc20024023804f0906) (ReplayFast.packedGroup 6 0x3e404580290d4a197c33d802f01021e8c22182c315ba016c05140538bea167c70c805301861e8a029c5f50b3e38642cb8641025a353c37780530cbe193409e89b5022603e400a837d08861fdc459412d8bd61b12089c5f50cf64a54352865f0b3e165c32688c881f317d47cc8697150d03de3778598808b17d42cc80150c0604b2014c67b022617d41cd801508a200a401780810d2e1e8c161861d0bf603dc352865f01f20112089c5f50d4a197c33d8451022616ec2cf413d80ae03e2089c01502261844017802901021e8c22187f708a2120c6f784cf002a00bc01480810f460b0c1898e6a822717d406692c10a7a40ac04085f51b0613cc15940f98d4a4892066c61317e10326013881b003e19543858dbb0d42033a013c01f0d1e210c01380c9019a10fc54140cd8012069401340c99282009e00f868f0526199c3118621019a24b481586970052093c29585fb0226009c06484c101f20a4c3338625003e1a3c3428d57153e2a5c00494691439032606487e3197d044e1498667003e1a3c42184bd09862a3a066c01f0d1e210c066813d041a130464940cd835a007c34784af0526199c42180cd1a52130455140cd88a2278c1da80bd0226053c4cb80cd109a15420d6c01f0d1e210c2ae41a5802a14020cec2ad0da23a340dc81998be223fa0cac66103e6204410b848083274e544b341838366187c3159322805f19ec1978d91157a35fc5fd854f03062b3c0174117820e05340f2820d022e042c01680170efa17a4267829e81130224966418f811238fa0bfc0891c2905f604482ec82f70224987415799aa2bfc1288c2a828325f46bd820e8227089c54840bf865e23c4192406d8e4a0e0c34640398d823b5c05386970bbe1f2c25780bf0cee1614432803927920e1403687bb0ee2127c75b91ff162502fe76b80230d4a0ccc294932a80731f2c06780a70d4a29dc4c587a300f6031401c8311125a1a5c24883048073033c5bb865d014e1a945ef815719be39ec305848d090e00e42e340a7819e029c05f8011022607ac6868b8d0bee2c541058cbb1a2e05045c685f7162a082c68b86b928fe500495e414197a23382089c0cf014e02fc008843b03d626f4686869701da10fc66981130c3a110c2fd85eb171a082404787e70fe21d243b4845d0df605045f94145aa723a92089c0ed27d20ad408980ed171a08242e9808f0fe21d0c3b482470df62aac0a0cc3f0cfa078c4964113937a11541858b1482131c1c3b8808e8203184c15d861c817f04040bd80150212179405f80808213110c7cb87a28203197c6438b590d2e19c47db8c830bf605fc6428ae7028230541978abd03a61a6a053c685004e042408988d10202029a089c027007e2d6401386971906199c32f820113922f0c06080ee8213004c089809f0b1608042f288cf054a26da013c113002605140f2867d15d21a5c0be8333057e029c01385f7021105f605d84f9156a1a1c58941458026027c100858b170e342c0d94113802a10fc00840ef80261a2c40d92810df630f460e8c2281c706c46e540d9832609e2002c0051a36038c26a8c88819f001468d80e303d63222002cb8f019e2c5c00280d91a1d00160718c8901de004c0a28ce3195203bc0098a7f17ea038c644817d05ce12bc3b488250d16199c1a380051a2903be0678205162d033e00980cf1a1e03bc671890502250516097890505ce0ec473240ef81c6013464440cf8412033c53f8ce300122fd2071c0ef01c6346c2f0868f10361fa40a28d0f171e082475b8d18828b038c68d85e101de1a3c40d9281028a063c1009319171d063e071803f1a3505160718d1b007e038c68d80ef04022a2c5c781451a2a199c09293a8828b2fd42bc80e31a361784077868f10364a0401f8201171e1bec620814506ee338a0a2c0e31a36178407780ff171d038e0c785f5077a2e3c0c78145236e2fd416387cb11e60dec26784d319c64f24071418f9a1e0514067931519c505160c7814482af08842ec815704121cfa0c7ca8b00f634542ec83bd0bea23bc0c782e91f41063e8db8bf4830b04a43db40ef8aae346c25b85e1097a338c684897d05ee2e3c08f837b01de07949598009162d051668780cf10ca338a089c0151a1103be00a8d0e81c72a2ca4b9456819f2e3c23180cf19ee038a067c463019d038e0f58c89070a177c12481291515033e6718b8f025e33dc68d81e5003e123a059c0b304e209cc74a40b39ca609bc72b409b8516007c5a140918406082469b4079a532353c155406388523b22017d2b10306005c03c400394ea00bc5498aa5006a196c04d8a9b0aea000c55480631512063c0c285190d3e20ac6f392050f9209343118dbf028605b418c8f1b04e9018e0178a93154a026c54d8a750a32024434f80350a4a114c3049481143d000e04880630a4a2b541f5800280c7063c001caa501362a6c2ba802f152629d428c809100c6248c0a293bf00060e0c2668a6a8007026c04880631246287c2288aa5153615d40178a9314ea146401a80cf277e09344f7837b065e2af49298def000611f204dc0910136018c048809b0c122a2401a8aa514ea00bc549865b155206141ab92051f6603b431892691bda50aa04dc02f152629d428c8aa50d3e00d450f865b0e0a49a404d824d13de3acc78a8a44813700d453a8aa50d3e196c10281a68123)))) (q (q (ReplayFast.packedGroup 6 0x197c33083d51011016e02d865f0cc214ec1d240df804a1adc1a8407180e2040c06f410587a20f34775410382060d046c2410387820f246c040bb803e0c4a018c79902f9009605d863d020618d4183834f020a053c01886b50c72197433087d70b920ee424a84a10ade00941be4105820602ec018863d26f5040e05d821f05d20ad432f865d0cc2040c1a782ff020a3b747248e0d0352041c00180350292009c97688210e661d04123824b041226344828a7a820f1ad435b86b302b2054c6c98a4304c9041605d810305fe0d3c32f865d003e000c15f821507de38c46fb815902a635ac5218dc6820702ec766801f057e197c32e8215020502ee32f82bf042a197405d8ecd1cb6004c1f740bb8cba0c4a02fc65f0cc21b3c05d8a1880970fbc6e340318062197c15f82150cba186428080ed07de393c73685a71ce500ce02c880880630afc0188e550552197c330822f045600640158139006635ac6bc804b05fe0d3c6b08fbb1acd00ce15f805f003e00ca02fc2bf0cbe19741f780031cb6371c0af8155069e0bfc6f940338cbe3b3473682ff069e1c84025403182ee0a02008c05f1dae017c0c1805f0f96133c008877d04120b9c3b493c900660412008c05f0f96133c065801100be4f2436a805f0f962d5c2c2820d095e1df409b81cf073a01b43df90a921d209141a790d4802305e4083812d002231dc9e48b5f00660ae4634401180be003408480110bfa067408b810717c60934018410980be060c08b82030066174c4ef401180be060c0088b650cb6045c0198108833b05e4083819d155e045c019830a833b017c3e584cf00be003402f81170066041c10a82090ba60a6c5728607066a430a0bcc00d00bd045e08b899f0023017c0068010822f045c02f851f10ca2d5a08bc05f022e00340838179011e08243f887691e220b9a0bcc05f001a3d440834117822e143402f865d198213ba08bc179022e2ccc02f84fb0a3e1ac45ab411780be0034083921f0fe21da410394bb05ce3c4428681170bde017a0bcc05f02f2060e006810682f3143408b805f243e09ac3f3876b082617bc5a241178d76017c35686b92656045c5778179022e060c02f803317963b5c268807c82f3045c101412d90ca017a08bc19d0d761ae4356805f022e05e49958aed03062f245af8f1524d2017c3e5865b006604b438241798d761ae4356805f0ba605e208bc05f033a1b543e586b90d5a00341668107042a1d1c08b81ad09a6017a0d6c05f001a041c1068865073a1df409b90bd213e073c530411780be003435c86ad059a0854a30834f01461b441a7805f001a1ae435682cd042a518405181070e8e060c3e581170b6204dc11484d91a69045e1a78117214642e208bc6b90d5a017c1668701069e083408b8637024a2aba08bc05f001a060c08b419d8306017c35c86ad001a0b34083819d042a1d1c10681ad28c23e740d790c302aa445408bc117043906be303805e835b1ae435682cd001a08543e586bb0cba0d5435d86b90d5a227430b91891baa464424887a6833b017c0068107002232e45e78bbf15e5060e8db805e82f34e04083412d80be25c426c88ca80bf017c0968013006605e408381e5004e206c0c18203033a45145ab419d989e009a0c1c05f02f255440834179802a04b6465805f02f21954019812d2716009a096c05f002600cc4fe812c82f3017c32a803303ca009c40e870500be554427d412d820204b202fc18300be372c0b68b6302f2321c9ba820d024a067464881cf0e4e14ac296892d194d06760c1805f1d6609346518dcb16c60b544b4801512820674083937b04122b4c2a5891e80bf2d8c5e682c7035e06b408381790412328c4a9805e835f2bc45e68179190e00cc5b18c6d0a2601f20d6cbcd032e2d8c5788179190e0054648850f006601f20c1c1ad15e2065c0838b6302f2321c6368513030506b660f8b6302f2321c0d680151922143c0ba8297194506b65b18179190e041c10581fc82f32d8c0d78bcd035a0054648851b02f2196c0198763058e4d2c57841af835a0054648851b0cb605e45788205035e212460f41af82f22bc40198eb30ff231b20d6c17915e2041c01982ef18f6114c29294810a4231b20bcc17916c5060e60f8209109105e66518197020e31b43048c7b113e01a454a812f0fde1fc43c68769278105164298202826b12dc4e740fb8caa1c2c0c18b48805f250407d8023005d03ee07d95390cf600bc6bf87450a5205e40a2813481f74b440f580fa8333049406541018332065c08041a58d4241e207fc4b701fd06660298100828b06c4a6541018a023a3428085f702020ccc63f9197033104ee2d98ea5028a198a06ecb0f14fd01e629284532532353c03c8db9085d00368db81eb001a17d40cb80530f962c1409d81a501ae03720d2c00d002a483209dc00d0f9617d40cb8b0500a6151c06ec0150bea111c6e794a8801b07ac2fa91b70f96065c0d68897002a037409d84cf016e1a4432f800d06da06944d8413b95920ee42448da70275069625694c9034903763e581eb236e17d426780dd032e014c2fa861d0856005443e8614835b006c94c94e329c106962948d5f26f2142a028c1f1235a00640568050827b12f42588ce0825b06bc5994113a792030a07cc01f0305030e10589c0810348d43188a0880a7014c08985f5112e) (q (ReplayFast.packedGroup 6 0x345a02fc005025e2fcc48887650ece1dc43c682f51975016e21f80598bbe0042025c38713f607ea01dc039006600c40f28cdd0a3e04bc9b58905096e05246814039806200e401981e517da004c06e4039806600c40028bf31a1a00e468688df0076334c68b8c6124d21a7c382403b801631843af932d057e17dc19985272a9633040678c3f12ba546201cc00517e60b1c58a820b00724c643b28771007600445a994831a2d00e60028b1517e6334c10593190eca1dc401c86c1014e00ee2ef95331a2d00ce01880330016001400a8cd3032e2c542fa8bf3007614a47428d5100f900ee0cb8b15005200e66cf807c806700c408080cf013e08044e480150b162faca2784c1148100c60028b8d03ca2e1c46f8b39002a032c08080cf0d3a2da45a7881d209a00d2002c7cb09a607ac00887cb095e133c002811d17d60194163874d070a00c2002c7cb099e4f240f58011095e00140198b770602073c0068b87070a01ec3df403383d6004401d87ca800b001436087cb099e07ac00884af00e629dc52082c70e9a0e1402c40058f96133c9e48005007200cc0258059801a2a12025c7cb000a00e4025800d170d012e3e584cf03d6004401dc4af06020b4438b9281030a3bb45ef40338f96001401c8031801a340a012c38710190076a05942b032e511a005c059001600740b7803a803b00c400583e7003a079c780802500663aec1208e688067079c00ec661026e1acc01286b700660a4400e865f0cba012a019c33b001500c600e800b004a197c35b865d0cc21acc27a80eb05220a2c018804a803b002c019801d00b60f9c780405b81be197405d401d8016518400e40338066002c68e84af001618d431d92ba8067002c00e816f01e617ec01286b70d6614ac0de8857051200cc8f8856500bd00ce01286b70d66002c00e816f01e606f442b82890cc200cc02d83ff0165016e0808a2109762c32019c05b001600740198dc91bc100ce00580330039016e005801d02de03cc0de88570a56018402d80338ac60f9c01940618bf6079c8f8405b804a1adc35982890cc204040f38ebb1cd23a8c1368a21161a04a4560403b804a1adc1aa401d802600ec00e852b020217ec41f866112e900ee35a86b70d6600c40098264803b002c31a863b003a0f9c95d40318cc204da00ec01d006100ce32e866109bd00c63308011026a002c4d3865f0cba198426f8f010136378200ec00b0d6a2ec42b7400b8c7a00cc0188635003a002c35a865d0c7600ec28484f709220c3c18980de8077009435b800b1bc600c40128443003a197c3d18e9b014500ce0058033012a00c4221843f00c60334422403380660254018800b004a1acc30e8443055e018a019c00b038200ec31c8635003a172435a865f0c7a1adc32e863b00b217ec192805b1b0a35bc0308067001614ac01286b70d6635ac144803280cf315439d832c80b700ec31c8635003a1724012865d00b63ad47618e7900c316a405c405b803a08e41228e8e80b30094359861c803b0094359861d0062110c005863d0562007404b81f500c62b1a00ec00b056217ec29580250d6e1acc083828900b200741bf835480b339b4019c65f0cba0fbc0808032807701646c9803b01d1016601286b30c3a01647618243047a395c8a48e7880b30094359861d048a018201dc0250d6600c430e82b107aa0f6c8728443001610cc21a8e92806720fc0864031806200ec01940318062004401983d100b100ce018803302a63582019c011006212bc09f80331b0204146c94033806212bc32f86350cc218ec0f384a900663572018c0311b16019c00881030cbe19840188831004a35d46b582411b2500c6012865f0cc200ec02d80671d7600c47734067891a002a02dc011079e002c01d848d1e0100ee00880710076009475a823f00b6398a01dc01107920094761823f00b639b2018c369249a00ea005c00b0cbe19841ce80308077091411f8e6c8063002c033803100220f3c1e180250d6600ec30e8ef300c308e411f8e8f229239b201dc0251d8500c60128eb1048a3baa005c0df00ce0094005803b004a0f841ed843f08860ef48b280311d623ad4756835d083e0eac986806101ca489c71c4061836e01840128db502723a5417f941a8063018407380d3083e09147758edd10f606dc14c803081a70914779400b8c6a18ec25186350c76129c0128067001600ee75f82451e0d002e033803b087e110c00592271c91002e03380250d661874221801d048a38e4005812d1cf100ee1ea80250076555c1228eb08077009401d8ebb048a3c0201dc55502ca00ec37b871f0211019e31a863b00ce129c033916507b60094359861d1b26034c2df80e9825a35ba069cd930cbe19742a540679b1e00946ba865d0cc21acc0a98d8b092a3614033841f02aa137c1de844308760f8430e8d931b02007443d87991afa0a640db817d01d2359c0dd85f101a60ac400981171add055632f8661087e00441ce81038206364a0a9c0251aea1adc32e86610d66079c6ae810b28b638a46ac82911ad609cc4c481bf029310fc0084139804a06dc0c7817b053239e2084c1ab1319041e012865f0d6e1acc0f68108820b0f2c1e78d8a816700940598daf1b4609b46d540598d6a1adc3598011020a041c02c81e704c904b6012823d047635d208bc5a901d9042646e8214820f) (ReplayFast.packedGroup 6 0x4cbc3558143105635dc3b68769067e1f2498c84411b7e113420e808902fe077417c4047805e1b340098c0b007e080c6e5816d000604946fc8b1b0335010ea219234807f004c01f82031b6633f4017801f2886065c01082b919a900fe304802f80262cb40178c5b040600c4010820b007e010c00287b1002600bc62d8b2d040600c4010820b0df61d9c3c687650ee233f43ad804b19a9010e0098203165a00c4010820b005e316c37d87690cb6007ca218e66807f004c6db88488063004c0178c5b0026080c0018125002a36dc743402f802600bc6958015002600841018b2d005e34ac66a80a50292004c0d183830bbe302c9eb946e805f004c596802f1d66093410180130cb6007ca218205034e3352017c2030026302c00985531b6e007c596944300f9007e00f8027832e014a00fc01301220084101801f18b61bec3b28771011e1a5c076401f8026080c34b802f01da3a3413582a31815007635482d500c9004e00e8013003e010c013801f007e004c42686a7003a007c6a792990325009e002801d004e206c32a81a4803b004c00e804d003e004c00e803f072a018437089c5072a441c02b888c8027007c0098579008e17d400e942f10da207a009c10100fe011c0188c5d2792004c502407f803e065c030c01f0bea00fc02fc131017d00b60158017005a1f12023c01f00624f240808197004e206c32a803f024e31743854031802a007e28080130202011c00f805f19ea018421f803080c3007c00880ff174100c600f8d2300c201fc25e803080ff007c0098d230db230d2030c01f0f65017e004804d00bd011e00f806100fe024c678801f1a3e004c30480050a5a011a049c061003e01fc231814480ff01840a4801f00260ef402f820301fe002467840618666018404985f7016a027c10080131086206c00f88b501f5018604985f70026210c40e801f0662027405a850d013e0014100807f01f20182049c01f04ae004c421881b0caa557c65e407f887e017a00fc1e5019e079404f80c9066617dc2c2801f016a01fa00fc0271036080400f87e91d6e024c65884310d0a1ea405040938402007c013881b01a60e1c3f48eb70126172c0948a7281a71fa475b8cef0405033e00480c98b0a140205dc503000901fe08080c90bb655443cb404987020042011c4571b2d00865cf802118a2000c092938724d2196c0118d3b0d3a2d3c66540218042008c024402180062e7c09280050a2a4e6c0118d3b0d3a0084415943719961f246008dcb001234dc0b6942719e500865cf8003164a332c0108c011dde1d9415b80bb056a01fc13d40bb80062e7c0928b25065e332c05280050a2a00846008eef0ece1cb474c81a080430cbc6e582d50d062dbc01040239a6e27a43718c51173e35fc002851502ea36442a08297164a008c29480a6809301246168d211a761a745cf8003024a50dc58d8c0116561042024c0490a4602ec265845308e102ee69d8049173e02ec291869d1046135ca1b811105ba51f2024c43f19e6147c0348049173d033632d882a81831a745ec40bb824a2a6a005c00b021d02e60058c3a80eb002c03a40b580161b2a059c00b04a9029e00589ca813b002c660409b8016528a04bc00b136102560058e8480f3002c725407380162242038c00b03e5019e00586be80cb002c329406394de50dc880405d84062e7ca6093db25cd00a61048ab0803b017c014801d00be065c00980290202004400a81350caa3024344881b00ba032c4ce820280bb04d4009810118121a24091929110421e0440d92810026040432a816100c601745718b8280c726745f3405d90421e0440d9281002604041108c6b21da3c543358ca48053017c03185f5112e00a42bc8013008a0fb4629402980be17d40318029007e019409880131812005400894b3056a02fc03c8c5d0b162c8c25e814700ba36ec58f82f11a59019616194a880c7065c02fc05f03ca040436c8013013e080453f85d50365017e00881e5167a017c2f08501001604040f28ba11086207419985f70d960014030c6551f662db202fc1011742032c34e86690c65016e1c9839b0a2100ee25f801080730dec1c18b53002100ce1c28010800b017c01d8005007200cc013881b250204040678665013e080417080ef058a0cbc75981ef1a9e257a01dc0050076016c6e580390066027c5ca81b9002a038a01dc03b00bf00e40198101000a2ee4064405b80b6001401c8033004e0404067869d1036451400480a080b7154c01c8033020200142c580c8807700e40198101019e199458780ee807346dc00240338066065c6868b8d041200e461f803b000604949c387650ee2016c030403b971a00e461f82c91aa202d4001403980662e34002800b1b9605b40cb8cc11d1a3434001850d038e0824092897b05cd00ce0058b8d000a2c5401980ed00723acc0608d17049a033c45f82050ffa000c9348cce807300cc0768b1511be001461f80391a1a022c00a80cf19a6027468b4039806603b458a8b8d04163d3a019cb15171a00140ff8c3f00660054686820b0df61d943af82b7265a345c128954101b22122019cc3f171a334c019822d1a1900ce61f942b04022122018c04d002100160198031000a00e401d8bf31a1a3384163805f1a0e018c16380a70d3a07a2031c13d070a1d3202fc00519c2016c02f40619d6e))) (q (ReplayFast.packedGroup 6 0x32409092388097149c02580770196073c8a94061801200ee080803a80bb1a84387872d0416029402e811f00ee2252025c0db0d421434025405d833e05d46e580b480770074004801301b61a84293850d007600bc067804b94de03cc08f80768077004c01d8dcb016a051c00181cf024a01849359238807705d481188490119007600e803b015247e201dc01d01520bdc02e81c5000600ec00580e9006200240098451009653fca4087dd0c7e032a025c031023e00bc743804a80bb017400e403b803a00ec05482f68077007401d805d81524af201dd39b08a2017406580030076020202ec00b001200c49cd805d0122023c34e80030076020a02ec00b0062004c228820b28e604a200ec00908a225f4a3b947f0906004c9cd80031e320dec005807b0062017400e85710102082c2c787f10ee21da491c926302210206018800b0196010c060852b0a5a05c405d405d8062004c005939b01d20204045804329fe073c06087dd13ba14ac05d83eb00b9022e00580e90115020600980cb028e082c1649147003d01eea3b845109060dec004800b011e1a7401780130412047203bc37b138a009a039c3f5020d014e135807e808f020431492f08073196c02389b2800b007c0028dcb02da1a7c0188123002a004c08080391c6a29bc03d403980621fbc3f8872d0ed2067c173808c800b0014046869f0062048c06e80fd02da067c39782d300624c44355400581ba048c0018039062600c419780d1017e014c00281c700e60d62029c0310006202c07e40058256014c03b816d0009018643b8061034100e600a801301a602bc1298039280503f606880fd000904ae01f80a501a504a60718704807300e404e4061809602940304127825e010a05cc06d024a02e2091d2151dae0392090c125019104460928042821f03c498a810e800300c40008a6f01190146018805081e30dec0888013001655640788055042a047434e8da501120294047411d8062195c38380f30efe03240fc802e81e7195c0c84051805e03cc028411780b2004a088c10f0bea50ac2bc802111e23794007886a821f2194088810f01d9044643280ed072a174c00940c38192033c044869d01850076341801c80f7032400a8013007203aa008c07b0021043e2ec8010821b0f3c008410989c2154207dc4e10811039e27092b081bf13840c340058a0e001206ec5390009036e292800481a3148c00240cd88b2001205fc6a7000902e62c2831a81573bb4064408ba902004a018c0e701ba316428a8004804f0e0c008400b90ce002c8db8d7f000a1a84433800b0cfa1a5c4a080ed003e009c009939b0062022c05581470096143c13b80cd0c621d4c05f818928764812055c0270026022c34b8f5101d9022e6bf80051282032c287803110ce03ec005867d004e007c00992e707ea02fa018c0310116465c433800b004e004c00f869701da35fc0028ae91282265c00880090155022e19982868063219c005808b10ce002c8db80b9006102fe0678061017e032205cc86700160b041998c7f050900c60098d7f0d2e250400f810101be4ed400985d301d9002e01887cb099e002a053cf31047a42d2005c0310016028e5d887ca801702e4018800d0d2e256400589410a52029c10a80a281731b8442c400b806207ac018800b0ce21a5c352935501720342005c6710d4a002c14a40b9817240ca05fc20b0df61d943c1815a808f0b241638046815701a42e880be80631a5c07680db019201840698021019e3c543b28771243e004c055803081b7009c06d80f18042040206dc0130d2e03b44bf80130d2e03b42b9894101b6032c05a85190ba6127206dc01318c21bec0234051805e50dc01f402387d60fd40028587004500862fb833300423abc15f88ff270a10f422282af01b607547528050817f263c3f7878b0f1a07dc06c946d017d008602a8197004201a400982bf0bee007c2ba88ff02c652cc2fd824d01e217b47d68b60804323fc0108333057e17dc21d84431d1a228c028825f02760972010c5f7088623fc3078eaf057e10fc19980511d4a076c913837f0c8a0c9a009c01300410176009805c820f004c0ab408d80260232082c01302b9000e0098002807b004c01e40af802602ba081c01302e503b600980ec8203004c1f740ff80262bda07dc013298103e600986d281e7004c37540ef80261d62075c013214d01a6009806881d3004c7be40e780263d72072c0130515038e009944281bf004c66940dd80264f4a06cc0131965034e0098bda819f004c57f40c980262dca05fc013198502d60098b508143004c5a0409f80262e0204ec01317d1024e0098b0a8123004c58e408f80262cc2044c01319b101fe0098c0e80cb004c6804061802630aa025c01315bd011e0098bba8087004c5d6403f80262b42017c013157d007e009802f0406007c62d803f000a010c092800280871b3488f401f8026080c00f8d2b0086047c4be875a803f004c101865b003e510c01f8df90e1e1e740238d41000a14b4021818b0ab5011e0098203007e37e402382c7003e510c02592348087004c101803f1bf2011c163801f0085012e0098203023e1d6c4be80130406007ca21865b007e37e40928121025635040238d2b2676012c93c40539dde04944bd404b80260b1c00f8d410cda196c002944313fe34ac99d81cb03a2) (q (ReplayFast.packedGroup 6 0x2e4001800100120afc0518137002623fc00a8167000e00148d491c304723f8a004c003001a003c004800b00220124175400b8006002410a8001026e1f2c0058007021a2ec4798400b842a000409b800f1cde430c0918ea70226256a004c00300160854000813706221f2c0078017003620d41d180092186038475382bd12b5002600180190016000409b8311000e002412286fd2171006e0008137217a001c8c54019800204dc79880071f39005e001800b0622003c3e584af2202242400840158006002c1888e428027000c15f800b01460c444bb825a8023003c0008028801f000c006803503d6004400987cb001e00048db8abb002a2dec1ce8b6d00923f8a00ac003006a07ac0088001000a01b47f1401380061f2c26980cb006a07ac257800100b2003475381cf0c7e000c3ef8719006a1f2c0f584af002205aa007c0030f96134c0f582f3000600d43e584d30196000409b81eb001e1c8400281cf000e3cbc0868232800b000c0f580010009003e0518002801702dc0014009846e029a003c00300b200347534005800600341ce4003800203940058021000e00249e493110e1e0014396808d019606840e78002800b002c0108007000a00249e493110079002621f801500420854080812300d20e7409b90bc800f03a4002c009002a004c0058019000e196c000832f02460014350800f01a6036404480ab058e112c336875f0dce15d400f400f802a004c000800f012600fc22583870391003e350801300620004105800f0c5e0b1c012809c801f004c10581230062000416782e501fe1d943b382b70e5a09ec0d082b5038e0c4c1ac400980021aa40038019065e002400580310046003c1d3801f01c6004c0808a6f17a2005a007c001000e00640048031004e006c003800f004e1ae4018865b003a0cbc44b804102620c92013c00b01c5003e0008031000e002c00c80090046151434e808f001e505c10280468047024c17e8064803b040457e401b80fa03ba004c031020a002c03f869d02d249a400440198d521a0c16a832f1b963acc6a3811b061e05340a7821b019a001403c805c801300241734017825e0362007c12700c9001e0008031000e17ec0078017031a50aa00bc00b002604040758016801f002c08180ec800f00c400093110016010c34e882b0ea60cbc017801f000e03b41858e0b002617d444b40078062002c000809f000e17d402f942a800f007c0098101002e2f8c019824d076a3acc1bc8f70800321940078001022e001a00bc01f01c6021a003c865000201540058013001e00c400380270185001e01880131e4e007a000c5f5003625f4007800108a2538c0038def26e2502c8838483004619042be80c701ae2b24a5989eb0c36054400b890c800f17d40078865003625f400e8003000e043c47780f50e41001e0168865003a11d42fa800f0016006c4be800108a2125c0a8802b022a00dc9908647032e01ac00c887d021e098c8528097000d00de23780f1009d00b600d897d001e514200ec01b001e2194000801d1bb9008e005887d1b9e185444d401d8bea0074a158fe9062654ec492401d8b2a0114001802106261af41538d4f1eb2054200dc865003600843f0401b8036003c9b884790301006e00d86bb000239dc08580f700361aec1cd859e8037006c0008e7702160e6c774401b8bea006c00e80668037003c000845108f611dc00d88a10c8215e414e401b8036042c23d86b90002015c2cb8e770ddd006e23b800f10ea11ec35c8596801f21940008451009a1334005801b10c20e546ef885b10721b1c2fa95070596047c35e85710af6080402b813101da038c3218039001d006e00584cd08a2006c05e89e30386008c4be8ddd01b610ec084402380361144266800113b5006e432800b01da00040268013020200c400d80530d3a1334079894f00c5006e08080130ae6002c02185d30b890066047869d00a1003e00f80a1005e010c05a8103006d0026102803e800300040068001003200241ca83930036554c01180bf01f6003a011c0010bea0e4c341845100b6259c74e802b029a3a5a00dc141001300042fa845100121a0c000801900360bdc001859d029615f42bc80ed005a036c02e8061007627146f78085004500ee00c8001026611dc3638416805b000422880090d06006400d859d0af203b42be864f003a0bdc00f800310b6120c0428133001602541d3814d005a02cc1a4834b00220c3c0eb94ad018a02b41fd80f9011e17f47c5401d8d5a01ba00dcd4f042604cc03886af090500660008019003a377a00cc001007600041cd940b01da00246bd801900ba006c0018451270613d43de80db1bde0184011c0db0016099c07d857f004600440254023803e04840cc8023255d012e00f8f3500e63d0201dc39b26e1007602b86c680032194000802b0032114400e86af001202c4341807100f2036c75980df0075000600e800927361abc3418451009608049a78195042e12bc001800901b61a84293850d0e1e00043ce863f0331012e00e800901b6149c228804b00c31abc341805d1216037c61380e71bea046404d830f01aa16e403a405d9d660a8404c826280970074004939b0026018438088512a2637bc25780030012036c35085270a1a1c3c3ce804b0c7e0242025c0db0d4214343829269000601dc02e804a80ef) (ReplayFast.packedGroup 0 0x303d6000c00081370012003447f80a3057e004c00a81671d4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40645 : (runProg 6 (evenMask 217) (s40645,get4 s40645 0) p40645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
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
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h54 h64 h76 h78 h84 h90 h95 h96 h102 h104 h107 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have good : Claims4 f s40645 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3808,Z6888,(R u1 Z4 1)⟩,⟨Z864,(R Z4715 u117 117),Z864,Z864⟩,⟨Z1897,Z5497,Z1897,Z1897⟩,⟨Z2838,(R Z6196 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R Z189 u76 76),(R Z4042 u76 76),Z7047,(R Z189 u76 76)⟩,⟨Z1108,(R Z4866 u76 76),Z1108,Z1108⟩,⟨Z2186,Z5681,Z2186,Z2186⟩,⟨(R u121 Z3059 121),(R Z6412 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4343,Z7181,(R u1 Z389 1)⟩,⟨Z1376,(R Z5267 u102 102),Z1376,Z1376⟩,⟨Z2339,Z5788,Z2339,Z2339⟩,⟨Z3385,(R Z6694 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4540 u102 102) u117 117),Z7521,(R Z646 u78 78)⟩,⟨Z1723,(R Z5380 u90 90),Z1723,Z1723⟩,⟨(R u121 Z2548 121),Z5998,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3610,Z6785,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R Z6915 u116 116),(R u65 Z26 65)⟩,⟨(R u20 Z926 20),(R Z4783 u76 76),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1996 7),Z5531,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2939 57),(R Z6260 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u14 Z262 14),Z4226,Z7069,(R u14 Z262 14)⟩,⟨(R u7 Z1146 7),(R Z4896 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2233 107),Z5701,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6472,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u14 Z446 14),Z4383,(R (R Z7255 u28 28) u116 116),(R u14 Z446 14)⟩,⟨(R Z1472 u30 30),Z5298,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5841,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3445,Z6724,Z3445,Z3445⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),Z4583,(R Z7593 u28 28),(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1761 u102 102),(R Z5407 u90 90),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2613,Z6044,Z2613,Z2613⟩,⟨Z3663,Z6806,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,Z6938,(R u1 Z42 1)⟩,⟨(R u20 Z983 20),(R Z4805 u76 76),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 Z2074 104),Z5565,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u121 Z2955 121),Z6324,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4271 u90 90) u102 102),Z7091,(R u71 Z319 71)⟩,⟨(R u120 Z1224 120),(R Z5207 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2261,(R (R Z5734 u102 102) u117 117),Z2261,Z2261⟩,⟨Z3211,Z6524,Z3211,Z3211⟩⟩,⟨⟨Z496,Z4418,(R Z7322 u28 28),Z496⟩,⟨(R Z1574 u32 32),(R Z5325 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u107 Z2433 107),(R Z5871 u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3512,Z6742,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z746 71),Z4646,(R Z7696 u28 28),(R u71 Z746 71)⟩,⟨Z1821,Z5444,Z1821,Z1821⟩,⟨Z2659,Z6104,Z2659,Z2659⟩,⟨Z3725,Z6826,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4010 u76 76),Z6978,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1054,(R Z4841 u76 76),Z1054,Z1054⟩,⟨(R u121 Z2128 121),(R Z5653 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6372,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4306 u90 90),(R Z7133 u28 28),(R u7 Z336 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5234,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2295,Z5766,Z2295,Z2295⟩,⟨Z3323,(R Z6600 u95 95),Z3323,Z3323⟩⟩,⟨⟨Z559,Z4496,(R Z7442 u116 116),Z559⟩,⟨(R u1 Z1672 1),(R (R Z5359 u90 90) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2485 104),Z5962,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3564,Z6763,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z819 1),(R Z4677 u117 117),(R Z7813 u116 116),(R u1 Z819 1)⟩,⟨(R u104 Z1855 104),Z5466,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u20 Z2686 20),Z6154,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3762,Z6859,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R Z6892 u95 95),(R u1 Z14 1)⟩,⟨(R u20 Z879 20),(R Z4720 u117 117),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1922 u102 102) u117 117),Z5502,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R Z2850 u56 56),Z6220,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z194,(R Z4047 u76 76),Z7053,Z194⟩,⟨Z1124,(R Z4881 u76 76),Z1124,Z1124⟩,⟨(R u107 Z2217 107),Z5686,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R Z3092 u64 64),Z6428,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4350,Z7194,(R u1 Z405 1)⟩,⟨(R Z1390 u95 95),(R Z5273 u117 117),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2346,Z5822,Z2346,Z2346⟩,⟨Z3413,(R Z6704 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z651,(R Z4552 u102 102),(R (R Z7537 u95 95) u116 116),Z651⟩,⟨Z1731,(R Z5392 u90 90),Z1731,Z1731⟩,⟨(R Z2581 u54 54),Z6008,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3632,(R Z6791 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,Z6921,(R u65 Z30 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4788 u76 76) u90 90) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R (R Z5538 u102 102) u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2943 57),Z6280,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z285,Z4245,Z7074,Z285⟩,⟨(R u71 Z1161 71),(R Z4903 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2239 107),(R Z5709 u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6488 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z456,Z4392,Z7294,Z456⟩,⟨(R Z1497 u95 95),Z5305,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R Z2396 u78 78) u102 102),Z5846,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3452,(R Z6729 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z713 7),Z4622,(R Z7610 u116 116),(R u7 Z713 7)⟩,⟨Z1765,(R (R Z5413 u90 90) u117 117),Z1765,Z1765⟩,⟨Z2623,Z6052,Z2623,Z2623⟩,⟨Z3670,Z6810,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3984 u76 76),Z6946,(R u65 Z62 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z4814 u76 76),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2083,Z5570,Z2083,Z2083⟩,⟨(R u121 Z2959 121),(R Z6342 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4276 u90 90),Z7103,(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z5214,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2267 u43 43),(R (R Z5739 u102 102) u117 117),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3231,(R (R Z6536 u28 28) u95 95),Z3231,Z3231⟩⟩,⟨⟨(R Z518 u43 43),(R Z4471 u102 102),(R Z7354 u28 28),(R Z518 u43 43)⟩,⟨(R u96 Z1643 96),(R Z5332 u90 90),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u107 Z2439 107),Z5890,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3522,Z6748,Z3522,Z3522⟩⟩,⟨⟨(R u14 Z759 14),Z4655,(R (R (R Z7739 u28 28) u95 95) u116 116),(R u14 Z759 14)⟩,⟨Z1828,Z5449,Z1828,Z1828⟩,⟨(R Z2663 u116 116),Z6116,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3733,(R Z6837 u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4019 u76 76),(R (R Z6999 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z4845 u76 76) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2159,(R Z5658 u102 102),Z2159,Z2159⟩,⟨(R u57 Z3022 57),Z6386,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4313,(R Z7150 u116 116),(R u7 Z342 7)⟩,⟨Z1341,Z5251,Z1341,Z1341⟩,⟨Z2310,(R Z5770 u117 117),Z2310,Z2310⟩,⟨Z3328,Z6620,Z3328,Z3328⟩⟩,⟨⟨(R Z569 u28 28),Z4508,(R Z7477 u116 116),(R Z569 u28 28)⟩,⟨(R u65 Z1689 65),(R (R Z5365 u90 90) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2493,Z5972,Z2493,Z2493⟩,⟨Z3570,Z6767,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z828 1),Z4688,(R Z7849 u116 116),(R u1 Z828 1)⟩,⟨(R Z1868 u116 116),Z5471,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2738,(R Z6162 u116 116),Z2738,Z2738⟩,⟨Z3776,Z6865,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,Z6897,(R u1 Z18 1)⟩,⟨Z909,(R (R Z4768 u76 76) u90 90),Z909,Z909⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5521 u102 102),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u120 Z2859 120),Z6232,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4197,(R Z7058 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R (R Z4885 u76 76) u117 117),Z1128,Z1128⟩,⟨(R u107 Z2222 107),Z5691,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3107,(R Z6444 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z422 65),Z4362,Z7203,(R u65 Z422 65)⟩,⟨(R u96 Z1427 96),Z5287,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u62 Z2354 62),(R Z5828 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3427,Z6714,Z3427,Z3427⟩⟩,⟨⟨(R u14 Z657 14),Z4566,(R Z7566 u116 116),(R u14 Z657 14)⟩,⟨Z1741,(R Z5397 u90 90),Z1741,Z1741⟩,⟨(R Z2586 u54 54),Z6020,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3644,Z6795,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3876,Z6925,(R u65 Z34 65)⟩,⟨Z969,(R (R Z4793 u76 76) u90 90),Z969,Z969⟩,⟨(R u71 Z2019 71),Z5545,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2947 57),Z6294,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4255 u90 90),Z7079,(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1174 71),(R (R Z5197 u90 90) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,(R (R Z5713 u102 102) u117 117),Z2253,Z2253⟩,⟨(R u126 Z3199 126),Z6502,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z464,Z4404,Z7299,Z464⟩,⟨(R u126 Z1535 126),Z5312,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2423 u43 43),(R Z5853 u117 117),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3469,Z6734,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),Z4630,(R Z7632 u116 116),(R u7 Z720 7)⟩,⟨(R Z1790 u43 43),Z5423,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2634,Z6060,Z2634,Z2634⟩,⟨Z3677,(R Z6816 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3992 u76 76),(R Z6957 u116 116),(R u65 Z66 65)⟩,⟨Z1032,(R Z4819 u76 76),Z1032,Z1032⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5575,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2963 121),Z6352,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4286 u90 90),Z7112,(R u71 Z328 71)⟩,⟨(R u57 Z1253 57),Z5220,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2273 107),(R Z5745 u102 102),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3258 u128 128),(R Z6568 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z540 u76 76),Z4475,(R Z7393 u116 116),(R Z540 u76 76)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5338 u90 90),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2451,(R Z5918 u95 95),Z2451,Z2451⟩,⟨Z3530,(R Z6754 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u14 Z773 14),Z4666,(R Z7753 u28 28),(R u14 Z773 14)⟩,⟨Z1838,(R Z5454 u102 102),Z1838,Z1838⟩,⟨Z2669,Z6126,Z2669,Z2669⟩,⟨Z3739,(R Z6844 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R Z4024 u76 76),(R Z7032 u116 116),Z141⟩,⟨Z1082,(R (R Z4853 u76 76) u102 102),Z1082,Z1082⟩,⟨Z2167,Z5664,Z2167,Z2167⟩,⟨(R u121 Z3045 121),(R Z6396 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4324,(R Z7156 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1359,Z5256,Z1359,Z1359⟩,⟨Z2319,(R Z5775 u117 117),Z2319,Z2319⟩,⟨Z3351,Z6644,Z3351,Z3351⟩⟩,⟨⟨(R u14 Z605 14),(R Z4524 u102 102),(R Z7491 u28 28),(R u14 Z605 14)⟩,⟨(R u65 Z1698 65),(R (R (R Z5369 u90 90) u102 102) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z5980,Z2507,Z2507⟩,⟨Z3589,Z6772,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R Z4696 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1876,(R Z5484 u117 117),Z1876,Z1876⟩,⟨(R Z2744 u54 54),Z6172,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3783,Z6871,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z6901,(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4777 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z5526,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6245,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4208,Z7062,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4890 u76 76) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2226 107),Z5696,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6456 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4374,Z7227,(R u65 Z430 65)⟩,⟨Z1461,Z5292,Z1461,Z1461⟩,⟨(R u62 Z2362 62),(R Z5834 u117 117),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3434,Z6718,Z3434,Z3434⟩⟩,⟨⟨(R u14 Z674 14),Z4571,(R (R Z7588 u28 28) u95 95),(R u14 Z674 14)⟩,⟨Z1754,(R Z5402 u90 90),Z1754,Z1754⟩,⟨(R Z2608 u116 116),Z6030,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3651,Z6800,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3880,Z6932,(R u1 Z38 1)⟩,⟨(R u20 Z976 20),(R (R Z4798 u76 76) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u104 Z2061 104),Z5560,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2951 121),Z6306,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4260 u90 90),Z7084,(R u7 Z315 7)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5202 u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2257,(R Z5726 u102 102),Z2257,Z2257⟩,⟨(R u126 Z3207 126),Z6512,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4408 u117 117),(R Z7305 u116 116),(R (R Z490 u76 76) u90 90)⟩,⟨Z1566,(R Z5319 u90 90),Z1566,Z1566⟩,⟨(R u107 Z2428 107),(R Z5859 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3501,(R Z6738 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z733 71),Z4642,(R (R Z7650 u28 28) u116 116),(R u71 Z733 71)⟩,⟨(R u107 Z1808 107),(R Z5427 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2655,Z6080,Z2655,Z2655⟩,⟨Z3710,(R Z6820 u95 95),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4002 u76 76),Z6964,(R u65 Z70 65)⟩,⟨Z1046,(R Z4824 u76 76),Z1046,Z1046⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5580,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6360,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4295 u90 90),Z7124,(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5228,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2280,(R Z5752 u102 102),Z2280,Z2280⟩,⟨Z3317,(R Z6588 u95 95),Z3317,Z3317⟩⟩,⟨⟨Z551,Z4488,(R Z7413 u28 28),Z551⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5355 u90 90),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R Z2477 u64 64),Z5954,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3546,Z6758,Z3546,Z3546⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4671,(R (R Z7768 u28 28) u116 116),(R (R Z806 u76 76) u78 78)⟩,⟨Z1848,(R (R Z5460 u102 102) u117 117),Z1848,Z1848⟩,⟨(R u20 Z2676 20),(R Z6136 u95 95),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3756,(R Z6853 u95 95),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4031 u76 76),Z7041,(R u20 Z160 20)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4861 u76 76),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2177,(R Z5668 u117 117),Z2177,Z2177⟩,⟨(R u121 Z3055 121),Z6406,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4332,(R Z7168 u116 116),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R Z5262 u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2328,Z5781,Z2328,Z2328⟩,⟨Z3359,Z6660,Z3359,Z3359⟩⟩,⟨⟨Z625,(R Z4531 u102 102),(R Z7510 u116 116),Z625⟩,⟨(R u65 Z1704 65),(R Z5375 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z5990 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3595,(R Z6777 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u65 Z853 65),Z4706,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1888,Z5489,Z1888,Z1888⟩,⟨(R u126 Z2816 126),Z6180,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3801,Z6884,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,Z6889,(R u1 Z7 1)⟩,⟨(R u20 Z866 20),(R Z4716 u117 117),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z1919 u102 102),Z5498,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2839,(R Z6200 u95 95),Z2839,Z2839⟩⟩,⟨⟨(R Z190 u84 84),(R Z4043 u76 76),Z7049,(R Z190 u84 84)⟩,⟨Z1109,(R Z4867 u76 76),Z1109,Z1109⟩,⟨Z2187,Z5682,Z2187,Z2187⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6416 u95 95),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4344,Z7184,(R u1 Z392 1)⟩,⟨Z1381,Z5270,Z1381,Z1381⟩,⟨Z2342,Z5817,Z2342,Z2342⟩,⟨Z3386,(R Z6696 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z647 u78 78),(R Z4546 u102 102),(R Z7527 u28 28),(R Z647 u78 78)⟩,⟨Z1724,(R Z5381 u90 90),Z1724,Z1724⟩,⟨(R Z2556 u117 117),Z6000,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3611,Z6786,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,Z6918,(R u65 Z27 65)⟩,⟨Z943,(R (R Z4784 u76 76) u90 90),Z943,Z943⟩,⟨(R u7 Z1997 7),(R Z5534 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2940 57),Z6264,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u14 Z265 14),Z4228,Z7070,(R u14 Z265 14)⟩,⟨(R u7 Z1148 7),(R Z4897 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2236 107),(R Z5703 u117 117),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6478,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u14 Z447 14),Z4384,(R Z7262 u95 95),(R u14 Z447 14)⟩,⟨Z1490,(R Z5299 u117 117),Z1490,Z1490⟩,⟨(R u126 Z2377 126),Z5842,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z6725,Z3446,Z3446⟩⟩,⟨⟨Z705,Z4584,(R Z7594 u28 28),Z705⟩,⟨Z1762,(R (R Z5408 u90 90) u117 117),Z1762,Z1762⟩,⟨Z2618,Z6046,Z2618,Z2618⟩,⟨Z3665,Z6807,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,Z6939,(R u1 Z43 1)⟩,⟨(R u20 Z986 20),(R (R Z4809 u76 76) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5566,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u121 Z2956 121),Z6328,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4272 u90 90) u102 102),(R Z7093 u116 116),(R u71 Z320 71)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z5210,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2262,(R Z5736 u102 102),Z2262,Z2262⟩,⟨Z3228,(R Z6526 u116 116),Z3228,Z3228⟩⟩,⟨⟨Z499,Z4419,(R Z7333 u28 28),Z499⟩,⟨(R Z1577 u32 32),(R Z5326 u90 90),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u107 Z2434 107),Z5874,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3515,Z6744,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z749 71),Z4648,(R Z7710 u116 116),(R u71 Z749 71)⟩,⟨Z1822,Z5446,Z1822,Z1822⟩,⟨(R Z2660 u116 116),Z6108,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3727,(R Z6829 u28 28),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4011 u76 76),(R Z6980 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R Z4842 u76 76),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2136,(R Z5655 u102 102),Z2136,Z2136⟩,⟨Z3018,Z6374,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R Z4307 u90 90),(R (R Z7135 u28 28) u116 116),(R u7 Z337 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5247 u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2299,Z5767,Z2299,Z2299⟩,⟨Z3325,Z6602,Z3325,Z3325⟩⟩,⟨⟨Z561,(R Z4499 u117 117),(R Z7447 u28 28),Z561⟩,⟨(R u1 Z1674 1),(R Z5361 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2487,Z5964,Z2487,Z2487⟩,⟨Z3566,Z6764,Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),(R Z4678 u117 117),Z7822,(R u1 Z823 1)⟩,⟨(R u104 Z1857 104),Z5467,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2731,Z6156,Z2731,Z2731⟩,⟨Z3763,(R Z6861 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,Z6893,(R u1 Z15 1)⟩,⟨Z882,Z4730,Z882,Z882⟩,⟨(R Z1923 u117 117),(R Z5504 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2856 120),Z6224,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4048 u76 76),Z7054,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z4882 u76 76),Z1125,Z1125⟩,⟨(R u107 Z2219 107),Z5687,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6436,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4352,Z7195,(R u65 Z415 65)⟩,⟨Z1391,Z5275,Z1391,Z1391⟩,⟨Z2347,(R Z5824 u117 117),Z2347,Z2347⟩,⟨Z3422,Z6708,Z3422,Z3422⟩⟩,⟨⟨(R u14 Z653 14),Z4560,(R Z7544 u116 116),(R u14 Z653 14)⟩,⟨Z1734,(R (R Z5393 u90 90) u117 117),Z1734,Z1734⟩,⟨(R Z2582 u54 54),Z6014,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3633,Z6792,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R Z6922 u28 28),(R u65 Z31 65)⟩,⟨(R Z966 u84 84),(R (R Z4789 u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5540 u102 102),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2944 57),Z6284,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4247,Z7075,(R Z294 u78 78)⟩,⟨(R u71 Z1165 71),(R Z5193 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2240 107),(R Z5710 u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),Z6492,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨(R u14 Z457 14),Z4394,Z7295,(R u14 Z457 14)⟩,⟨Z1498,Z5306,Z1498,Z1498⟩,⟨Z2401,(R Z5848 u117 117),Z2401,Z2401⟩,⟨Z3454,Z6731,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),Z4623,Z7612,(R u7 Z714 7)⟩,⟨(R Z1787 u43 43),(R (R Z5414 u90 90) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2629,Z6054,Z2629,Z2629⟩,⟨Z3671,Z6811,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3986 u76 76) u90 90),Z6947,(R u65 Z63 65)⟩,⟨(R (R u20 Z995 20) u28 28),(R (R Z4815 u76 76) u102 102),(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u57 Z2089 57),Z5571,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),(R Z6344 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4282 u90 90),(R Z7105 u116 116),(R u71 Z325 71)⟩,⟨(R u57 Z1244 57),Z5216,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2269 107),(R Z5741 u102 102),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3232 u64 64),(R Z6556 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4472 u102 102),(R Z7356 u28 28),(R Z519 u43 43)⟩,⟨(R u96 Z1644 96),(R Z5333 u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u107 Z2440 107),Z5898,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3524,Z6749,Z3524,Z3524⟩⟩,⟨⟨(R u14 Z762 14),(R Z4658 u117 117),(R Z7742 u28 28),(R u14 Z762 14)⟩,⟨Z1832,(R Z5450 u117 117),Z1832,Z1832⟩,⟨(R Z2664 u116 116),Z6118,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3735,Z6838,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4020 u76 76),(R Z7014 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z4847 u76 76),Z1076,Z1076⟩,⟨Z2161,(R (R Z5659 u102 102) u117 117),Z2161,Z2161⟩,⟨(R u57 Z3029 57),Z6392,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4315,Z7152,(R u71 Z361 71)⟩,⟨Z1352,Z5252,Z1352,Z1352⟩,⟨Z2313,Z5772,Z2313,Z2313⟩,⟨Z3331,(R Z6622 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R Z572 u28 28),Z4510,(R Z7484 u116 116),(R Z572 u28 28)⟩,⟨(R u65 Z1692 65),(R (R Z5366 u90 90) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2495 104),Z5974,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3572,Z6768,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z830 1),Z4690,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,Z5481,Z1871,Z1871⟩,⟨(R Z2740 u54 54),(R Z6164 u116 116),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3778,Z6866,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3839,Z6898,(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4770 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1949 u54 54),Z5522,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u120 Z2860 120),Z6236,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4199,(R Z7059 u95 95),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R Z4887 u76 76),Z1129,Z1129⟩,⟨(R u107 Z2223 107),Z5692,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6448,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4363,Z7204,(R u65 Z424 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5288 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2356 62),Z5830,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3428,Z6715,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z661 14),Z4567,(R Z7568 u28 28),(R u14 Z661 14)⟩,⟨Z1746,(R Z5398 u90 90),Z1746,Z1746⟩,⟨Z2593,(R Z6022 u116 116),Z2593,Z2593⟩,⟨Z3645,(R Z6796 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3877,Z6926,Z35⟩,⟨(R u20 Z971 20),(R (R Z4794 u76 76) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2021 71),(R Z5547 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2948 57),Z6296,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4256 u90 90),(R Z7080 u116 116),(R u7 Z304 7)⟩,⟨(R Z1177 u95 95),(R Z5198 u90 90),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2254,(R Z5715 u102 102),Z2254,Z2254⟩,⟨(R u126 Z3204 126),Z6504,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4405 u117 117),Z7300,(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R Z5315 u90 90),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2425,Z5855,Z2425,Z2425⟩,⟨Z3471,Z6735,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z722 7),Z4632,Z7639,(R u7 Z722 7)⟩,⟨(R Z1791 u43 43),Z5424,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2635,(R Z6068 u95 95),Z2635,Z2635⟩,⟨Z3679,Z6817,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3994 u76 76),Z6958,(R u65 Z67 65)⟩,⟨Z1038,(R Z4820 u76 76),Z1038,Z1038⟩,⟨(R u121 Z2115 121),Z5576,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2964 121),Z6354,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4288 u90 90),Z7114,(R u71 Z329 71)⟩,⟨(R u57 Z1254 57),Z5221,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2274 107),(R Z5746 u102 102),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R (R Z3259 u95 95) u128 128),(R Z6572 u95 95),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z547,Z4476,Z7403,Z547⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5339 u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2454,Z5930,Z2454,Z2454⟩,⟨Z3531,(R Z6755 u95 95),Z3531,Z3531⟩⟩,⟨⟨(R Z783 u32 32),Z4667,(R (R Z7757 u28 28) u116 116),(R Z783 u32 32)⟩,⟨(R Z1844 u40 40),(R Z5457 u102 102),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u20 Z2670 20),Z6128,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3741,(R (R Z6846 u28 28) u116 116),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z156,(R Z4026 u76 76),Z7037,Z156⟩,⟨Z1088,(R (R (R Z4855 u76 76) u102 102) u117 117),Z1088,Z1088⟩,⟨Z2171,Z5665,Z2171,Z2171⟩,⟨(R u121 Z3046 121),Z6398,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4328 u102 102),Z7159,(R u71 Z365 71)⟩,⟨Z1360,Z5257,Z1360,Z1360⟩,⟨Z2320,Z5777,Z2320,Z2320⟩,⟨Z3352,(R Z6646 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z606 14),(R Z4526 u102 102),(R Z7499 u116 116),(R u14 Z606 14)⟩,⟨(R u65 Z1700 65),(R (R Z5371 u90 90) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z5984,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,Z6773,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),Z4702,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1877,Z5486,Z1877,Z1877⟩,⟨Z2745,Z6174,Z2745,Z2745⟩,⟨Z3784,(R Z6872 u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3859,Z6903,(R u65 Z23 65)⟩,⟨(R Z915 u90 90),(R Z4778 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1992 7),Z5527,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6248,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨Z247,(R Z4211 u102 102),Z7064,Z247⟩,⟨(R u7 Z1141 7),(R Z4892 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2228 107),Z5697,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3124,(R Z6460 u95 95),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z431 65),Z4376,(R Z7228 u28 28),(R u65 Z431 65)⟩,⟨Z1464,(R Z5294 u117 117),Z1464,Z1464⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5837,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3437,Z6719,Z3437,Z3437⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z4575 u117 117),(R Z7589 u28 28),(R (R u14 Z675 14) u30 30)⟩,⟨Z1758,(R Z5403 u90 90),Z1758,Z1758⟩,⟨(R Z2610 u116 116),Z6032,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3653,Z6803,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3881,Z6933,(R u1 Z39 1)⟩,⟨(R u20 Z977 20),(R Z4799 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5561,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z2952 121),Z6308,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4266 u90 90),(R Z7085 u28 28),(R u7 Z316 7)⟩,⟨(R u120 Z1212 120),(R Z5203 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2258,(R Z5730 u102 102),Z2258,Z2258⟩,⟨(R u126 Z3208 126),Z6518,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4414,Z7308,(R (R Z491 u78 78) u90 90)⟩,⟨Z1568,(R Z5320 u90 90),Z1568,Z1568⟩,⟨Z2429,Z5862,Z2429,Z2429⟩,⟨Z3503,(R Z6739 u95 95),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z736 71),Z4643,(R Z7676 u116 116),(R u71 Z736 71)⟩,⟨Z1814,Z5429,Z1814,Z1814⟩,⟨Z2656,Z6092,Z2656,Z2656⟩,⟨Z3712,Z6821,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4004 u76 76),(R Z6969 u116 116),(R u65 Z71 65)⟩,⟨Z1047,(R Z4825 u76 76),Z1047,Z1047⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5582 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6362 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4298 u90 90) u117 117),(R Z7126 u116 116),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),Z5229,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2282,Z5761,Z2282,Z2282⟩,⟨Z3319,(R Z6592 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z553,Z4492,Z7416,Z553⟩,⟨Z1659,(R Z5356 u90 90),Z1659,Z1659⟩,⟨(R (R Z2478 u40 40) u64 64),Z5956,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3547,Z6760,Z3547,Z3547⟩⟩,⟨⟨Z811,Z4672,(R (R Z7792 u95 95) u116 116),Z811⟩,⟨(R u104 Z1849 104),(R Z5462 u102 102),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2680,Z6142,Z2680,Z2680⟩,⟨Z3757,(R Z6855 u95 95),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R Z4033 u76 76) u117 117),Z7042,(R u20 Z161 20)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z4862 u76 76),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2180,Z5670,Z2180,Z2180⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6408,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4339,(R Z7170 u116 116),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1369,(R Z5263 u102 102),Z1369,Z1369⟩,⟨Z2330,Z5782,Z2330,Z2330⟩,⟨Z3372,Z6664,Z3372,Z3372⟩⟩,⟨⟨Z637,(R Z4534 u102 102),(R Z7512 u28 28),Z637⟩,⟨Z1712,(R Z5376 u90 90),Z1712,Z1712⟩,⟨(R u121 Z2541 121),(R Z5992 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,Z6780,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z854 65),Z4707,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,(R Z5490 u117 117),Z1893,Z1893⟩,⟨Z2825,Z6184,Z2825,Z2825⟩,⟨Z3803,Z6885,Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3820,Z6890,(R u1 Z12 1)⟩,⟨(R u20 Z875 20),(R Z4718 u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5499 u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z2842,Z6208,Z2842,Z2842⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4044 u76 76),Z7050,(R (R Z191 u76 76) u84 84)⟩,⟨Z1114,(R Z4877 u76 76),Z1114,Z1114⟩,⟨Z2188,(R Z5683 u117 117),Z2188,Z2188⟩,⟨Z3071,Z6420,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),Z4346,Z7185,(R u1 Z398 1)⟩,⟨(R Z1388 u95 95),Z5271,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2344,Z5818,Z2344,Z2344⟩,⟨Z3388,Z6700,Z3388,Z3388⟩⟩,⟨⟨(R Z649 u78 78),(R Z4547 u102 102),(R (R Z7529 u28 28) u116 116),(R Z649 u78 78)⟩,⟨Z1726,(R Z5390 u90 90),Z1726,Z1726⟩,⟨Z2560,Z6002,Z2560,Z2560⟩,⟨Z3613,Z6787,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,Z6919,(R u65 Z28 65)⟩,⟨Z958,(R (R Z4785 u76 76) u90 90),Z958,Z958⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5535 u102 102),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2941 57),Z6268,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u14 Z267 14),Z4231,(R Z7072 u28 28),(R u14 Z267 14)⟩,⟨(R u7 Z1149 7),(R (R Z4899 u76 76) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2237 107),(R Z5704 u117 117),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6480,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u14 Z452 14),Z4390,(R Z7288 u116 116),(R u14 Z452 14)⟩,⟨(R Z1495 u95 95),Z5301,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u126 Z2380 126),(R Z5843 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z6727,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),Z4587,(R (R Z7595 u28 28) u116 116),(R u7 Z707 7)⟩,⟨(R Z1763 u102 102),(R Z5410 u90 90),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2619,Z6047,Z2619,Z2619⟩,⟨Z3666,(R Z6808 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3895 u76 76),Z6940,(R u1 Z44 1)⟩,⟨(R u20 Z989 20),(R Z4811 u76 76),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5567,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2957 121),Z6336,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4274 u90 90),Z7096,(R u71 Z321 71)⟩,⟨Z1235,(R Z5211 u102 102),Z1235,Z1235⟩,⟨(R Z2264 u43 43),(R Z5737 u102 102),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3229,(R Z6528 u116 116),Z3229,Z3229⟩⟩,⟨⟨Z514,Z4420,Z7346,Z514⟩,⟨(R Z1578 u32 32),(R Z5328 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2437,Z5878,Z2437,Z2437⟩,⟨Z3519,Z6745,Z3519,Z3519⟩⟩,⟨⟨(R Z754 u95 95),Z4650,(R Z7728 u116 116),(R Z754 u95 95)⟩,⟨Z1826,Z5447,Z1826,Z1826⟩,⟨(R Z2661 u116 116),Z6112,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3729,Z6831,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4012 u76 76),Z6988,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1073 u117 117),(R Z4843 u76 76),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2151,(R Z5656 u102 102),Z2151,Z2151⟩,⟨(R u57 Z3019 57),Z6376,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4308 u90 90),(R Z7141 u95 95),(R u7 Z339 7)⟩,⟨(R Z1312 u28 28),Z5248,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2304,Z5768,Z2304,Z2304⟩,⟨Z3326,Z6608,Z3326,Z3326⟩⟩,⟨⟨Z564,(R Z4500 u117 117),(R Z7454 u95 95),Z564⟩,⟨(R u1 Z1677 1),(R Z5362 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u104 Z2489 104),Z5968,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3568,Z6765,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z825 1),(R Z4679 u117 117),(R Z7828 u116 116),(R u1 Z825 1)⟩,⟨Z1859,Z5468,Z1859,Z1859⟩,⟨Z2732,Z6158,Z2732,Z2732⟩,⟨Z3764,Z6862,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z6894,(R u1 Z16 1)⟩,⟨Z889,Z4731,Z889,Z889⟩,⟨Z1931,(R Z5505 u117 117),Z1931,Z1931⟩,⟨(R u120 Z2857 120),(R Z6226 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4192 u90 90),Z7055,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,(R Z4883 u76 76),Z1126,Z1126⟩,⟨(R u107 Z2220 107),Z5688,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6440,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4354 u117 117),Z7198,(R u65 Z418 65)⟩,⟨(R Z1392 u95 95),Z5276,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2348,Z5826,Z2348,Z2348⟩,⟨Z3424,(R Z6712 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u14 Z654 14),Z4562,(R Z7562 u116 116),(R u14 Z654 14)⟩,⟨Z1736,(R Z5395 u90 90),Z1736,Z1736⟩,⟨Z2584,Z6016,Z2584,Z2584⟩,⟨Z3641,Z6793,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R Z6923 u95 95),(R u65 Z32 65)⟩,⟨(R Z967 u84 84),(R (R Z4791 u76 76) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),(R Z5541 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2945 57),(R Z6288 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4248,Z7076,(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1167 71),(R Z5194 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2241 107),(R Z5711 u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3197 126),(R Z6498 u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u14 Z458 14),Z4396,(R Z7297 u28 28),(R u14 Z458 14)⟩,⟨(R Z1499 u95 95),(R Z5308 u117 117),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2404,(R Z5849 u117 117),Z2404,Z2404⟩,⟨Z3456,Z6732,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z716 7),Z4624,Z7622,(R u7 Z716 7)⟩,⟨Z1788,(R Z5417 u90 90),Z1788,Z1788⟩,⟨Z2630,Z6056,Z2630,Z2630⟩,⟨Z3674,Z6812,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3988 u76 76) u90 90),Z6953,(R u65 Z64 65)⟩,⟨Z1023,(R Z4816 u76 76),Z1023,Z1023⟩,⟨(R u57 Z2100 57),Z5572,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2961 121),Z6348,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4283 u90 90),Z7107,(R u71 Z326 71)⟩,⟨(R u57 Z1245 57),Z5217,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2270 107),(R Z5742 u102 102),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3233 u64 64),(R (R Z6562 u28 28) u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u107 Z535 107),Z4473,(R (R Z7360 u28 28) u116 116),(R u107 Z535 107)⟩,⟨(R u96 Z1646 96),(R Z5334 u90 90),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u107 Z2444 107),Z5906,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3527,Z6751,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z769 14),(R Z4659 u117 117),(R Z7748 u28 28),(R u14 Z769 14)⟩,⟨Z1833,Z5452,Z1833,Z1833⟩,⟨Z2665,Z6120,Z2665,Z2665⟩,⟨Z3737,(R (R Z6839 u28 28) u95 95),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4022 u76 76),(R Z7020 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z4848 u76 76),Z1077,Z1077⟩,⟨Z2162,(R Z5661 u102 102),Z2162,Z2162⟩,⟨(R u57 Z3031 57),(R Z6394 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4316,Z7154,(R u71 Z362 71)⟩,⟨Z1353,Z5253,Z1353,Z1353⟩,⟨Z2316,Z5773,Z2316,Z2316⟩,⟨Z3337,Z6628,Z3337,Z3337⟩⟩,⟨⟨Z599,Z4511,(R Z7486 u116 116),Z599⟩,⟨(R u65 Z1694 65),(R (R Z5367 u90 90) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u104 Z2498 104),Z5976,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3574,(R Z6769 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z840 65),Z4691,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1873,Z5482,Z1873,Z1873⟩,⟨(R Z2741 u54 54),Z6166,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3780,(R Z6867 u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3840,(R Z6899 u116 116),(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4772 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1950 u40 40) u54 54),Z5524,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R Z2877 u117 117),Z6240,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4200,Z7060,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4888 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2224 107),Z5693,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6450,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4364,(R Z7213 u116 116),(R u65 Z427 65)⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5831,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3430,Z6716,Z3430,Z3430⟩⟩,⟨⟨(R u14 Z663 14),Z4568,(R Z7578 u28 28),(R u14 Z663 14)⟩,⟨Z1752,(R (R Z5399 u90 90) u117 117),Z1752,Z1752⟩,⟨Z2596,(R Z6024 u116 116),Z2596,Z2596⟩,⟨Z3647,(R Z6797 u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3878,Z6928,(R u1 Z36 1)⟩,⟨(R u20 Z973 20),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2022 71),Z5550,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2949 121),Z6300,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4258 u90 90),Z7082,(R u7 Z305 7)⟩,⟨Z1182,(R Z5200 u90 90),Z1182,Z1182⟩,⟨Z2255,(R Z5716 u102 102),Z2255,Z2255⟩,⟨(R u126 Z3205 126),Z6506,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4406 u117 117),Z7301,(R (R Z488 u76 76) u78 78)⟩,⟨Z1564,(R (R Z5316 u90 90) u102 102),Z1564,Z1564⟩,⟨(R Z2426 u43 43),Z5856,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3472,Z6736,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z723 7),(R Z4633 u117 117),(R Z7641 u116 116),(R u7 Z723 7)⟩,⟨(R u107 Z1799 107),Z5425,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2651,Z6072,Z2651,Z2651⟩,⟨Z3707,Z6818,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3995 u76 76),Z6960,(R u65 Z68 65)⟩,⟨Z1041,(R Z4821 u76 76),Z1041,Z1041⟩,⟨(R u121 Z2117 121),(R Z5577 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6356,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4291 u90 90),Z7120,(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),Z5223,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u107 Z2276 107),(R (R Z5748 u102 102) u117 117),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R (R Z3260 u95 95) u128 128),(R Z6576 u95 95),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z548,Z4484,(R Z7409 u116 116),Z548⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R Z5352 u90 90) u102 102),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2461,Z5942,Z2461,Z2461⟩,⟨Z3533,Z6756,Z3533,Z3533⟩⟩,⟨⟨(R u96 Z794 96),Z4668,(R (R Z7764 u28 28) u116 116),(R u96 Z794 96)⟩,⟨(R u104 Z1845 104),(R Z5458 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2674,(R Z6132 u28 28),Z2674,Z2674⟩,⟨Z3753,(R Z6847 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4028 u76 76),Z7038,(R u20 Z158 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4857 u76 76) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2173,Z5666,Z2173,Z2173⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6400,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4330,(R Z7161 u116 116),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R Z5258 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2325,Z5778,Z2325,Z2325⟩,⟨Z3353,(R Z6648 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z609 14),(R Z4528 u102 102),Z7500,(R u14 Z609 14)⟩,⟨(R u65 Z1701 65),(R (R Z5372 u90 90) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z5986,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,Z6775,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),Z4703,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1879,Z5487,Z1879,Z1879⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6176,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3787,(R Z6879 u116 116),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3860,Z6905,(R u65 Z24 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4779 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z5528 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6252,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z259,Z4216,(R Z7066 u116 116),Z259⟩,⟨(R u7 Z1143 7),(R Z4893 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2230 107),(R Z5698 u117 117),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6464,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z436,(R Z4380 u102 102),(R Z7251 u28 28),Z436⟩,⟨(R Z1469 u30 30),Z5296,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2365 62),Z5838,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3439,Z6720,Z3439,Z3439⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z4576 u117 117),(R Z7590 u28 28),(R (R u14 Z676 14) u30 30)⟩,⟨(R Z1759 u102 102),(R (R Z5404 u90 90) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2611,Z6036,Z2611,Z2611⟩,⟨Z3656,(R Z6804 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3882,Z6934,(R u1 Z40 1)⟩,⟨(R u20 Z980 20),(R Z4801 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z5562 u117 117),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z2953 121),(R Z6316 u95 95),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4267 u90 90),Z7087,(R u7 Z317 7)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z5204 u90 90) u117 117),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2259,(R Z5732 u102 102),Z2259,Z2259⟩,⟨(R u126 Z3209 126),Z6520,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4415,Z7309,(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1569,(R Z5321 u90 90),Z1569,Z1569⟩,⟨Z2430,(R Z5864 u117 117),Z2430,Z2430⟩,⟨Z3505,Z6740,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z740 71),Z4644,(R Z7683 u116 116),(R u71 Z740 71)⟩,⟨Z1818,Z5430,Z1818,Z1818⟩,⟨Z2657,(R Z6096 u116 116),Z2657,Z2657⟩,⟨Z3713,Z6822,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4007 u76 76) u102 102),(R Z6972 u28 28),Z87⟩,⟨Z1049,(R (R Z4838 u76 76) u102 102),Z1049,Z1049⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5583 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z334,(R (R Z4299 u90 90) u117 117),(R (R Z7128 u28 28) u95 95),Z334⟩,⟨(R u121 Z1280 121),(R Z5231 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2285,Z5762,Z2285,Z2285⟩,⟨Z3321,(R (R Z6594 u95 95) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z555,Z4494,Z7419,Z555⟩,⟨(R u1 Z1663 1),(R Z5357 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5958,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3550,Z6761,Z3550,Z3550⟩⟩,⟨⟨(R u1 Z814 1),Z4675,Z7799,(R u1 Z814 1)⟩,⟨(R u104 Z1851 104),(R Z5463 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u20 Z2681 20),Z6144,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3759,Z6856,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4035 u76 76) u117 117),(R Z7043 u28 28),Z163⟩,⟨Z1103,(R Z4863 u76 76),Z1103,Z1103⟩,⟨Z2183,Z5671,Z2183,Z2183⟩,⟨(R u121 Z3057 121),(R Z6409 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4340,(R Z7178 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1370,(R (R Z5264 u102 102) u117 117),Z1370,Z1370⟩,⟨Z2334,(R Z5784 u117 117),Z2334,Z2334⟩,⟨Z3382,(R Z6668 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z641,(R Z4535 u102 102),Z7518,Z641⟩,⟨Z1718,(R Z5377 u90 90),Z1718,Z1718⟩,⟨(R u121 Z2542 121),(R Z5994 u95 95),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,Z6782,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z856 65),Z4708,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z5492,Z1894,Z1894⟩,⟨Z2836,Z6188,Z2836,Z2836⟩,⟨Z3805,Z6886,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R Z6891 u28 28),(R u1 Z13 1)⟩,⟨(R u20 Z877 20),(R Z4719 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1921 u102 102) u117 117),Z5501,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R Z2848 u56 56),Z6212,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4046 u76 76),(R Z7051 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1123,(R (R Z4879 u76 76) u117 117),Z1123,Z1123⟩,⟨(R u107 Z2216 107),Z5685,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3079,Z6424,Z3079,Z3079⟩⟩,⟨⟨(R u1 Z404 1),Z4347,(R Z7192 u28 28),(R u1 Z404 1)⟩,⟨(R Z1389 u95 95),Z5272,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2345,Z5821,Z2345,Z2345⟩,⟨Z3390,(R Z6702 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z650 u78 78),(R Z4548 u102 102),(R Z7530 u28 28),(R Z650 u78 78)⟩,⟨Z1729,(R Z5391 u90 90),Z1729,Z1729⟩,⟨Z2576,Z6004,Z2576,Z2576⟩,⟨Z3620,Z6789,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,Z6920,(R u65 Z29 65)⟩,⟨Z961,(R (R Z4787 u76 76) u90 90),Z961,Z961⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5537 u102 102),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2942 57),Z6272,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z270,(R Z4239 u117 117),(R Z7073 u95 95),Z270⟩,⟨(R u71 Z1158 71),(R (R Z4900 u76 76) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2238 107),Z5707,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6484,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z453 14),Z4391,Z7293,(R u14 Z453 14)⟩,⟨(R Z1496 u95 95),Z5302,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u126 Z2386 126),Z5845,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3451,Z6728,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),Z4588,(R Z7596 u28 28),(R u7 Z710 7)⟩,⟨(R Z1764 u102 102),(R Z5411 u90 90),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2620,Z6048,Z2620,Z2620⟩,⟨Z3668,(R Z6809 u95 95),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3914,Z6942,(R u1 Z45 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z4812 u76 76),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5568 u117 117),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u121 Z2958 121),Z6340,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4275 u90 90),(R Z7097 u28 28),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),Z5212,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2266 u43 43),(R Z5738 u102 102),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3230,Z6532,Z3230,Z3230⟩⟩,⟨⟨(R Z515 u43 43),(R Z4469 u102 102),(R (R Z7353 u28 28) u95 95),(R Z515 u43 43)⟩,⟨Z1579,(R Z5330 u90 90),Z1579,Z1579⟩,⟨(R u107 Z2438 107),Z5883,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3521,(R Z6746 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z758,Z4654,(R Z7732 u116 116),Z758⟩,⟨Z1827,Z5448,Z1827,Z1827⟩,⟨(R Z2662 u116 116),Z6114,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3732,Z6832,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u76 76),(R Z6990 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u117 117),(R Z4844 u76 76),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2157,(R Z5657 u102 102),Z2157,Z2157⟩,⟨(R u57 Z3020 57),Z6380,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4311 u90 90),Z7145,(R u7 Z340 7)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5250,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2308,Z5769,Z2308,Z2308⟩,⟨Z3327,Z6614,Z3327,Z3327⟩⟩,⟨⟨(R Z567 u28 28),Z4506,(R Z7466 u116 116),(R Z567 u28 28)⟩,⟨(R u1 Z1678 1),(R (R Z5363 u90 90) u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u104 Z2491 104),Z5970,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3569,Z6766,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z827 1),Z4687,(R Z7838 u116 116),(R u1 Z827 1)⟩,⟨(R u104 Z1862 104),(R Z5469 u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2735,Z6160,Z2735,Z2735⟩,⟨Z3775,Z6863,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,Z6895,(R u1 Z17 1)⟩,⟨Z897,Z4732,Z897,Z897⟩,⟨(R (R Z1945 u40 40) u54 54),Z5508,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u120 Z2858 120),(R Z6228 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4196,Z7056,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,(R Z4884 u76 76),Z1127,Z1127⟩,⟨(R u107 Z2221 107),(R Z5689 u117 117),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6442 u116 116),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4356 u117 117),(R Z7200 u116 116),(R u65 Z421 65)⟩,⟨(R Z1393 u95 95),Z5285,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 Z2351 62),Z5827,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3425,Z6713,Z3425,Z3425⟩⟩,⟨⟨(R u14 Z656 14),Z4564,(R Z7564 u116 116),(R u14 Z656 14)⟩,⟨Z1740,(R Z5396 u90 90),Z1740,Z1740⟩,⟨(R Z2585 u54 54),Z6018,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3642,Z6794,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3875,Z6924,(R u65 Z33 65)⟩,⟨(R Z968 u84 84),(R (R Z4792 u76 76) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),Z5544,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2946 57),Z6292,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4252,Z7078,(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1171 71),(R Z5196 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2242,(R Z5712 u102 102),Z2242,Z2242⟩,⟨(R u126 Z3198 126),(R Z6500 u95 95),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u14 Z459 14),Z4397,(R Z7298 u95 95),(R u14 Z459 14)⟩,⟨(R u126 (R u96 Z1530 96) 126),(R Z5309 u117 117),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨Z2415,Z5852,Z2415,Z2415⟩,⟨Z3458,Z6733,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z719 7),Z4627,(R Z7628 u116 116),(R u7 Z719 7)⟩,⟨(R Z1789 u43 43),Z5419,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2632,Z6058,Z2632,Z2632⟩,⟨Z3675,Z6814,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3990 u76 76),Z6955,(R u65 Z65 65)⟩,⟨Z1028,(R Z4818 u76 76),Z1028,Z1028⟩,⟨(R u57 Z2102 57),(R Z5573 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2962 121),Z6350,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4284 u90 90),(R Z7108 u28 28),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R Z5218 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2271 107),(R (R Z5743 u102 102) u117 117),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3234 u64 64),(R (R Z6564 u28 28) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u107 Z538 107),Z4474,(R Z7367 u95 95),(R u107 Z538 107)⟩,⟨(R u96 Z1649 96),(R (R Z5336 u90 90) u117 117),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u107 Z2446 107),Z5910,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3528,Z6752,Z3528,Z3528⟩⟩,⟨⟨(R u14 Z771 14),(R Z4660 u117 117),(R (R Z7752 u28 28) u116 116),(R u14 Z771 14)⟩,⟨Z1834,Z5453,Z1834,Z1834⟩,⟨Z2668,Z6124,Z2668,Z2668⟩,⟨Z3738,(R Z6841 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4023 u76 76),(R Z7025 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R (R Z4849 u76 76) u102 102),Z1079,Z1079⟩,⟨Z2164,(R Z5662 u102 102),Z2164,Z2164⟩,⟨(R u57 Z3033 57),(R Z6395 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4322,Z7155,(R u71 Z363 71)⟩,⟨Z1358,(R Z5254 u117 117),Z1358,Z1358⟩,⟨Z2318,Z5774,Z2318,Z2318⟩,⟨Z3341,Z6632,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z603 14),(R Z4516 u102 102),Z7490,(R u14 Z603 14)⟩,⟨(R u65 Z1695 65),(R (R Z5368 u90 90) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u128 128),Z5978,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3575,(R Z6770 u95 95),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z843 65),(R Z4695 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1874,Z5483,Z1874,Z1874⟩,⟨(R Z2743 u54 54),Z6168,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3782,Z6868,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,Z6900,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R Z4774 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1977,Z5525,Z1977,Z1977⟩,⟨(R u120 Z2908 120),Z6244,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4205,Z7061,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z4889 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2225 107),(R Z5694 u117 117),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R Z3120 u128 128),Z6452,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4367,(R Z7217 u28 28),(R u65 Z428 65)⟩,⟨Z1459,Z5291,Z1459,Z1459⟩,⟨(R u62 Z2360 62),(R Z5833 u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3433,Z6717,Z3433,Z3433⟩⟩,⟨⟨(R u14 Z667 14),Z4570,(R Z7586 u116 116),(R u14 Z667 14)⟩,⟨Z1753,(R Z5401 u90 90),Z1753,Z1753⟩,⟨(R Z2607 u116 116),Z6028,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3649,Z6799,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3879,(R Z6930 u116 116),(R u1 Z37 1)⟩,⟨(R u20 Z974 20),(R (R Z4797 u76 76) u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u71 Z2023 71),Z5559,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2950 121),Z6304,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4259 u90 90),Z7083,(R u7 Z306 7)⟩,⟨(R u20 Z1194 20),(R Z5201 u90 90),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2256,(R Z5725 u102 102),Z2256,Z2256⟩,⟨(R u126 Z3206 126),Z6508,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4407 u117 117),Z7303,(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1565,(R Z5317 u90 90),Z1565,Z1565⟩,⟨(R Z2427 u43 43),(R Z5858 u117 117),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3491,Z6737,Z3491,Z3491⟩⟩,⟨⟨(R u7 Z725 7),(R Z4636 u117 117),(R Z7646 u28 28),(R u7 Z725 7)⟩,⟨(R u107 Z1805 107),Z5426,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2652,Z6076,Z2652,Z2652⟩,⟨Z3708,(R Z6819 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3996 u76 76),(R Z6961 u28 28),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z4822 u76 76) u117 117),Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z5579,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6358,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4294 u90 90),Z7122,(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5227,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2279,(R (R Z5749 u102 102) u117 117),Z2279,Z2279⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z6580 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z550,Z4486,Z7412,Z550⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5353 u90 90),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R (R Z2475 u40 40) u64 64),Z5950,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3534,Z6757,Z3534,Z3534⟩⟩,⟨⟨(R u96 Z804 96),Z4670,(R (R Z7766 u28 28) u116 116),(R u96 Z804 96)⟩,⟨Z1846,(R Z5459 u102 102),Z1846,Z1846⟩,⟨(R u20 Z2675 20),(R Z6134 u95 95),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3754,(R Z6850 u95 95),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z159,(R Z4030 u76 76),Z7040,Z159⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4860 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2175,Z5667,Z2175,Z2175⟩,⟨(R u121 Z3048 121),Z6404,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4331,Z7167,(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1364 u28 28),(R Z5261 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2326,(R Z5779 u117 117),Z2326,Z2326⟩,⟨Z3355,Z6652,Z3355,Z3355⟩⟩,⟨⟨Z615,(R Z4530 u102 102),Z7508,Z615⟩,⟨(R u65 Z1703 65),(R Z5374 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z5988,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z6776,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),Z4704,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1885,Z5488,Z1885,Z1885⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6178,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3789,(R Z6883 u116 116),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3861,Z6906,(R u65 Z25 65)⟩,⟨Z917,(R Z4782 u76 76),Z917,Z917⟩,⟨(R u7 Z1995 7),Z5530,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2938 57),(R Z6256 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u14 Z261 14),Z4224,Z7068,(R u14 Z261 14)⟩,⟨(R u7 Z1145 7),(R (R Z4894 u76 76) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2232 107),Z5700,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6468,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z440,Z4382,(R Z7253 u28 28),Z440⟩,⟨(R Z1470 u30 30),Z5297,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5839 u117 117),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3443,(R Z6722 u95 95),Z3443,Z3443⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4582,(R Z7591 u28 28),(R (R u14 Z677 14) u30 30)⟩,⟨(R Z1760 u102 102),(R Z5406 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2612 u116 116),Z6040,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3658,Z6805,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3883,(R Z6937 u95 95),(R u1 Z41 1)⟩,⟨(R u20 Z982 20),(R Z4803 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5564,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2954 121),Z6320,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4268 u90 90),Z7089,(R u71 Z318 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5206 u90 90),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2260,(R Z5733 u102 102),Z2260,Z2260⟩,⟨(R (R u126 Z3210 126) u128 128),Z6522,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z493,Z4416,Z7313,Z493⟩,⟨Z1571,(R (R Z5323 u90 90) u117 117),Z1571,Z1571⟩,⟨(R u107 Z2432 107),(R Z5865 u117 117),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3509,Z6741,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z742 71),Z4645,(R (R Z7695 u28 28) u116 116),(R u71 Z742 71)⟩,⟨Z1820,(R Z5443 u102 102),Z1820,Z1820⟩,⟨Z2658,Z6100,Z2658,Z2658⟩,⟨Z3715,Z6823,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4008 u76 76) u102 102),Z6976,Z88⟩,⟨Z1051,(R Z4839 u76 76),Z1051,Z1051⟩,⟨(R u121 Z2126 121),Z5586,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6368 u95 95),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4300 u90 90) u117 117),(R Z7131 u28 28),(R u7 Z335 7)⟩,⟨(R Z1282 u90 90),Z5233,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2294 u76 76),Z5763,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3322,(R (R Z6596 u95 95) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z557,Z4495,(R Z7421 u116 116),Z557⟩,⟨(R u1 Z1666 1),(R Z5358 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2482 104),Z5960,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3563,(R Z6762 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u1 Z817 1),Z4676,(R Z7801 u116 116),(R u1 Z817 1)⟩,⟨Z1853,Z5465,Z1853,Z1853⟩,⟨(R u20 Z2682 20),Z6148,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3760,Z6857,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4036 u76 76) u117 117),(R Z7044 u95 95),(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R (R Z4864 u76 76) u117 117),Z1105,Z1105⟩,⟨Z2185,Z5680,Z2185,Z2185⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6411 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z387,Z4342,(R Z7179 u95 95),Z387⟩,⟨Z1375,(R Z5266 u102 102),Z1375,Z1375⟩,⟨Z2336,(R Z5785 u117 117),Z2336,Z2336⟩,⟨Z3384,Z6672,Z3384,Z3384⟩⟩,⟨⟨Z644,(R (R Z4539 u102 102) u117 117),(R Z7520 u116 116),Z644⟩,⟨Z1720,(R (R Z5378 u90 90) u117 117),Z1720,Z1720⟩,⟨(R u121 Z2547 121),(R Z5996 u95 95),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3609,(R Z6783 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z859,(R Z4713 u117 117),Z859,Z859⟩,⟨Z1895,(R Z5495 u117 117),Z1895,Z1895⟩,⟨Z2837,Z6192,Z2837,Z2837⟩,⟨Z3806,Z6887,Z3806,Z3806⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40645 ok40645)
