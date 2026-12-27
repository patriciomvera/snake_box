import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s31075 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123156846313568) (lf 286725) (lf 286725)) (node (lf 1333091880732508196) (lf 125357211336804) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107603027) (lf 1130522264866586662) (lf 6107603027) (lf 6107603027)) (node (lf 3293443) (lf 972867685371379744) (lf 3293443) (lf 3293443))) (node (node (lf 614411) (lf 1409064) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 1035951066443415642) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043093) (lf 1103496271471706186) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244351) (lf 8191246178216592326704) (lf 3244351) (lf 3244351))) (node (node (lf 10403094675) (lf 12215222326) (lf 10403094675) (lf 10403094675)) (node (lf 8338874188302428700867) (lf 1130496974353940492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1035953273856082082) (lf 8191237149027105013768) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3539321)) (node (node (lf 2214846487) (lf 9150620988537844842550) (lf 2214846487) (lf 2214846487)) (node (lf 927853687049044106) (lf 1130507970409906202) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 7453223277486374420500) (lf 811091) (lf 811091)) (lf 868363))) (node (node (node (lf 1335431) (lf 14228357204) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 8486511192379956658252) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 1103486374122078256) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 972888576092618784) (lf 3162383) (lf 3162383))) (node (node (lf 6346382602072256233604) (lf 13690830888) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107859607) (lf 1080989262411546724) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 6051198663690790535176) (lf 15101305037) (lf 15101305037)) (node (lf 3195211) (lf 8191327260602071187536) (lf 3195211) (lf 3195211))) (node (node (lf 116558702747794) (lf 125357211877476) (lf 116558702747794) (lf 116558702747794)) (node (lf 125908377247941) (lf 137998641659924) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400238163494748198) (lf 7010429357724455305228) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 10470121562)) (node (node (lf 6509830175) (lf 123159530176596) (lf 6509830175) (lf 6509830175)) (node (lf 114912724033677) (lf 134702925594656) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 7674728321559367811092) (lf 1859795) (lf 1859795)) (lf 116555346771975))) (node (node (node (lf 4630618117) (lf 1026932875696308300) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 8412724220483030745172) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151174) (lf 134703329247300) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326241) (lf 891813892295540772) (lf 3326241) (lf 3326241))) (node (node (lf 1695889) (lf 954875276826345512) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 137997836353544) (lf 136352328261814) (lf 136352328261814)) (node (lf 1008928926440472734) (lf 738665108095631368) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391835)) (node (node (lf 963870386419851398) (lf 131952938975338) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15503909063) (lf 1103500665894404116) (lf 15503909063) (lf 15503909063)) (node (lf 1630361895557480490) (lf 936825693675978764) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 131950455947304)) (node (node (lf 8338730055520019054755) (lf 15033253984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 1130500274499485732) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 828752501456273430) (lf 7986667575) (lf 7986667575)) (lf 9060565082))) (node (node (node (lf 188423) (lf 123155772080218) (lf 188423) (lf 188423)) (node (lf 11216124826914795094032) (lf 1080981565830021206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076770979996205891734) (lf 1130517868430622782) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3309867) (lf 882806693175001126) (lf 3309867) (lf 3309867))) (node (node (lf 2214731785) (lf 1008923970718318632) (lf 2214731785) (lf 2214731785)) (node (lf 12953567416) (lf 1130512367248523272) (lf 12953567416) (lf 12953567416)) (node (lf 1013431976714764496) (lf 7969741112153366380552) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211631)) (node (node (lf 1270064574955216906) (lf 8855355989767643299894) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 1613961) (lf 1130507970141470742) (lf 1613961) (lf 1613961)) (node (lf 7181492303) (lf 7969669061156398088212) (lf 7181492303) (lf 7181492303)) (lf 1035927978913873974)) (node (node (lf 56628003282983) (lf 1026937276158738516) (lf 56628003282983) (lf 56628003282983)) (node (lf 14027448525) (lf 1103475378334548006) (lf 14027448525) (lf 14027448525)) (node (lf 1121531563521802424) (lf 7969849206241004863510) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 11544002600)))) (node (node (node (node (lf 286731) (lf 131952939335792) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 131954281152618) (lf 1400875) (lf 1400875)) (node (lf 5839151171) (lf 1130500274902138922) (lf 5839151171) (lf 5839151171)) (node (lf 3514795) (lf 882796790993436704) (lf 3514795) (lf 3514795))) (node (node (lf 1663115) (lf 123156845821992) (lf 1663115) (lf 1663115)) (node (lf 1499191) (lf 1117018059967332442) (lf 1499191) (lf 1499191)) (node (lf 15101272277) (lf 1103500669920936016) (lf 15101272277) (lf 15101272277)) (node (lf 3547567) (lf 936859785516154954) (lf 3547567) (lf 3547567))) (node (node (lf 12013723795) (lf 1080963977670688822) (lf 12013723795) (lf 12013723795)) (node (lf 55530505150469) (lf 1103486371706159116) (lf 55530505150469) (lf 55530505150469)) (node (lf 1603336999258325028) (lf 7969903241739952013320) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359103)) (node (node (lf 4228112411) (lf 1572954) (lf 4228112411) (lf 4228112411)) (node (lf 113263322349706) (lf 1130517866014703642) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023669) (lf 6494001592850987663380) (lf 2023669) (lf 2023669)) (lf 117660630179926))) (node (node (node (lf 1597579) (lf 15436316774) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 1035940071595622476) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311307415701) (lf 1103490772168654896) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 828753601907441700) (lf 3293455) (lf 3293455))) (node (node (lf 139271) (lf 15301640232) (lf 139271) (lf 139271)) (node (lf 100617327796375) (lf 1117019159479009382) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 7010429355525432049672) (lf 14832738461) (lf 14832738461)) (lf 3178833)) (node (node (lf 1237015) (lf 1026937274816561236) (lf 1237015) (lf 1237015)) (node (lf 8412670172895966150788) (lf 1130494775867523092) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781927) (lf 7674512144379207122956) (lf 16577781927) (lf 16577781927)) (lf 327687)) (node (node (lf 2617548835) (lf 14362034262) (lf 2617548835) (lf 2617548835)) (node (lf 8707800064226900869260) (lf 134703462531104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040053) (lf 7969903248337021779988) (lf 2040053) (lf 2040053)) (lf 1008923970718318603))) (node (node (node (lf 10000343173) (lf 116558702264404) (lf 10000343173) (lf 10000343173)) (node (lf 385063) (lf 9150593983432754987092) (lf 385063) (lf 385063)) (node (lf 122610110881991) (lf 134704134553680) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211559) (lf 7969876235535350530084) (lf 3211559) (lf 3211559))) (node (node (lf 1302663) (lf 1035940071326973992) (lf 1302663) (lf 1302663)) (node (lf 1564735) (lf 1130494775062216712) (lf 1564735) (lf 1564735)) (node (lf 122609909481630) (lf 891787497707929608) (lf 122609909481630) (lf 122609909481630)) (lf 3408225)) (node (node (lf 5972877333) (lf 12214681654) (lf 5972877333) (lf 5972877333)) (node (lf 1630405) (lf 134700240994326) (lf 1630405) (lf 1630405)) (node (lf 15906676909) (lf 828753600296828940) (lf 15906676909) (lf 15906676909)) (lf 12886310919)) (node (node (lf 6778331173) (lf 15301689444) (lf 6778331173) (lf 6778331173)) (node (lf 14027448519) (lf 1130507971080994852) (lf 14027448519) (lf 14027448519)) (node (lf 16577781975) (lf 7305658333195195957270) (lf 16577781975) (lf 16577781975)) (lf 1026943869403299936))) (node (node (node (lf 1237127) (lf 1026943870812586080) (lf 1237127) (lf 1237127)) (node (lf 132503030849709) (lf 1008923971389489238) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 1103490773510832196) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244337) (lf 972878685722574886) (lf 3244337) (lf 3244337))) (node (node (lf 5436088337) (lf 1117010363385823272) (lf 5436088337) (lf 5436088337)) (node (lf 4765294659) (lf 1103500665089097736) (lf 4765294659) (lf 4765294659)) (node (lf 123709823844560) (lf 828759097586614280) (lf 123709823844560) (lf 123709823844560)) (lf 3457393)) (node (node (lf 86871888846986) (lf 8486466144289054965814) (lf 86871888846986) (lf 86871888846986)) (node (lf 1777801) (lf 1130514567211335702) (lf 1777801) (lf 1777801)) (node (lf 843855) (lf 738671705165398036) (lf 843855) (lf 843855)) (lf 1572875)) (node (node (lf 88859811120685952419553286) (lf 1008923977160851542) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15101206733) (lf 134702523793446) (lf 15101206733) (lf 15101206733)) (node (lf 2007261) (lf 7969903249436533407766) (lf 2007261) (lf 2007261)) (lf 116558702215208)))) (node (node (node (node (lf 548899) (lf 954863187030343734) (lf 548899) (lf 548899)) (node (lf 10994736874783047434250) (lf 8486457149184428113996) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14295916691) (lf 1103490771766001706) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 107764488110112) (lf 3260681) (lf 3260681))) (node (node (lf 9887797105876965343236) (lf 131952938975272) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578662) (lf 8486529217773582450784) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1117015867454570708) (lf 5460866824533992112136) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3342661) (lf 8191246189211708604484) (lf 3342661) (lf 3342661))) (node (node (lf 1220629) (lf 15302230116) (lf 1220629) (lf 1220629)) (node (lf 15369543875) (lf 1130514566540247052) (lf 15369543875) (lf 15369543875)) (node (lf 15906676901) (lf 5534689831825006821388) (lf 15906676901) (lf 15906676901)) (lf 117656804573195)) (node (node (lf 6375858207) (lf 1572970) (lf 6375858207) (lf 6375858207)) (node (lf 42336231399437) (lf 137999715434528) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007219) (lf 7305658332095684329492) (lf 2007219) (lf 2007219)) (lf 12886007914))) (node (node (node (lf 7158066364012550996100) (lf 116561118724180) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 9150666036628746534988) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 1103496269726875696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293463) (lf 6494019616045590200356) (lf 3293463) (lf 3293463))) (node (node (lf 385055) (lf 112163071557672) (lf 385055) (lf 385055)) (node (lf 9076653869361651925158) (lf 1130480481410842632) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338135) (lf 6051207670890045292552) (lf 6510338135) (lf 6510338135)) (lf 3375445)) (node (node (lf 5838921751) (lf 125355869110362) (lf 5838921751) (lf 5838921751)) (node (lf 12027664488512300269574) (lf 134702523645972) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081639) (lf 7969669056758351577100) (lf 16712081639) (lf 16712081639)) (lf 112159246352424)) (node (node (lf 11476967587) (lf 131955757547606) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 138002668584992) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 738672804677025814) (lf 991351) (lf 991351)) (lf 117656804737110))) (node (node (node (lf 11074117765) (lf 1080980469271363668) (lf 11074117765) (lf 11074117765)) (node (lf 12819243183) (lf 1035944469642133588) (lf 12819243183) (lf 12819243183)) (node (lf 119311441649815) (lf 134705074077790) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326247) (lf 7969930278730879074340) (lf 3326247) (lf 3326247))) (node (node (lf 1695903) (lf 963886874261880872) (lf 1695903) (lf 1695903)) (node (lf 105565935550638) (lf 1130500272620437512) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332689952801) (lf 6493992579054663139336) (lf 53332689952801) (lf 53332689952801)) (lf 3375461)) (node (node (lf 2214764553) (lf 1008911881861857334) (lf 2214764553) (lf 2214764553)) (node (lf 14027382921) (lf 1103473178237517846) (lf 14027382921) (lf 14027382921)) (node (lf 925803) (lf 8191246158425383026700) (lf 925803) (lf 925803)) (lf 125355869397092)) (node (node (lf 94569074278532) (lf 131956831289446) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 1130512369127571492) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 7305703369191469744150) (lf 2039929) (lf 2039929)) (lf 1080987064931844192))) (node (node (node (lf 2751537157) (lf 1035953269090599012) (lf 2751537157) (lf 2751537157)) (node (lf 132503030833297) (lf 8855464093750886432854) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288983) (lf 1103500669115629636) (lf 6510288983) (lf 6510288983)) (node (lf 3391797) (lf 7969885243834116915238) (lf 3391797) (lf 3391797))) (node (node (lf 14026940557) (lf 1026943867054456872) (lf 14026940557) (lf 14026940557)) (node (lf 13624713411) (lf 1130484879725854732) (lf 13624713411) (lf 13624713411)) (node (lf 6778806339) (lf 891813890416492552) (lf 6778806339) (lf 6778806339)) (lf 3424627)) (node (node (lf 121506572181645) (lf 100062672404534) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979623499) (lf 1130522263792844822) (lf 58829979623499) (lf 58829979623499)) (node (lf 7583965233) (lf 972858889278324756) (lf 7583965233) (lf 7583965233)) (lf 1106010)) (node (node (lf 819750800901554310) (lf 1080981571198910550) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 123709085556881) (lf 1103489671985922086) (lf 123709085556881) (lf 123709085556881)) (node (lf 210014640521278) (lf 828753601236353050) (lf 210014640521278) (lf 210014640521278)) (lf 126454307012648)))) (node (node (node (node (lf 1204357) (lf 1035927980323160118) (lf 1204357) (lf 1204357)) (node (lf 95668988559498) (lf 8265105227498765598796) (lf 95668988559498) (lf 95668988559498)) (node (lf 46734814781461) (lf 1130522265135022122) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195149) (lf 122058139484192) (lf 3195149) (lf 3195149))) (node (node (lf 95118293049477) (lf 1035927976698888232) (lf 95118293049477) (lf 95118293049477)) (node (lf 101717107957911) (lf 8855473106447699329120) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224209946) (lf 7969624018563054534664) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260743) (lf 8191264204709729747014) (lf 3260743) (lf 3260743))) (node (node (lf 117108525670547) (lf 16644407416) (lf 117108525670547) (lf 117108525670547)) (node (lf 15369609413) (lf 1103464382010146836) (lf 15369609413) (lf 15369609413)) (node (lf 6913024071) (lf 6124985642184786214924) (lf 6913024071) (lf 6913024071)) (lf 1278087)) (node (node (lf 12819095703) (lf 126457528238156) (lf 12819095703) (lf 12819095703)) (node (lf 114912724082829) (lf 134701985955872) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 828759098391920660) (lf 2023603) (lf 2023603)) (lf 1080976068271767563))) (node (node (node (lf 2483101701) (lf 125357211746404) (lf 2483101701) (lf 2483101701)) (node (lf 3288719403) (lf 963886875604074580) (lf 3288719403) (lf 3288719403)) (node (lf 52232775720983) (lf 1103503966308384816) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277083) (lf 7305703376888051138596) (lf 3277083) (lf 3277083))) (node (node (lf 1187979) (lf 123158187999272) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 1130485978969063432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6376054863) (lf 7305586267904576503816) (lf 6376054863) (lf 6376054863)) (lf 3490133)) (node (node (lf 118209782210711) (lf 1080989266438127716) (lf 118209782210711) (lf 118209782210711)) (node (lf 98531217821735768159698950) (lf 1130512368053829652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040037) (lf 101164465258508) (lf 2040037) (lf 2040037)) (lf 125353386082344)) (node (node (lf 12013854883) (lf 868442) (lf 12013854883) (lf 12013854883)) (node (lf 663631) (lf 1103473179177041956) (lf 663631) (lf 663631)) (node (lf 974951) (lf 972859988789952534) (lf 974951) (lf 974951)) (lf 1080981565829988363))) (node (node (node (lf 13221798021) (lf 1026938373254447190) (lf 13221798021) (lf 13221798021)) (node (lf 855780697969082534) (lf 9150666041026793046100) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122609976533143) (lf 1103490773108179006) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162411) (lf 828759099599880230) (lf 3162411) (lf 3162411))) (node (node (lf 1140957193) (lf 1035944469373550632) (lf 1140957193) (lf 1140957193)) (node (lf 105015575691422) (lf 1130507969201946632) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585320401054597152) (lf 7969732104954111623176) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3539301)) (node (node (lf 1261056276323008520) (lf 1080969475899916342) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 14564335813) (lf 1130500273559961622) (lf 14564335813) (lf 14564335813)) (node (lf 7584145455) (lf 6051207677487115059220) (lf 7584145455) (lf 7584145455)) (lf 963870384875814966)) (node (node (lf 1026915284114751620) (lf 136355548954736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396644407632502292496) (lf 1130517866685792292) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 25233924184) (lf 891813891356016662) (lf 25233924184) (lf 25233924184)) (lf 1117018060974129252))) (node (node (node (lf 1138699) (lf 1080990364876013670) (lf 1138699) (lf 1138699)) (node (lf 1080969475564880016) (lf 9150621006130030886998) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8120901717) (lf 1130517868967493702) (lf 8120901717) (lf 8120901717)) (node (lf 3359031) (lf 8191327237512327004198) (lf 3359031) (lf 3359031))) (node (node (lf 1204243) (lf 126450951569448) (lf 1204243) (lf 1204243)) (node (lf 14161600707) (lf 137998104789004) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 999900281473581064) (lf 15369789635) (lf 15369789635)) (lf 3424633)) (node (node (lf 990878240020267148) (lf 8486529194683838267446) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99740291179273090748661770) (lf 1130494776270176282) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506990543024) (lf 828752501322055700) (lf 132506990543024) (lf 132506990543024)) (lf 15436144742)) (node (node (lf 26940786663461) (lf 1026943873228505184) (lf 26940786663461) (lf 26940786663461)) (node (lf 16174948497) (lf 1130514568285077542) (lf 16174948497) (lf 16174948497)) (node (lf 3219847) (lf 101166075904032) (lf 3219847) (lf 3219847)) (lf 1409180))))) (node (node (node (node (node (lf 548869) (lf 125355869569124) (lf 548869) (lf 548869)) (node (lf 1333088032240467976) (lf 1080989267780304996) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5704933443) (lf 1103503965637296166) (lf 5704933443) (lf 5704933443)) (node (lf 3318163) (lf 999889283538255904) (lf 3318163) (lf 3318163))) (node (node (lf 1155211) (lf 12886310952) (lf 1155211) (lf 1155211)) (node (lf 417829) (lf 123152416637018) (lf 417829) (lf 417829)) (node (lf 15101272279) (lf 1130517869235929162) (lf 15101272279) (lf 15101272279)) (node (lf 3277119) (lf 8191291214212866113584) (lf 3277119) (lf 3277119))) (node (node (lf 12013707411) (lf 963870387358842934) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 1103478675124649996) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 7969885227341442498568) (lf 1876069) (lf 1876069)) (lf 3187075)) (node (node (lf 4228128799) (lf 1080963973644107830) (lf 4228128799) (lf 4228128799)) (node (lf 927853687049044106) (lf 1130511268944838682) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 7674584206371291693076) (lf 811059) (lf 811059)) (lf 1138794))) (node (node (node (lf 1597575) (lf 14362574934) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 1008918473831350348) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522401300) (lf 1130507971886301232) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211535) (lf 999910174259494944) (lf 3211535) (lf 3211535))) (node (node (lf 7526974222789667537028) (lf 14227767336) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135802102669479) (lf 1117018059967381604) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101304989) (lf 6124985639985762959368) (lf 15101304989) (lf 15101304989)) (lf 3244363)) (node (node (lf 116558232961156) (lf 131954281644144) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111747289221) (lf 1103472078591655956) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007367) (lf 7231790286609372577804) (lf 15504007367) (lf 15504007367)) (lf 126454307315814)) (node (node (lf 6509830161) (lf 126458065109076) (lf 6509830161) (lf 6509830161)) (node (lf 130306155323533) (lf 138001460477984) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 7969876226739257507860) (lf 1859763) (lf 1859763)) (lf 116555346771979))) (node (node (node (lf 2483200005) (lf 1035940074951065676) (lf 2483200005) (lf 2483200005)) (node (lf 4228243499) (lf 8486511196778003169364) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151126) (lf 134703463465030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227941) (lf 936849888569327652) (lf 3227941) (lf 3227941))) (node (node (lf 1302667) (lf 112156226453544) (lf 1302667) (lf 1302667)) (node (lf 16644513974) (lf 1103472077786349576) (lf 16644513974) (lf 16644513974)) (node (lf 123160269340830) (lf 747672307484590088) (lf 123160269340830) (lf 123160269340830)) (lf 3440987)) (node (node (lf 7896026205551422750854) (lf 12886392886) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8486466157489704943750) (lf 1130522263658627092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177933) (lf 972854491231813644) (lf 16175177933) (lf 16175177933)) (lf 136348502523944)) (node (node (lf 1351717) (lf 131956428636256) (lf 1351717) (lf 1351717)) (node (lf 647239) (lf 134702523777060) (lf 647239) (lf 647239)) (node (lf 16712130791) (lf 7969732112650693017622) (lf 16712130791) (lf 16712130791)) (lf 7114276875))) (node (node (node (lf 319495) (lf 126454307012698) (lf 319495) (lf 319495)) (node (lf 1369155862660497424) (lf 1117010363385856086) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9076798002144061472918) (lf 1103500668712976446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326251) (lf 891813892429758502) (lf 3326251) (lf 3326251))) (node (node (lf 3288473609) (lf 1035945568885194792) (lf 3288473609) (lf 3288473609)) (node (lf 12953567408) (lf 1130514566271811592) (lf 12953567408) (lf 12953567408)) (node (lf 123709958095064) (lf 8191102041038283653128) (lf 123709958095064) (lf 123709958095064)) (lf 3285391)) (node (node (lf 10404368998033136959498) (lf 8412670160794827784246) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1777873) (lf 1103489670912180246) (lf 1777873) (lf 1777873)) (node (lf 7181492271) (lf 8191029990041315360788) (lf 7181492271) (lf 7181492271)) (lf 100064618692662)) (node (node (lf 56628540153895) (lf 1035944475413495892) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101206735) (lf 1130496976098770982) (lf 15101206735) (lf 15101206735)) (node (lf 2056429) (lf 7969876227838769135638) (lf 2056429) (lf 2056429)) (lf 1277992)))) (node (node (node (node (lf 548875) (lf 136350985846904) (lf 548875) (lf 548875)) (node (lf 1342097980609806346) (lf 7896161338824648720460) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 5839151123) (lf 138001058709546) (lf 5839151123) (lf 5839151123)) (node (lf 3547567) (lf 909818389160312864) (lf 3547567) (lf 3547567))) (node (node (lf 1155085) (lf 125355869110312) (lf 1155085) (lf 1155085)) (node (lf 34638307680295) (lf 126450951569498) (lf 34638307680295) (lf 34638307680295)) (node (lf 136904298930389) (lf 1130525566220091472) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178821) (lf 972891881070067792) (lf 3178821) (lf 3178821))) (node (node (lf 14161207443) (lf 1573036) (lf 14161207443) (lf 14161207443)) (node (lf 11953868503918561476612) (lf 1130507969470382092) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 195719848296484) (lf 7969930263337716285448) (lf 195719848296484) (lf 195719848296484)) (lf 3383707)) (node (node (lf 6375596059) (lf 15033958496) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 1130522264061280282) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 828753600833699860) (lf 2056437) (lf 2056437)) (lf 12886007898))) (node (node (node (lf 1335443) (lf 1278058) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 8855473095452583051340) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002018649834406084) (lf 1130512369932877872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326223) (lf 7305658340891777351716) (lf 3326223) (lf 3326223))) (node (node (lf 253969) (lf 15435874344) (lf 253969) (lf 253969)) (node (lf 105015642742935) (lf 9150666050922397696102) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 7969660047360073564168) (lf 1826911) (lf 1826911)) (lf 3211601)) (node (node (lf 5838659603) (lf 1080980470345105492) (lf 5838659603) (lf 5838659603)) (node (lf 1630279) (lf 1130496974890811412) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 7969660049559096819724) (lf 15503777959) (lf 15503777959)) (lf 1105960)) (node (node (lf 2885984291) (lf 123159664394326) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132620) (lf 138001997414432) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 7969930269934786052116) (lf 2007269) (lf 2007269)) (lf 1026938371845161046))) (node (node (node (lf 11074084997) (lf 1026937273742819412) (lf 11074084997) (lf 11074084997)) (node (lf 516143) (lf 8486529211176512684116) (lf 516143) (lf 516143)) (node (lf 135804653084887) (lf 138002669437008) (lf 135804653084887) (lf 135804653084887)) (node (lf 3227943) (lf 8191237164420267802660) (lf 3227943) (lf 3227943))) (node (node (lf 1433735) (lf 112157300195368) (lf 1433735) (lf 1433735)) (node (lf 1432179319744348190) (lf 1103475376321282056) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1843297) (lf 972852292208558088) (lf 1843297) (lf 1843297)) (lf 3440993)) (node (node (lf 2214780937) (lf 131953610063926) (lf 2214780937) (lf 2214780937)) (node (lf 13356277897) (lf 137998775877654) (lf 13356277897) (lf 13356277897)) (node (lf 15906480301) (lf 7969741114352389636108) (lf 15906480301) (lf 15906480301)) (lf 12886310923)) (node (node (lf 10773348921001831055364) (lf 131956697071716) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14966989007) (lf 1103489671851704356) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 7969741119849947774998) (lf 16577781943) (lf 16577781943)) (lf 1035951068658057312))) (node (node (node (lf 1368199) (lf 1035951070067343456) (lf 1368199) (lf 1368199)) (node (lf 132504104607919) (lf 8855446079352376918102) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526426882133) (lf 1130512371275055172) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260721) (lf 999900283486847014) (lf 3260721) (lf 3260721))) (node (node (lf 5436219409) (lf 123151745499176) (lf 5436219409) (lf 5436219409)) (node (lf 5033730115) (lf 1130522262853320712) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 7305703361494888349704) (lf 1859683) (lf 1859683)) (lf 3482023)) (node (node (lf 85772310036618) (lf 8855401025763917086774) (lf 85772310036618) (lf 85772310036618)) (node (lf 972891882010476680) (lf 1103496267982045206) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 843823) (lf 747678904554356756) (lf 843823) (lf 843823)) (lf 14228185172)) (node (node (lf 88859811120685952352403462) (lf 1026938375670366294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16174948557) (lf 138001058676774) (lf 16174948557) (lf 16174948557)) (node (lf 1941725) (lf 7969930271034297679894) (lf 1941725) (lf 1941725)) (lf 10469720104)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963870386285101110) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 954875278302806092) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134467) (lf 1130512369530224682) (lf 14430134467) (lf 14430134467)) (node (lf 3293449) (lf 108863999754272) (lf 3293449) (lf 3293449))) (node (node (lf 95118293082253) (lf 136350985551912) (lf 95118293082253) (lf 95118293082253)) (node (lf 11437512784544503578646) (lf 8855464099248444571744) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 7231754255613330292744) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 8191291225207982391364) (lf 3162439) (lf 3162439))) (node (node (lf 172051) (lf 15436447846) (lf 172051) (lf 172051)) (node (lf 117111747289283) (lf 1103496267310956556) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369543845) (lf 5682263784414951669772) (lf 15369543845) (lf 15369543845)) (lf 136348502523915)) (node (node (lf 10671579287) (lf 16107700336) (lf 10671579287) (lf 10671579287)) (node (lf 44535388872717) (lf 134701314785312) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 7674593213570546450452) (lf 2056439) (lf 2056439)) (lf 131954281341040))) (node (node (node (lf 1089541) (lf 117660630351958) (lf 1089541) (lf 1089541)) (node (lf 1062944631225090188) (lf 8265105231896812109908) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9003002018649834291348) (lf 1130517867491098672) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3490073) (lf 7010528450110397169700) (lf 3490073) (lf 3490073))) (node (node (lf 647199) (lf 116561118134312) (lf 647199) (lf 647199)) (node (lf 9076653869361651925142) (lf 1103463281693196296) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690001951) (lf 6124994647185017716744) (lf 53332690001951) (lf 53332690001951)) (lf 3391829)) (node (node (lf 84023517546408279781031942) (lf 11543593050) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12027736546106338197510) (lf 138001058529300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974503) (lf 8191029985643268849676) (lf 1974503) (lf 1974503)) (lf 116557292929064)) (node (node (lf 12013838499) (lf 15033172058) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 134704670638112) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 747680004065984534) (lf 8121147495) (lf 8121147495)) (lf 117654858416139))) (node (node (node (lf 13221601413) (lf 1117009266290393172) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 8855473099850629562452) (lf 11745452199) (lf 11745452199)) (node (lf 135804250415255) (lf 138003608961118) (lf 135804250415255) (lf 135804250415255)) (node (lf 3408169) (lf 8191291207615796346916) (lf 3408169) (lf 3408169))) (node (node (lf 1695919) (lf 116554273030184) (lf 1695919) (lf 1695919)) (node (lf 105565935550622) (lf 134702523547656) (lf 105565935550622) (lf 105565935550622)) (node (lf 53332287299617) (lf 828752500516749320) (lf 53332287299617) (lf 53332287299617)) (lf 3391845)) (node (node (lf 5972959253) (lf 1026926280371372086) (lf 5972959253) (lf 5972959253)) (node (lf 1777863) (lf 1130494776001740822) (lf 1777863) (lf 1777863)) (node (lf 7584178255) (lf 7969903243938975268876) (lf 7584178255) (lf 7584178255)) (lf 105565331185718)) (node (node (lf 125355869642914) (lf 136354877866086) (lf 125355869642914) (lf 125355869642914)) (node (lf 999913480378728646) (lf 1103492970386636836) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 206716307161176) (lf 7969786155846221561878) (lf 206716307161176) (lf 206716307161176)) (lf 1117015861950873696))) (node (node (node (lf 2751602697) (lf 125354795417700) (lf 2751602697) (lf 2751602697)) (node (lf 132504104607889) (lf 9150611998930776129622) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901719) (lf 1103503967650562116) (lf 8120901719) (lf 8120901719)) (node (lf 3473717) (lf 8191246172719034187814) (lf 3473717) (lf 3473717))) (node (node (lf 11879456905) (lf 123152416636968) (lf 11879456905) (lf 11879456905)) (node (lf 14161584323) (lf 1103464381473275916) (lf 14161584323) (lf 14161584323)) (node (lf 6778806307) (lf 909828288926007304) (lf 6778806307) (lf 6778806307)) (lf 3252619)) (node (node (lf 86321998758028) (lf 8412724203990356328502) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829979639883) (lf 1130525562327777302) (lf 58829979639883) (lf 58829979639883)) (node (lf 202317723467824) (lf 999880487445200916) (lf 202317723467824) (lf 202317723467824)) (lf 737291)) (node (node (lf 1035923583015338118) (lf 1117010368217940054) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 132505178579089) (lf 1130511269750145062) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162371) (lf 936849887898239002) (lf 3162371) (lf 3162371)) (lf 10469851176)))) (node (node (node (node (lf 1335429) (lf 100066027978806) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 9150548943038434689100) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972254741) (lf 1130525563669954602) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 936856480001851424) (lf 3244301) (lf 3244301))) (node (node (lf 112710479093893) (lf 100062672109608) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015777091751) (lf 1080987063388291168) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 8190984947447971807240) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293511) (lf 8191327255104513048646) (lf 3293511) (lf 3293511))) (node (node (lf 117108525670533) (lf 116561118855252) (lf 117108525670533) (lf 117108525670533)) (node (lf 15369674949) (lf 1130485979774369812) (lf 15369674949) (lf 15369674949)) (node (lf 56631493189671) (lf 6272559594774731063308) (lf 56631493189671) (lf 56631493189671)) (lf 1278091)) (node (node (lf 14966579351) (lf 13691076684) (lf 14966579351) (lf 14966579351)) (node (lf 121509793849541) (lf 138000520839200) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056419) (lf 8191147083631627206676) (lf 2056419) (lf 2056419)) (lf 963886877550231636))) (node (node (node (lf 4630585349) (lf 126456723374182) (lf 4630585349) (lf 4630585349)) (node (lf 3288719399) (lf 8855401042256591503444) (lf 3288719399) (lf 3288719399)) (node (lf 48934106488855) (lf 1130525564072607792) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293467) (lf 7969786163542802956324) (lf 3293467) (lf 3293467))) (node (node (lf 1187975) (lf 125357211287592) (lf 1187975) (lf 1187975)) (node (lf 136902151184567) (lf 1103466580228128776) (lf 136902151184567) (lf 136902151184567)) (node (lf 123710025162959) (lf 7969669054559328321544) (lf 123710025162959) (lf 123710025162959)) (lf 3359063)) (node (node (lf 819742003734659206) (lf 1117018063457157220) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15503777987) (lf 1130514567077117972) (lf 15503777987) (lf 15503777987)) (node (lf 2040049) (lf 882782497342226444) (lf 2040049) (lf 2040049)) (lf 126452897726504)) (node (node (lf 15235080355) (lf 16107044954) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 1130494776941264932) (lf 5302214727) (lf 5302214727)) (node (lf 974935) (lf 999881586956828694) (lf 974935) (lf 974935)) (lf 1117010364392734806))) (node (node (node (lf 7231862348606289805445) (lf 1035945572509204566) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1450033) (lf 1026938369496268886) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 1130512370872401982) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195179) (lf 7305703377987562766374) (lf 3195179) (lf 3195179))) (node (node (lf 2214731789) (lf 116555346772008) (lf 2214731789) (lf 2214731789)) (node (lf 106115691389105) (lf 1103489669972656136) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212121) (lf 8191093033839028895752) (lf 123710025212121) (lf 123710025212121)) (lf 3359079)) (node (node (lf 1269787) (lf 8412634131997808754742) (lf 1269787) (lf 1269787)) (node (lf 1712325) (lf 134702523662358) (lf 1712325) (lf 1712325)) (node (lf 925775) (lf 6124994653782087483412) (lf 925775) (lf 925775)) (lf 100064618561590)) (node (node (lf 125355869642884) (lf 1035940077366984780) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396716465226540220432) (lf 1103500666968145956) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130777) (lf 936849887629803542) (lf 16712130777) (lf 16712130777)) (lf 1117019160485757030))) (node (node (node (lf 106507) (lf 131951865233514) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 1117010363385987158) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 1103500669249847366) (lf 8120967257) (lf 8120967257)) (node (lf 3408183) (lf 8191291210914331230250) (lf 3408183) (lf 3408183))) (node (node (lf 1812111379) (lf 1080990361923141672) (lf 1812111379) (lf 1812111379)) (node (lf 15235342531) (lf 1130493675819008012) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 7969849198544423469064) (lf 15369789603) (lf 15369789603)) (lf 3449251)) (node (node (lf 120956816359564) (lf 8855464076158700388406) (lf 120956816359564) (lf 120956816359564)) (node (lf 99740291233317385855918090) (lf 1130496975293464602) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 7010501419716539875348) (lf 974947) (lf 974947)) (lf 15435874315)) (node (node (lf 22542605918217) (lf 1035951072483262560) (lf 22542605918217) (lf 22542605918217)) (node (lf 8855446076609906966672) (lf 1103496269055787046) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3227907) (lf 882795691481792544) (lf 3227907) (lf 3227907)) (lf 12886311068))))) (node (node (node (node (node (lf 548871) (lf 126455381196902) (lf 548871) (lf 548871)) (node (lf 1333091880732508168) (lf 126456722964582) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5704933395) (lf 1130525563401519142) (lf 5704933395) (lf 5704933395)) (node (lf 3350935) (lf 792724797103849504) (lf 3350935) (lf 3350935))) (node (node (lf 1269899) (lf 116559775957032) (lf 1269899) (lf 1269899)) (node (lf 303125) (lf 1080987063388209242) (lf 303125) (lf 303125)) (node (lf 136904298930391) (lf 1130522267282505802) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309887) (lf 8191327243009885143088) (lf 3309887) (lf 3309887))) (node (node (lf 14161191059) (lf 1026920782142144566) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 1130500272888872972) (lf 55531042086981) (lf 55531042086981)) (node (lf 195719848542276) (lf 8191246156226359771144) (lf 195719848542276) (lf 195719848542276)) (lf 3219847)) (node (node (lf 6375612447) (lf 14228652116) (lf 6375612447) (lf 6375612447)) (node (lf 113263389532298) (lf 1130512368456482842) (lf 113263389532298) (lf 113263389532298)) (node (lf 679987) (lf 7969732111551181389844) (lf 679987) (lf 679987)) (lf 16644104312))) (node (node (node (lf 1204363) (lf 1278042) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 9150593979034708475980) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307530389) (lf 1103489672657010736) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244303) (lf 972891874627551264) (lf 3244303) (lf 3244303))) (node (node (lf 7527046280383705464964) (lf 737320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 105015642841255) (lf 9150666049822886068324) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832804045) (lf 6493920521460625080328) (lf 14832804045) (lf 14832804045)) (lf 3260747)) (node (node (lf 954848892909928580) (lf 136352328155256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840311429) (lf 1130493676355878932) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007335) (lf 7305577262904345001996) (lf 15504007335) (lf 15504007335)) (lf 10469851143)) (node (node (lf 1297089471455674384) (lf 14227947604) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 8707854109071898132676) (lf 134703328296992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 8191246162823429537812) (lf 1728691) (lf 1728691)) (lf 1117009264881107028))) (node (node (node (lf 4630814725) (lf 112160655884364) (lf 4630814725) (lf 4630814725)) (node (lf 385067) (lf 1008922871877861460) (lf 385067) (lf 385067)) (node (lf 119311441748167) (lf 138001998348358) (lf 119311441748167) (lf 119311441748167)) (node (lf 3309861) (lf 972878685588357156) (lf 3309861) (lf 3309861))) (node (node (lf 1433739) (lf 1008918473160097832) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 1130493675550572552) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269275294) (lf 792708304429383688) (lf 123160269275294) (lf 123160269275294)) (lf 3318163)) (node (node (lf 2214780949) (lf 112162400469046) (lf 2214780949) (lf 2214780949)) (node (lf 14027382981) (lf 1130525562193559572) (lf 14027382981) (lf 14027382981)) (node (lf 16175177901) (lf 999876089398689804) (lf 16175177901) (lf 16175177901)) (lf 100067101958198)) (node (node (lf 2751766563) (lf 136354475212896) (lf 2751766563) (lf 2751766563)) (node (lf 778319) (lf 138001058660388) (lf 778319) (lf 778319)) (node (lf 16712130775) (lf 6494001593950499291158) (lf 16712130775) (lf 16712130775)) (lf 9329000538))) (node (node (node (lf 581639) (lf 10469851226) (lf 581639) (lf 581639)) (node (lf 11216124826914795094032) (lf 8412724221582542372950) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 9076798001593970114710) (lf 1130522266477199422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178801) (lf 909828290939273254) (lf 3178801) (lf 3178801))) (node (node (lf 5435957257) (lf 117654858416168) (lf 5435957257) (lf 5435957257)) (node (lf 12953518256) (lf 1103496267042521096) (lf 12953518256) (lf 12953518256)) (node (lf 123709958095056) (lf 7969759126551875895304) (lf 123709958095056) (lf 123709958095056)) (lf 3342703)) (node (node (lf 711654513434574986) (lf 8486457137089800208438) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14564335753) (lf 1103490770423824406) (lf 14564335753) (lf 14564335753)) (node (lf 876623) (lf 6051225691885624573972) (lf 876623) (lf 876623)) (lf 1080963975187660854)) (node (node (lf 88858040197222780681601030) (lf 116561118314580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16174948559) (lf 1103478676869480486) (lf 16174948559) (lf 16174948559)) (node (lf 2056413) (lf 8191237156723686408214) (lf 2056413) (lf 2056413)) (lf 12886179880)))) (node (node (node (node (lf 286739) (lf 12215091254) (lf 286739) (lf 286739)) (node (lf 10994736874783047434250) (lf 8265096220299510841420) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14430150867) (lf 1130507971483648042) (lf 14430150867) (lf 14430150867)) (node (lf 3178761) (lf 972868784883023904) (lf 3178761) (lf 3178761))) (node (node (lf 1206973497100812292) (lf 126455380754472) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638307581975) (lf 1080990361923141722) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 1103503968992739416) (lf 16711885013) (lf 16711885013)) (node (lf 3195205) (lf 999913478834339920) (lf 3195205) (lf 3195205))) (node (node (lf 14161240211) (lf 14362706006) (lf 14161240211) (lf 14161240211)) (node (lf 11953940561512599404548) (lf 1103490769752735756) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789605) (lf 8191291192222633558024) (lf 15369789605) (lf 15369789605)) (lf 3408255)) (node (node (lf 4228112407) (lf 15302393956) (lf 4228112407) (lf 4228112407)) (node (lf 44535388921925) (lf 1130525562596212762) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007267) (lf 7010510426915794632724) (lf 2007267) (lf 2007267)) (lf 125357211574372))) (node (node (node (lf 1597587) (lf 16107405424) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 1080976068272013388) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 1103492971191943216) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227927) (lf 7969741127546529169444) (lf 3227927) (lf 3227927))) (node (node (lf 385041) (lf 868392) (lf 385041) (lf 385041)) (node (lf 135801968320663) (lf 1117024657037197418) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034775) (lf 8191020976244990836744) (lf 53332690034775) (lf 53332690034775)) (lf 3244369)) (node (node (lf 3691241495) (lf 1117009267364134996) (lf 3691241495) (lf 3691241495)) (node (lf 56630687883331) (lf 1103478675661520916) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 8191020978444014092300) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 12885229575)) (node (node (lf 2886000675) (lf 126458199326806) (lf 2886000675) (lf 2886000675)) (node (lf 8707854107422429315212) (lf 138002265882656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 8191291198819703324692) (lf 2007253) (lf 2007253)) (lf 1035945571099918422))) (node (node (node (lf 13221568645) (lf 1035944472997576788) (lf 13221568645) (lf 13221568645)) (node (lf 11879702699) (lf 8855464092651374805076) (lf 11879702699) (lf 11879702699)) (node (lf 122610110881943) (lf 134704671424600) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260711) (lf 7969885242734605287460) (lf 3260711) (lf 3260711))) (node (node (lf 1695879) (lf 1080976068271767592) (lf 1695879) (lf 1695879)) (node (lf 106115691372719) (lf 1130496974085505032) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018385) (lf 999873890375434248) (lf 53332690018385) (lf 53332690018385)) (lf 3490145)) (node (node (lf 5972959255) (lf 954868686333313078) (lf 5972959255) (lf 5972959255)) (node (lf 14564335815) (lf 1103472078725873686) (lf 14564335815) (lf 14564335815)) (node (lf 1080994217999302828) (lf 8191102043237306908684) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 117659288002646)) (node (node (lf 125905692565667) (lf 136354743648356) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 1130511269615927332) (lf 13893198023) (lf 13893198023)) (node (lf 16577650871) (lf 8191102048734865047574) (lf 16577650871) (lf 16577650871)) (lf 123154362876000))) (node (node (node (lf 1630343) (lf 123155772162144) (lf 1630343) (lf 1630343)) (node (lf 106114751766673) (lf 9150593984532266614870) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401685) (lf 1103492972534120516) (lf 5973401685) (lf 5973401685)) (node (lf 3309873) (lf 7969876236634862157862) (lf 3309873) (lf 3309873))) (node (node (lf 9731940489) (lf 125351037190184) (lf 9731940489) (lf 9731940489)) (node (lf 5033746499) (lf 1130525561388253192) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 7969786148149640167432) (lf 6913040483) (lf 6913040483)) (lf 3359091)) (node (node (lf 86871821664394) (lf 9150548930943806783542) (lf 86871821664394) (lf 86871821664394)) (node (lf 1663051) (lf 1130517865746268182) (lf 1663051) (lf 1663051)) (node (lf 13503521123394619293742) (lf 101165002129428) (lf 13503521123394619293742) (lf 13503521123394619293742)) (lf 14227767307)) (node (node (lf 100617059360931) (lf 1035945574925123670) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027432081) (lf 1103486373450989606) (lf 14027432081) (lf 14027432081)) (node (lf 137455329968348) (lf 8191327228716233981974) (lf 137455329968348) (lf 137455329968348)) (lf 123155772080168)))) (node (node (node (node (lf 1106053) (lf 100066027847734) (lf 1106053) (lf 1106053)) (node (lf 95669055742090) (lf 9150539935839179931724) (lf 95669055742090) (lf 95669055742090)) (node (lf 14430134419) (lf 1130514568553513002) (lf 14430134419) (lf 14430134419)) (node (lf 3326217) (lf 114361557975072) (lf 3326217) (lf 3326217))) (node (node (lf 112710479126669) (lf 105565330522152) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512780695877238806) (lf 9150612004428334268512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 7453115184498247565320) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211591) (lf 8191327254005001420868) (lf 3211591) (lf 3211591))) (node (node (lf 172037) (lf 1409130) (lf 172037) (lf 172037)) (node (lf 125908377182403) (lf 1130517865075179532) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 666609712812425228) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 11544002695)) (node (node (lf 12819095707) (lf 16644571256) (lf 12819095707) (lf 12819095707)) (node (lf 1495239061920104460) (lf 137999849668640) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023651) (lf 7969741118750436147220) (lf 2023651) (lf 2023651)) (lf 136352327852152))) (node (node (node (lf 872488965) (lf 12886179930) (lf 872488965) (lf 872488965)) (node (lf 1062946280693858444) (lf 8412679184486756958292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1761367) (lf 1103500667773452336) (lf 1761367) (lf 1761367)) (node (lf 3162395) (lf 828759099465662500) (lf 3162395) (lf 3162395))) (node (node (lf 647215) (lf 117660629778472) (lf 647215) (lf 647215)) (node (lf 9076626847213796245654) (lf 1130484879457419272) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338079) (lf 6493929528659879837704) (lf 6510338079) (lf 6510338079)) (lf 3424597)) (node (node (lf 100615985488019) (lf 1026943871886327904) (lf 100615985488019) (lf 100615985488019)) (node (lf 12027736550504384708614) (lf 1130507970007253012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2040039) (lf 7453178237092054122508) (lf 2040039) (lf 2040039)) (lf 117656804573224)) (node (node (lf 15235063971) (lf 15301640282) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 138003205521440) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 101165136347158) (lf 8121147479) (lf 8121147479)) (lf 1080981565829988359))) (node (node (node (lf 11074183301) (lf 117658213892182) (lf 11074183301) (lf 11074183301)) (node (lf 12819226795) (lf 1080980466318524500) (lf 12819226795) (lf 12819226795)) (node (lf 122609976631495) (lf 1103489673596534846) (lf 122609976631495) (lf 122609976631495)) (node (lf 3457321) (lf 8191327236412815376420) (lf 3457321) (lf 3457321))) (node (node (lf 7600842271574581133446) (lf 1008922871206674472) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105565935485086) (lf 138001058430984) (lf 105565935485086) (lf 105565935485086)) (node (lf 1585320401457315920) (lf 7231862342004387381256) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457381)) (node (node (lf 5972860937) (lf 1035933479626129462) (lf 5972860937) (lf 5972860937)) (node (lf 14564253833) (lf 1130496975025029142) (lf 14564253833) (lf 14564253833)) (node (lf 7584178223) (lf 8191327223218675843084) (lf 7584178223) (lf 7584178223)) (lf 918834388602028086)) (node (node (lf 1026915284114751620) (lf 16107044970) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 1130514568150859812) (lf 1712209) (lf 1712209)) (node (lf 25233924214) (lf 8191147084731138834454) (lf 25233924214) (lf 25233924214)) (lf 1035953267681312868))) (node (node (node (lf 9740061023700435124228) (lf 1080989265364385892) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 864788446912544912) (lf 1035945569153761366) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769429) (lf 1130514570432561222) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506485) (lf 7969930279830390702118) (lf 3506485) (lf 3506485))) (node (node (lf 14026940553) (lf 1117015860944044072) (lf 14026940553) (lf 14026940553)) (node (lf 15235326147) (lf 1130485979237498892) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 936849886690279432) (lf 7181492323) (lf 7181492323)) (lf 3375481)) (node (node (lf 120956816408724) (lf 8486511180285328752694) (lf 120956816408724) (lf 120956816408724)) (node (lf 58829979607107) (lf 137999044313114) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177905) (lf 6125057704176870785044) (lf 16175177905) (lf 16175177905)) (lf 1138778)) (node (node (lf 1035927981061849222) (lf 125357211287642) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16175079633) (lf 1103490771497566246) (lf 16175079633) (lf 16175079633)) (node (lf 3187075) (lf 747687700647411744) (lf 3187075) (lf 3187075)) (lf 131951865233448)))) (node (node (node (node (lf 1597573) (lf 1080963976596946998) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 1035940071327088716) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522516036) (lf 134702523875376) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293453) (lf 972885277557686304) (lf 3293453) (lf 3293453))) (node (node (lf 112711552835717) (lf 1080963973643681832) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091735) (lf 1035953265735155812) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 5534689829625983565832) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3342663) (lf 8191291228506517274698) (lf 3342663) (lf 3342663))) (node (node (lf 85771907383428) (lf 117660630483030) (lf 85771907383428) (lf 85771907383428)) (node (lf 14295801989) (lf 1130488178797658132) (lf 14295801989) (lf 14295801989)) (node (lf 7986798663) (lf 6493920523659648335884) (lf 7986798663) (lf 7986798663)) (lf 12886179847)) (node (node (lf 14966841503) (lf 131955086458956) (lf 14966841503) (lf 14966841503)) (node (lf 112713566560397) (lf 16443179040) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 972878684514615316) (lf 2056403) (lf 2056403)) (lf 1026937272333533268))) (node (node (node (lf 1409392645) (lf 12886179946) (lf 1409392645) (lf 1409392645)) (node (lf 4228259887) (lf 9150548947436481200212) (lf 4228259887) (lf 4228259887)) (node (lf 47834326425623) (lf 134702926594110) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178785) (lf 855785095276511268) (lf 3178785) (lf 3178785))) (node (node (lf 1302673) (lf 126456722931752) (lf 1302673) (lf 1302673)) (node (lf 12886417590) (lf 1130488177992351752) (lf 12886417590) (lf 12886417590)) (node (lf 123710025162911) (lf 8191029983444245594120) (lf 123710025162911) (lf 123710025162911)) (lf 3424599)) (node (node (lf 963857191810515078) (lf 126455380787302) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14430101703) (lf 1103496267847827476) (lf 14430101703) (lf 14430101703)) (node (lf 136355549855972) (lf 891789696731185164) (lf 136355549855972) (lf 136355549855972)) (lf 126450682626059)) (node (node (lf 12013887651) (lf 125359358771296) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 1130496975964553252) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 6125057705276382412822) (lf 7986798679) (lf 7986798679)) (lf 126452897726554))) (node (node (node (lf 1105927) (lf 117658214023254) (lf 1105927) (lf 1105927)) (node (lf 62125695639569) (lf 1035945568885227606) (lf 62125695639569) (lf 62125695639569)) (node (lf 8191327264458147414166) (lf 1130514569895690302) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3244331) (lf 7969786164642314584102) (lf 3244331) (lf 3244331))) (node (node (lf 3288473613) (lf 1080980466318344232) (lf 3288473613) (lf 3288473613)) (node (lf 106115624272048) (lf 1130511267736879112) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212113) (lf 828753600028393480) (lf 123710025212113) (lf 123710025212113)) (lf 3408231)) (node (node (lf 1270031589404983306) (lf 8486421108292781178934) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14027366537) (lf 138001058545686) (lf 14027366537) (lf 14027366537)) (node (lf 925743) (lf 6493929535256949604372) (lf 925743) (lf 925743)) (lf 1008906381149601846)) (node (node (lf 1368103) (lf 112163071803468) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298487312) (lf 1103503965503078436) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130745) (lf 972878684648833046) (lf 16712130745) (lf 16712130745)) (lf 131948912394251))) (node (node (node (lf 221195) (lf 136349911810154) (lf 221195) (lf 221195)) (node (lf 450611) (lf 9150666042126304673878) (lf 450611) (lf 450611)) (node (lf 123709622509781) (lf 1130522267014070342) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522871) (lf 972878686393663536) (lf 3522871) (lf 3522871))) (node (node (lf 1812127763) (lf 131948912394280) (lf 1812127763) (lf 1812127763)) (node (lf 14161633475) (lf 1103473177566429196) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 7453367386077380771848) (lf 15504007363) (lf 15504007363)) (lf 3473785)) (node (node (lf 1302559) (lf 1035927976967716918) (lf 1302559) (lf 1302559)) (node (lf 99740291233317385788735498) (lf 1130500273828397082) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 7231862348601457147924) (lf 974931) (lf 974931)) (lf 868359)) (node (node (lf 26940786663433) (lf 123158188081248) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 1130517866820010022) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 891802890870751264) (lf 3252619) (lf 3252619)) (lf 112161730035788))))) (node (node (node (node (node (lf 155659) (lf 11544002666) (lf 155659) (lf 155659)) (node (lf 1333091880732491784) (lf 1080990367291932774) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6107619411) (lf 1103478677137915946) (lf 6107619411) (lf 6107619411)) (node (lf 3482023) (lf 101166210138144) (lf 3482023) (lf 3482023))) (node (node (lf 1400971) (lf 11543461928) (lf 1400971) (lf 1400971)) (node (lf 169328146415636) (lf 1117015860944044122) (lf 169328146415636) (lf 169328146415636)) (node (lf 16711885015) (lf 1130525565817438282) (lf 16711885015) (lf 16711885015)) (node (lf 3350935) (lf 999907981276201030) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 1035927981396901942) (lf 10403111059) (lf 10403111059)) (node (lf 46734412128261) (lf 134702523580428) (lf 46734412128261) (lf 46734412128261)) (node (lf 195719848542244) (lf 7674755336560062316552) (lf 195719848542244) (lf 195719848542244)) (lf 3416479)) (node (node (lf 2080595991) (lf 14362869846) (lf 2080595991) (lf 2080595991)) (node (lf 112163810721930) (lf 1130514567479771162) (lf 112163810721930) (lf 112163810721930)) (node (lf 1666396739890462770) (lf 8191093040436098662420) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 16643981323))) (node (node (node (lf 1335435) (lf 15302099044) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 9150611993433217990732) (lf 130304007577765) (lf 130304007577765)) (node (lf 117112149942421) (lf 1130511270421233712) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 999917870841004064) (lf 3260687) (lf 3260687))) (node (node (lf 7527046286980775231620) (lf 15033172008) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642841239) (lf 1080990361923174502) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832803997) (lf 828743704423596040) (lf 14832803997) (lf 14832803997)) (lf 3391821)) (node (node (lf 116558702747780) (lf 1008922876307046484) (lf 116558702747780) (lf 116558702747780)) (node (lf 125908377182341) (lf 1103473178103300116) (lf 125908377182341) (lf 125908377182341)) (node (lf 16577781959) (lf 7453151215494289850380) (lf 16577781959) (lf 16577781959)) (lf 100064618266664)) (node (node (lf 1335331) (lf 131955623329876) (lf 1335331) (lf 1335331)) (node (lf 8117504253868195217548) (lf 138001863180320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224480056518695862450) (lf 7674755343157132083220) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 117656804606038))) (node (node (node (lf 9463472261) (lf 963886878959517780) (lf 9463472261) (lf 9463472261)) (node (lf 4228243495) (lf 8855446078252865290324) (lf 4228243495) (lf 4228243495)) (node (lf 119311441748119) (lf 138002266783818) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162407) (lf 999900283352629284) (lf 3162407) (lf 3162407))) (node (node (lf 1695883) (lf 1026932871938015272) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 1103473177297993736) (lf 16644571321) (lf 16644571321)) (node (lf 1008928926440472734) (lf 101164196823048) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3375457)) (node (node (lf 1543675913) (lf 126456051843126) (lf 1543675913) (lf 1543675913)) (node (lf 14564253893) (lf 1130488178931875862) (lf 14564253893) (lf 14564253893)) (node (lf 15906676941) (lf 8191093036038052151308) (lf 15906676941) (lf 15906676941)) (lf 1409163)) (node (node (lf 6778298403) (lf 126459138850916) (lf 6778298403) (lf 6778298403)) (node (lf 14027448523) (lf 1103486373316771876) (lf 14027448523) (lf 14027448523)) (node (lf 16712130743) (lf 828753600967917590) (lf 16712130743) (lf 16712130743)) (lf 136348502523994))) (node (node (node (lf 1122439) (lf 131951865233498) (lf 1122439) (lf 1122439)) (node (lf 106114751783085) (lf 8486511197877514797142) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1130525565012131902) (lf 1777753) (lf 1777753)) (node (lf 3211569) (lf 936849888703545382) (lf 3211569) (lf 3211569))) (node (node (lf 3288604689) (lf 1080981565829988392) (lf 3288604689) (lf 3288604689)) (node (lf 1597507) (lf 1130517864806744072) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 8191120055436793167880) (lf 123709958062288) (lf 123709958062288)) (lf 3408241)) (node (node (lf 711654513434574986) (lf 8855392018564662329398) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1712265) (lf 1130512368188047382) (lf 1712265) (lf 1712265)) (node (lf 876591) (lf 7969687075554907602964) (lf 876591) (lf 876591)) (lf 1116992772206690358)) (node (node (lf 88859811084653856798556166) (lf 1117009268706312276) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 132506252353743) (lf 1130500274633703462) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007277) (lf 8191246163922941165590) (lf 2007277) (lf 2007277)) (lf 112160655638568)))) (node (node (node (node (lf 548883) (lf 918834390011314230) (lf 548883) (lf 548883)) (node (lf 1342130966160039946) (lf 8412670172889455689804) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14295916739) (lf 1103489672254357546) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 999892582073188384) (lf 3227913) (lf 3227913))) (node (node (lf 9887797105876965343236) (lf 11543593000) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 65425170161703) (lf 131948912394330) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 1130525566756962392) (lf 16711950553) (lf 16711950553)) (node (lf 3227973) (lf 999917876880851032) (lf 3227973) (lf 3227973))) (node (node (lf 7748434236364146507923) (lf 15033794656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14295802051) (lf 1130512367516958732) (lf 14295802051) (lf 14295802051)) (node (lf 15906676933) (lf 8191327221019652587528) (lf 15906676933) (lf 15906676933)) (lf 3506559)) (node (node (lf 6375596055) (lf 15436611686) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921869) (lf 134701180551200) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007251) (lf 7231871355800711905300) (lf 2007251) (lf 2007251)) (lf 126456723202150))) (node (node (node (lf 1597603) (lf 16644276344) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 1117004865827848268) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 1130514568956166192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277079) (lf 8191102056431446442020) (lf 3277079) (lf 3277079))) (node (node (lf 647185) (lf 16107044904) (lf 647185) (lf 647185)) (node (lf 7010591510958326464662) (lf 1103458883646619656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338139) (lf 675614713043927048) (lf 6510338139) (lf 6510338139)) (lf 3342673)) (node (node (lf 5838725143) (lf 1026938374328189014) (lf 5838725143) (lf 5838725143)) (node (lf 56630687948871) (lf 1130500273425743892) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 675616912067182604) (lf 1892581) (lf 1892581)) (lf 12886007848)) (node (node (lf 11208532131) (lf 14362165334) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898083468) (lf 134704133701664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 8191327227616722354196) (lf 2023543) (lf 2023543)) (lf 1035945568885194763))) (node (node (node (lf 10000375941) (lf 116558702395476) (lf 10000375941) (lf 10000375941)) (node (lf 11879702695) (lf 9150611997831264501844) (lf 11879702695) (lf 11879702695)) (node (lf 135804250415303) (lf 138003206307928) (lf 135804250415303) (lf 135804250415303)) (node (lf 3309863) (lf 8191246171619522560036) (lf 3309863) (lf 3309863))) (node (node (lf 1433759) (lf 1117004865827602472) (lf 1433759) (lf 1433759)) (node (lf 106115691372703) (lf 1103478674856214536) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 6125057697579801018376) (lf 53332690018337) (lf 53332690018337)) (lf 3514795)) (node (node (lf 5972877321) (lf 963875885588070454) (lf 5972877321) (lf 5972877321)) (node (lf 1712327) (lf 1130493676490096662) (lf 1712327) (lf 1712327)) (node (lf 7584178279) (lf 8191147079233580695564) (lf 7584178279) (lf 7584178279)) (lf 11543461895)) (node (node (lf 125905692565637) (lf 15435907174) (lf 125905692565637) (lf 125905692565637)) (node (lf 14966972619) (lf 1103490771363348516) (lf 14966972619) (lf 14966972619)) (node (lf 1117028512710705334) (lf 7969759134248457289750) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 123152416636939))) (node (node (node (lf 1122313) (lf 1080987066341130336) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 8486529212276024311894) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769431) (lf 1103496271069052996) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375413) (lf 8191237165519779430438) (lf 3375413) (lf 3375413))) (node (node (lf 11879456909) (lf 7114276904) (lf 11879456909) (lf 11879456909)) (node (lf 13356277955) (lf 1103463281961631756) (lf 13356277955) (lf 13356277955)) (node (lf 7181475939) (lf 882806691161735176) (lf 7181475939) (lf 7181475939)) (lf 3391859)) (node (node (lf 86322065875085) (lf 1035927976699183158) (lf 86322065875085) (lf 86322065875085)) (node (lf 50032947060803) (lf 1103500666028621846) (lf 50032947060803) (lf 50032947060803)) (node (lf 1974385) (lf 936830091722489876) (lf 1974385) (lf 1974385)) (lf 14362402902)) (node (node (lf 127005875298467) (lf 117660629942358) (lf 127005875298467) (lf 127005875298467)) (node (lf 132506252353741) (lf 1130507971215212582) (lf 132506252353741) (lf 132506252353741)) (node (lf 778303) (lf 101165404782618) (lf 778303) (lf 778303)) (lf 125354795368488)))) (node (node (node (node (lf 1138821) (lf 1008906382558887990) (lf 1138821) (lf 1138821)) (node (lf 94569476931722) (lf 963882476483821644) (lf 94569476931722) (lf 94569476931722)) (node (lf 1744981) (lf 1130517867088445482) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 118759604551712) (lf 3178765) (lf 3178765))) (node (node (lf 112711552868493) (lf 918834384642424872) (lf 112711552868493) (lf 112711552868493)) (node (lf 101717107957927) (lf 1035951066711900256) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275482) (lf 7674476113383164837896) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227975) (lf 7674755370644922777670) (lf 3227975) (lf 3227975))) (node (node (lf 696341) (lf 16107536496) (lf 696341) (lf 696341)) (node (lf 14295867589) (lf 1130525561656688652) (lf 14295867589) (lf 14295867589)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (lf 100066028216374)) (node (node (lf 14966579355) (lf 116561923440716) (lf 14966579355) (lf 14966579355)) (node (lf 114912724082885) (lf 138000118136864) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 8191102047635353419796) (lf 2023635) (lf 2023635)) (lf 1026932874287022156))) (node (node (node (lf 1409359877) (lf 123158188490848) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 8486466160781729382484) (lf 1433647) (lf 1433647)) (node (lf 52232775721031) (lf 1130522265537675312) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195163) (lf 7010555471708161441828) (lf 3195163) (lf 3195163))) (node (node (lf 81605370723245044590002182) (lf 12885639208) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651826838) (lf 1103464381204840456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087639) (lf 828744803935240200) (lf 6376087639) (lf 6376087639)) (lf 3473749)) (node (node (lf 118209782145171) (lf 1117015864433901664) (lf 118209782145171) (lf 118209782145171)) (node (lf 12027736550504854511622) (lf 1103490770289606676) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1974501) (lf 747674506507845644) (lf 1974501) (lf 1974501)) (lf 123154362794024)) (node (node (lf 11476983971) (lf 15435874394) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 138003608223776) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 891795194289324054) (lf 8121147447) (lf 8121147447)) (lf 1080981567373705302))) (node (node (node (lf 13221666949) (lf 1008923974744932438) (lf 13221666949) (lf 13221666949)) (node (lf 12819226791) (lf 1117009263874359380) (lf 12819226791) (lf 12819226791)) (node (lf 135804653068487) (lf 1130511271360757822) (lf 135804653068487) (lf 135804653068487)) (node (lf 3522857) (lf 828755801064947750) (lf 3522857) (lf 3522857))) (node (node (lf 1187857) (lf 1026937269984591912) (lf 1187857) (lf 1187857)) (node (lf 864796144030826654) (lf 1103486371437723656) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585320401457315872) (lf 7305649318299359805448) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506533)) (node (node (lf 5972959241) (lf 105565330948150) (lf 5972959241) (lf 5972959241)) (node (lf 1630345) (lf 1103478675795738646) (lf 1630345) (lf 1630345)) (node (lf 925799) (lf 675621310113693716) (lf 925799) (lf 925799)) (lf 954863185621057590)) (node (node (lf 125355399856260) (lf 16643981418) (lf 125355399856260) (lf 125355399856260)) (node (lf 62128917192781) (lf 1103496268921569316) (lf 62128917192781) (lf 62128917192781)) (node (lf 206716307161176) (lf 882806692101259286) (lf 206716307161176) (lf 206716307161176)) (lf 1080989263955099748))) (node (node (node (lf 79174032212100) (lf 126454307045478) (lf 79174032212100) (lf 79174032212100)) (node (lf 1080961229026328720) (lf 8855473100950141190230) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510288981) (lf 1103496271203270726) (lf 6510288981) (lf 6510288981)) (node (lf 3522869) (lf 8191291208715307974694) (lf 3522869) (lf 3522869))) (node (node (lf 14027202705) (lf 1035953265466703912) (lf 14027202705) (lf 14027202705)) (node (lf 13624729795) (lf 1130488178260787212) (lf 13624729795) (lf 13624729795)) (node (lf 15504023779) (lf 972878683709308936) (lf 15504023779) (lf 15504023779)) (lf 3408249)) (node (node (lf 120956816408716) (lf 8855446061760190873654) (lf 120956816408716) (lf 120956816408716)) (node (lf 99739700883462732043010058) (lf 1130493676758532122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16174948529) (lf 6493992585651732906004) (lf 16174948529) (lf 16174948529)) (lf 15301640203)) (node (node (lf 1035927981531652230) (lf 12885770330) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101206673) (lf 1130512369261789222) (lf 15101206673) (lf 15101206673)) (node (lf 3195139) (lf 792723697592205344) (lf 3195139) (lf 3195139)) (lf 100067102130230)))) (node (node (node (node (lf 1204359) (lf 1573020) (lf 1204359) (lf 1204359)) (node (lf 130304007577771) (lf 112157300310092) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531272257522515988) (lf 138001058758704) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326221) (lf 999906875724562464) (lf 3326221) (lf 3326221))) (node (node (lf 112711552966797) (lf 1572904) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505339063) (lf 8855473108646722584676) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 666607513789169672) (lf 15101305045) (lf 15101305045)) (node (lf 3162443) (lf 8191327257303536304202) (lf 3162443) (lf 3162443))) (node (node (lf 954848892909928580) (lf 123158188621920) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15369543813) (lf 134700106776596) (lf 15369543813) (lf 15369543813)) (node (lf 6912794663) (lf 828743704692031500) (lf 6912794663) (lf 6912794663)) (lf 116558702633044)) (node (node (lf 999903581552459926) (lf 117661971955796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130305886871693) (lf 16845832224) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 7453367392674450538516) (lf 2056371) (lf 2056371)) (lf 1035944471588290644))) (node (node (node (lf 2483134469) (lf 136352328024184) (lf 2483134469) (lf 2483134469)) (node (lf 401455) (lf 1117009263874228308) (lf 401455) (lf 401455)) (node (lf 52232641372183) (lf 138001461477438) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277089) (lf 882806693040783396) (lf 3277089) (lf 3277089))) (node (node (lf 1433745) (lf 12885770280) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 134699301470216) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269340878) (lf 828747002958528520) (lf 123160269340878) (lf 123160269340878)) (lf 3359067)) (node (node (lf 963870385950048390) (lf 1080990365949755494) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 15503843527) (lf 1130517865612050452) (lf 15503843527) (lf 15503843527)) (node (lf 7181262891) (lf 909804095509102604) (lf 7181262891) (lf 7181262891)) (lf 9329000488)) (node (node (lf 15235113123) (lf 126458870415456) (lf 15235113123) (lf 15235113123)) (node (lf 647243) (lf 1103478676735262756) (lf 647243) (lf 647243)) (node (lf 7986798647) (lf 6493992586751244533782) (lf 7986798647) (lf 7986798647)) (lf 7114276871))) (node (node (node (lf 73735) (lf 1080981568782991446) (lf 73735) (lf 73735)) (node (lf 1369121227842846736) (lf 117654858448982) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9076798002144061571222) (lf 1103496270666399806) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260715) (lf 855785095410728998) (lf 3260715) (lf 3260715))) (node (node (lf 5435957261) (lf 1117009263874179112) (lf 5435957261) (lf 5435957261)) (node (lf 106115624272048) (lf 1103490769484300296) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025179345) (lf 7305658325498614562824) (lf 123710025179345) (lf 123710025179345)) (lf 3391851)) (node (node (lf 10404368998033136959498) (lf 918834386655871030) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1777861) (lf 1103486372377247766) (lf 1777861) (lf 1777861)) (node (lf 876647) (lf 828744804740546580) (lf 876647) (lf 876647)) (lf 1026920779659116598)) (node (node (lf 56627600613411) (lf 1080976073640771660) (lf 56627600613411) (lf 56627600613411)) (node (lf 12396716473473078771728) (lf 1130525563267301412) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16711884985) (lf 999900282413105174) (lf 16711884985) (lf 16711884985)) (lf 1117024658043895920))) (node (node (node (lf 352267) (lf 1117024659453182064) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 1026943867054456922) (lf 12282388643) (lf 12282388643)) (node (lf 14564384981) (lf 1130525565549002822) (lf 14564384981) (lf 14564384981)) (node (lf 3211583) (lf 8191237171017337569328) (lf 3211583) (lf 3211583))) (node (node (lf 10134659219) (lf 136347495776296) (lf 10134659219) (lf 10134659219)) (node (lf 15235375299) (lf 1130494775330652172) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7674728314962298044424) (lf 15504007331) (lf 15504007331)) (lf 3506553)) (node (node (lf 2214846491) (lf 8855473083357955145782) (lf 2214846491) (lf 2214846491)) (node (lf 113263389532354) (lf 138001058578458) (lf 113263389532354) (lf 113263389532354)) (node (lf 974899) (lf 7305649324896429572116) (lf 974899) (lf 974899)) (lf 1106026)) (node (node (lf 26940786647049) (lf 1035953271506518116) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 1103500667102363686) (lf 5839167571) (lf 5839167571)) (node (lf 3285391) (lf 936838887815544864) (lf 3285391) (lf 3285391)) (lf 11544002650))))))
set_option maxRecDepth 524288 in
private def p31075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dc19986251f3b1bcc34b4f9b80c601945fb4f99847e3e642b889d09f332ff463c8f950786193c301869b06660cdc176843519060f3c2644f97834e08627cac1ad03cd3e4e6158f918a3e0bb419c4f3581063cd27c7c2ed087e0ce27c6c51f06653e2e78682551f1300ac10c4f8784aa08627c2c45909913e0e1df83c31f0330bc76c8c2a9eff14fc176849306f93df649f855f12813dd676c8c7e8fff03e407e8f4116f5001600287ff04ae01ac17282d105aa0aac05e8b5d173e3dd40a2807700922cca7b9c0eb07723dca7b7cf6f016d3dee046825f1edb1864333c7050ccd3dae02480769e2b02241e380d48fff3d54795825700d6179414d8f1d05b207c406180d102fa06740ca801b005e069c0d7817707123dac78a8b7d18761ffc6174f1580c23dec499806117aa3c547b64f7b8bca05dc5bd8c1518361ffe24987fe9ed706640618f2b1ed62d52503ca090abe281a7bcc62d1eef1bcc3124f7595aa3d760a58b9e800b095c00281af00a201ac7ae4f5b835e3d6a7b9c0b70ae23dbe3148f5f84c619b6301866c9e97000c1994c1f8a7e2da2592c07d00fe2dea3a7c0eb01c62b9a054c05103a1001612b8f5f000a095c03580bd03321d3c05481f105363cc460f474f80d62d3c5c8814502962c94562804f00ed02a60cc80bd01522e6c5ac814b15a20dee023806b00ed02a612b80831ece00141bd81ab032a06640ce817d01a2178c117806b0e9e3d2c04180a901ce03ac4998bb11e6a2eb27b4c43f02653d2e122807f1e9619942fa862116ba314c03083c5016d3d2e122808304c215c45ae8c4b00c224cc79a8c46978b095c035874f853607c21bdc25700d607c414d8c0a800b178c12b80831ece08bc00d802b005e3d043a78bc5017a03440be819d014a0e241c5800503323da2002c02b1e82069c00d85e304ae3d9c117806b00fe09147b78061000a3c545be8c3b185e03f41e284930a7e0dec7a5815e9ee31b8c31c4f1583fe24cc03b8ae29267091403f83bf0a7e24cc106865b0bf2188c05b80e716ea124c5db400597822ddc5c88bdf17aa03f40738004978b095c03582d905363c5403b8bc5183f307c0ff8ad49edf178c12b8f67045e3dac16c829b05562d727b5c02b1e8200bc068819d03320e245a38b6916e614fc24989329ed33da45aa474f8bc6095c0418f67045e1d3c0f7888c9e2b02f478a488d911e157c446474f80563d04017801b0bc6095c0418f67045e3c7416c80a501a205f40ce819907160e247b58b5916aa2d2c5b98b4716d208fc03f80e7078a124c3a78f249ed7178c11780611ed23dac7b6c24500fe30bc5d68c8701ce0f147924f6b8a7e223a7b4cb9718122dec60d8c1501ce08fc03e80fd000b0f1424980049ecf06dc10c4f6585b60a6c1684f6385123b4a7b0c23b00c63c927afc2d905aa0a6c1724f399e72191a7aec1f31eb714bc0eb4ed384be3b4c0f24f598e06191a7abc7050c6d3d562f18231046a021c12a8f509ea708d47a8c1b104313d3e38186929e9b0ed4032818b016e188431285f50bfa1aa434b83d9095a0cc2352c6370bff1c14311400582be18dc31c85f90bfe188c35280b7000a0dda7a5c6390dc61a92790c0b71e4218f27a4c08502d13d1e1688f4585b209441724f1f8b3e164c034806b056a3c7a7a1c0ed00ed3d060ca8f0c9e7f03fc09d4f3d8c5e3cee371864c9e731c0c3064f378e161bb2795c0871e553cd61cc83849d9302247644f338c06193a798c04700ed1b7e38386de9e5f0a7409d4f2d8c9e02dc30186289e57095410a41d383a6006c0ed4f27810a3c9a794c1ad03c93c9e083816c9e4b097c791c0b70cca3c8638186209e3f032406582d89e3b02f405f82d89e3701ac78cc2570dd306bc0f846078c0e1ba278bc0bf01e63c5617282d49e27178c2cd858b0096013428a4f11803a00bc0e84f0f8bca16742c5831b08553c36042816c85a716c42ea42d185a6033c168467d8b5a0c5c252842a8c17182c33e4f0b8b5a12042f04f09837206ec2d34eed89523bb2304c41f0d72175c30486fe9e0f02541d74f058b6217c2781c6f70ce31c1c3384f018b8e16a415d85e09dff16c42eb4efd9d9a00c233cc70b0cf13bee26a86b30e0e1b2277cc401083d1bc637885868d6b1bec35a46338c1218ca35fc70b0d7d3bde35886bb8e161aea77aceef0b4d3bce1718ef184e609ac06a4eef805600b42804eed812a05da775c5c108e23ba609884429dcf094c1094ee5894a151c19083a49dc70c2c009868b0e0617ca770c5d309aa1b2e37c86fb0d95043e22c8455021d3b7e0338edd81e601da76dc10302390e0617b83809db302241e682f707113b5e08e802b03ad3b561308ed38c8e1c0c3324ed18d32149e371862e8a47148c29385a69d9f031c06680309d9b06cc0da85a69d9702245768ec9879e0e22763c5c5097d3b166d78d6308763692761c06700ed3b0625083ae9d7f152c2f64ebd87b23aee3498eb98e061aa21c0c089079a0e02231c59308be26ba22ec4630b2e117275bc5e509d13ace571849315d9130e04482f11d6512fe26180d1097d3ad61e584c49d670e5c1e383809d63152c2ce858f1d5f12a42f64ead8baa141c755c6f70da71c1c3694ea987c60fdc06a4ea78e161c22752c5b508e6175a0b3c10d02cd155620784110061154e2a98555016d3a8e25684070929) (ReplayFast.packedGroup 6 0x2e8a78ec9b90b3a0404786819718ce12dc25789af08c6270424282c28cb307e45e440919e8e252416888ad0f061dfc32c80911e3317940ba882a8cb3178c7978b7f20162df478c8b7703f219645bc822f04ae3d9a78ccf2f20162df478e8f1900aa2de40fe80771579402e16d82d09e8f3d1c0ca8b7e82d302140b681690bca00ac00c810103a208940bd407980f22f9a360c7070d81024679382db1e823c7400c8077201604b47fb809115a1402e5a5900b02a22ae2446cb1d16ea05140a88b47157a012c446501189ae1b2c2eb46f98df61be2807c629016d40365c08f2716c1402e80581991e4e0a7409d80ff1639402e5a38f2f163540265ae90079e4e2dfa359c7070d65401610c8c0ca0072de45c0859f0b262d1c15c828d1291400616d8b7e9fff16ec25885f09ffb0efc62e4ffb832a0b62793c1931e4d3fe6042810102de05aa7fbc14b028e2c827f4c70b0e123c127b4cf6911013df65bd853f170d3da612d80050cb22fac0fe8f6915a93c5e05e8f169ed3096c2cd85930bc60d9c2bc8c4b06ae15c42968f7c9d673acc55e47ff80c2306c60987ff031e3da232cc25b0cb201e27ebc4b716e53f160cc829d05b13cbe0808f409dab01a40cc8f2e8cb3096c32686591daa05f4786802d010a3c9c48a81dd1e56166c2c985e3126614fc2a8855f1f8a3b641c483c70a5a15e449f4fc5975a06045b44ed580ce05f476a80191e5e2f3276ac0671da92236033888c9dab2f34446c29d1e3a01da32cc9150c9a05f411d81dd00c63cac2cd8593126614fc4468bcd1e1a00ac00c81d11fb219625e6cfc5168e05fc5a5488d9e561934499853f02fa07742cd8593053a3c9c16c80d3179a062c0bf8bb71582132422c81fd11192f360ee859b0b262af45c381fd1db22236296888c926705f45cb817f03022dec7938b548cb3223428b852d0aa23b6476a464d84b602422fec0630c4e193405b856903d517e610680b70bfe196a2fac7030cb1024603c8fd100c608fc002859b0b263f5c07385f91fd23fdc04080b70c4217d430b83570a5a17f40198047009601347aa888d03f22bec5e68391012117f600285930b363f5c2fc80791fa23fa47fb806301ce08fc04080b706ae14b431285fd0c96019c2f1859d0b1601dc05e80bf01823c7407680f505aa0a247aa857905763cac1b4853d06c2118428a84c903a200ac0d38f4103d6147c4998c129fef17e47eb80791fa20d5c03380050bca178c2cd85930a5a0d9c2bc8ff71ff202241c48385003a0bc47a183ae9ff32da40a6836919093fde03380c101a2034c03b82d905aa3c4c15d853c9fd316742c983b107720efc1e283c31fd231fc63c819d0992131426f84609fd33b647f44feb87860efc1dc83b107323d2c7f4c351190517e67eb80791fa23fa42fc83bf07861c922fcc0791fa23f5c7f480e71fd62b34031823f00fe02dc31185f90cb606b41068ff58aa23dba7f5c08704aa085410c8f55044200ac7ec8f411ec201f455e4fe981ce07f47f4808704aa085410c8f55004200ac0178f411fd63d8403e8ff182962d1a7f5c3b107720efc1e283891906321c078819d01a93fa67f58fe9077e0f0c7f88ff382962da27f8ced91fdf052c5b34fed982a3b646094feb80fe3f9a7f4c1fd01ce3f8c7f3c14b16a93f8e031823f016e18942fe864b0c4217d43328fe29faf01e4031823f000a166c2c98fd71f962b040fe8fe7175a3b642968bab0786147c39e88f90aa23c8a7f3c0811fcb0efc7b04fe39f8e3e527f0c38507320e2c7efc035011d3f760d6851f03d53f6e379864a96572d54595814715993f660fc81fd15893f5e0338063047e3f5c03b80ed01ea2be45d8807b1ee53f5e2f28019008e012c7a08f5502ee2e440fc87e09fa3066414e8f1d05b20314069825500d23f445cb813b003203fc03b8b2b02a22b32307c6f30c1d3f467938fd116ea3c9c034813b003203fc03b8b1d02a22af27e8cf2700d2179409d8141003200b407f8077071205d47ec8fd1156a3f5c59d4fd995822eb47ebc1fd0a7e22b27e8c15102a62b8c575853f089a3acc432472595c63b645704079847e00147e880791fae01a40cc829d05b20314069825517c604ec7938b79172a05fc7e985e5005a03fc1c4817517f214fc3928865016e124c3108c050bea131431e8f8b8996069203cc07900fa01fc5bc8be3032a3e2a7e8c0d701c62b240338fd09faf00145a98b9502960534564836918013f5629f8bf89fa70efc1e18bf91db22fda7bcc061016e3de40994fd181c603745648f3115fd3f3e07580b68e9f038c06e874f1e6a2ac27e6c0d105b10e660448ed9070a2c3c1cc8c789f97039c0718ac09f9328142ab8a069f8f155c1304fc58302061c5ba4fc397f2147c63a4f6d9eda024230cc7050c313c8e79182609f832de45c3851f1db22e127dfc65904213ef663c8f8519153eee2838f378b0e3cdc3684fb980a202827dbc7050cb53dde7bb864a9f6b018c7ca4f8587a23e1276acbf915c63e540718ed49f6705fc7d8c0b71f5f023c7d6c6210e06185a7d5c551139d3ea62f28047009205e27d3c0350c0601d40f3860d002217d434983329e6b0f1c79a4f4b877e0f0c63a46058d3a02dc302862a8c07191c32785f50c06183434d8f4a9f4b17f47d1c625016d3e8605b86210c4a17d42fe860d0d2e3d2e7a580749f3f)) (q (ReplayFast.packedGroup 6 0x9942a989908c3b066c2fe8b4b01c23d1c5a3807d16a606745b0824702fa017c32786c50c5202dc32586f30cba18747cb8b55035a15941084f979e8e066c5a3807d16960384067903720ea2bd2340c24702fa1a047cb462f877e2da22fec14b20d218bc0be828d048e17f402f90610d03192c37986810595411e1df83c3209517f67a38b7503f607f4146824702fa01f45cd905720b206b416586830dc617f2317c14b0c5e2e8a7e4c53f18192ed6124805f01c602dc31086250e061bcc332864b04ca079c2b7854f0a2e3f22317c14b1e762edc8348f4716ea2ed43178f4716ea01f40be8b9f05b62e6c0718b9b078a3d825dacf4716ea03f403e817d03fa07ec5cf8b9b20b22ed48054f3b833a2e8a5dac28920ae09041e28f7908722ed42ef90468ddf1c1c37785868c5f41a40a582d10512092402f80fd0c5e2eb41de807d025205f403790610c9e1b143148631016e04cc0728b43087e2ec41a68baa8c5f05f406880cf01863b641c48bab005e10fc10c8133172e18bc1208f3b1e5141fe0d6820aa0fb15dc13c507b8d520f6283cc5ef17dd401606780c3034e06b48025077886a132c25f5075806a0232839c08d15fd1ea62f285930b3a01fc03d8081172e2c0460a8fed1db23cd421f846509ca305c26887a8a0e3090c11c8c22a0df091405b506d877e321c76c83c318fd41ae29f8c86a0d3052c5ca5067849602da5ded02f0dd22ef2832c14b17591ba606780c90dd1418e28b81f29fe313441ef4f97819e030c79481e51f2e2d527a3cff11e8d418606780c31e5207947cb8b96a0bf052c5db4f779eee07a2825cbad1db22eaa7f8cff1209541762f78c1aa0b71b8c3415059972e085c5c85057817a033c07080d901ca2e4457c8bb1044a41562bb82769fe3065c0a58ff09e8f3c9c0ca8f4716c1414e5b490518a7e2d52827d03715e941361de83c116d23b645b3504b832a052c5d1500998460a345ac4f5184a23fea2ffc013016e17fc2fb46618d8a1982627c05f0b3e164c0a8814b02ae2ccc5ae9009189e03fc034817f2082314c7a8813d027e06641584f51886a114462283c1016e189437986970a3e0cda5e0cbc11812021c7a85049853a402a823cba305b60b1a10bc1b1042d41161c48bd4a0871a5c198504180d2066c226813c8c77062403e863a8d1f1bcc347503f83ae40f60d88230a07703fc76a469d8d0e1a7281cc17f172940de041821d042918ee165815d0d0a1b1431d4fad9f5a02da81ac051044206c40e850338e0a40c631180b68d4b02dc352815c9d7302dc1ef8eb90c4140be043901e842f021c10d8216a05b0b6c15c502b85360b8a78cc1af17892d0e78c8b42a05303fc03481990275409e307861aa04b101c2568496964301ac5905023832a408612882d4a037100420e500380fe082a7ebcfd7016d4006786810102f53fde04285e50032015402890129717093410c4b1b83b62c6c0ca819717162e8c7f8c5ef176d2e2e0ca814b1e8e403258dc88d03b5197e371865e911b3c340808f271fee2c6c0a88b4a83b7024445681db16fa2dd44468abd03fa2dfc5bc82a11fe122360ed8b7d111a2c742f285e300ce012403b8f4301ea05dc5c485790ae221ea0edc88d163a076c2c5c06700923b720edcabd0b1640040ed477f8d2e0cca0edd0031702223458e806901fe076c067813d16ea055c5c5844d1ecd076e4468b1d01fe22b42f2901b16f207ec5bb8055023a05dc077822504ee14dc0ed458b8122162c3bf90032036167c2c982b10bbe0b1a80dc09105422dfa801cb4702962dd27d4c6af0d0e187a3bfc25116ea0b540cc8ff08b17162c5c585e50b2616741288b7505aa06640ce8b47171a117c271877e8b172e2c4468b1d115a17942c5859d17023ea45bc900303f6091c07f8b7700aa048c215851303a6075c112821b034e2bdc5bd8b2501b200d4106808d1f731984362861c9f5302440a78b7f05422d1a789c08301de08947dc488d911a2dfc1638f131f522af2789c88d058e05547894fa9822217942c5859d1f524064246842c9f53019c2f281791f523d0a789c5df1715223680e8abd16fe044404888ad111a2ddc0e48f1316fa07e45bc82a1168e05241b48b8a9e27019c2f280f302ea01dc7898872911b407455e8b7f0222223480d501f836e094c10c501ba0363b7c171501d82a22dd280dc1110bca162c2ce805900a210c40bc9019822e213a300c66100261b143004f479e4e3d1a80bc24f03e119563758654a02b0064023901382f605aa790cf2103493f5e37186269e333c645a5815715713c660a7814d15812d0e5b88bb502962baa534c5e509c6164c2ce845f16a62e546028c010eff10e42678a6888c702f40648f6a812302443bf846316862d1c78c80ff0276066c7b3c5ef17193c6678c8b439e4e118c0488b4302023c347a3c1971e3b17bc5b94b4388c63c9c2f2858b0b3a2d0c2168f1d0586402278ec9b90902122c4d784bf1fad2d0e4d28f2708c6045c58d4609880211e43044b21849e1ba2365c6cb09ad118e4a48131135e02444c882c908c62dfc1618b75029a121c5c54463929204c44d781290b3a2c840808f0d032e0b84231848705852c8678e8949026226bc59982c3164205342438b429e3b252409889af0bca162c2ce8111022e269423f842c812302448068b81187e04a478e8b35028a) (ReplayFast.packedGroup 6 0x41e6122902f0496303260fd05f03363cec7a38553205e2c940be805f016e188c38286370cb6425c76c907902ba003407e8c1f042141e62a9902f20f22e5a84bcb6701fa057284ac6f30bf542461259094a0bf424484b905f16e5425e848849321263b647f9cff31759424e79d8fef9fde2eaa848c5531e76423c817906f1e8e2c940be805f0332422412180b70c461c1431b865b02ba003410885ef18fe3b64835508f878a31fc1df86e8a113316c6338ed909263172837cfed0926306a79dcf470aa640bc592817d00be0f0c79d8b7b211e41ba79dcf3b1eff26e42af8551136e14cc4dd4f3b9efe4224848819d20c23cea848cf7f07863d1c2a9902f164a05f402f9091212602da84ac2451819424e2a9902f048a3f9e7f38b96a1233dfc34185531e8e067c7b28b9f02963dfc1e1855301a2033c06480c316e6124c8368b689eff42241e18f470aa640bc592817d00be04a40cc904f181a091405b86230e0a1a848488f7f18b942467a38553205e2c941e1817d00be42246068245016e034406780c9018641b2844c3c31e8e154c8178b2502fa017c12580b72112423a78ecb2502c603f478e508f8786154c06880cf0192030c842906da0da0e22844c553205e423c8448b96a11f3d1c2a9902f164a0f0c0be805f049602dc31187050cb618dc845815ca11b0e2c1c2508b801a082a844d07920b9421e7e381f6a10b154c8178f4721073df458d50818a7e0df283cc553205e066c7f3506d8c4a1bcc34b82e7005e017c83183329d73134475c50699e762eda7d0cf6518a51a0e2a986831f42001461150458a7e083a1bac243001e00440b1837504213e863418b9b0bde30ec0cd814b16b12ef62f78c3a9413017c7d046838aa640bc00286810d063d1c592817d00be411c05b8625172e0b8c37989910d2e14fc82380d10186017c2af8bad1db20e245d582e706651ba676c8c868d07154c00282e3141240bc34086e91e8e154c8178b2502fa034406780c90186017c2ad8f2503fe1a0c0f88bbd132200bc0d7853f20891a0e7a38553205e2c940be805f0ab602dc31386e30d063f1e14482ca8dd33d1c2a9902f164a05f402f855b0dd23c92504c553205e3f1c002868105c63d1c0be805f164a3dbc2b28a088dd307fc374906182962d827e3cf470aa640bc592817d019e032402f85e30ade00142bc86811f8e08bc11881af1e6a07cc2958f4b1edd3f1e2b78f470aa640bc592817d00be3f1a827cc6703362d827e3c9150aca3dba7bac621016d2fce79a8c5c976b000403a46e9979230fc15086e88d0341c411e8c0c8bfb3b6462d45538bfa06642a986478492092c5f745538d02154c3238c0520da2ed25e0cf75190d2ed65da8c1b035a3d1c5c6807d02fa0344061805f016e188c31287050de6196c34b82110a7e321c76c838918fe0b9c7c64bb59e8e2e3403e817d01a2033c061805f043200bc0d8838917be321c0fd8039077e4162323c6810bfa06643238bb517e641e4067904f1f8e07f40fd8bc0a09f06642f790049f8f0f140be805f00fa02dc31087030cca066479685ef1f8e308a5f9c5fd03323d1c2f78b80976b17f40cc864705c60f147a3817d00fe2fcc5bc8b7d035a07f45da4647878a1a047a3817d01a2030c02f904f16362de48308b2516f63df405b853f1db20e243128fc10c8e2e12830cf4702fa033c02f9037042e2bdc5bb807b006a07ec82cc0b720af1884381860d00e9413e1e2868102fa017c03e80b717e6188438186170bfa06642f7807d019e303481b9075161541362f78c0c97e70f14340817d00be01f405b86250de61a5c31087030c2e17f40cc80d1018641341c2838907160b9c82782f107aa3cd45f990571fc12fce03e8bf315fe00ec047505780be3e32827c0c301a217f40cc83c502fa017c03e80b7209a0e241738ed90c4a1bcc34b904f172a3e345d5504f8bfa030c0688199078a05f402f807d016e41341c2838b0c421c0c35485ef18c213441ec504d8bde415c62e46818aa63d1c06780e101c603640728b75176e2e6c57c8bb1206e3cd45cb861da0ae2eb22fec5530bfa3d1c0be80cf0186017c5a38b5316e601f430e904d0d022d5410c802f03622d3c0fd824920b23cb407180d9209e2d6282cc0d10192164c2ce85170a3e2d9c1a1835308bd3cb679681e68d0317f45a982410aa62dcc8268f47168e1a045b490578926412e29f89b88d033d1c5a3807d02fa0344061805f1db20e245b382e70a3e0ccc34b86f30c4a02dc0708b4a8aa717f42cf8593033a066c15c8b530aa61a040f1855f12911a062fe819b16a6154c0fe8b591e8e2d1c0ce8b6103f62d3c10b8b550c3a01f41238b4b01c205f402f86811f2f166c2c98211139e196c29687051db2188c5b483bf016d1a060cd85fd16a6154c0fe8b591e8e2d1c0ce8b6103f62d3c10b8b5500fa091c5a580e102fa0344061805f0a7e15945b480b71db20e243128b670c8f0b9c379877e8aa717f40cd8b530c3a3d1c5a3807d033a2d841238b4b01c205f402f855303ce191c5ac851f16ce3b645b483bf016e188431187030e0a185c32d8f9716aa14fc10846478c3a3d1c5a3807d02fa096c17189910ac22ed230ec0cf0186069c0d6821916a9154e02f85fd033606745b08f47168e2d4c5a580e10d0201f4123817d0c9e191c36287030c52199430e900905c6))) (q (q (ReplayFast.packedGroup 6 0x3ca458b50798bc60f542b885790abe275281bc05f016e189437986970c461c1432d83330022082a314ced918fe0f0c122805f016e188438186250de61a5c325862900d6188c382865b0d5202a41278bf3191640dc850851703e6069c2af8210a06f091404482e700220e1c108838b0aa20f6a314c24518fe0f0c054805f0b36164c602852d035a147c0f58779066e0a24146843502822dca1b7c3dd07e23b6463f83c3011201f460d901f180a092428f836f0c52319c0c4903686df0f7460d83f101c60dbc1268c3aa06f022480f8c051db231fc81b8a0920df07f461d50378112093430e43f187ba0fc40708bb69fc730142cd859318fe3f7e2968fa18a3e273a341c24d206d0fc61ee8c87077e0fc46338629183614fc3418f8d980a3e84002468387ba18b461d81fd115918b60548251213e0b52314c07d0152017c043901f04aa301410c82d90492069c0d8828917be07ec0f2864f0d8a18a485280b687e30f741df807d00be062412580b70c461c1431b865b07e240bc60d853f042200340ae43f187ba0efc03e818900be092c05b86230e0a196c60283f11836154e29f81ad04210fc61ee8c05077e01f40c4805f049602dc1f88c3b03fa154c2b88c8b0c5a0d3c63f462d8b36164c195851f0a5a3eaa2a9c24b1e450fc631087030c2e0f7403e824d206e41d458b43dd81521a0c1f885ef07ba038406c80e50aa6095c1f9800487bb0f7434183f10bde091404483c5031601f402f80b70c42189438186f30c2e1aa434b8fdf000a42243168c611f1a154a7efc3c500fa062c1ee868307e217bc122805f016e189437986970c421c0c35480a9049e2fcc8548c611eca312a7c6c3c71e5342347ef43f18d060fc42f78f8d01c60364072855304a23ca27c6c68307ba0fc42f7808901a60e2417382371db20f140c5807d00be02dc31286f30d2e3e341288fe3213a147c03c4f8d80be42247c68bee87e31a0c05483f101c2038c0728f2907e72fcc5d843f187ba17bc12286831db20f140c5807d00be02dc31086250e061bcc354907907e23f8a03cc07917d50fc63258697011202a4257862d20de0f1c1f983850712008c17380d5210a0fc42af855715353f8e5fb8fe3185541e61e2807d03160f742f7824500be02dc31286f30c961a5c31087030d521a0c76c80a917e641e4854ced9015218b4847cc5b05aa0b6c6225079a0de31e2588cbef16220b525f9c08917e541be12280a900be2ff463081ad0a3e0b6414481ea87e70f1c1f94fa585e203bc1d74bf3878e03dc5d3cbf3071118b602f8089096e12bc19883d905ce0e2c1c343dd815217bc1ee902f181a095c16c82ab1fcd0f762f783c5031601f431683dd046e0954126908917de308c28f80e303fa28221eec62d0d0602a41b783dd0c8e08fc12482d517ce2c4616d8bea87bb022410c802f070e0e2c1c483c70362164c76c859b0a5a0f140c5807d00be178c05b86210e06185c3548fdf162240dc2bc84af0ffe27441ee8bfd0a3e31e23ffc5571f5518b62f786831db20f140c5807d00be2f8c60682490ffe0dbc7d2862c8fff2f8c12485ef181a41bc341808901a609441c2838907160b9c5d390788c5b18b405482d905121ffc5aa8fc518153ca68478f3518650dbe04480a901ae038c06c80e506de086401080d5078e30cc81b8b1496232bfc5878afb0a3e07ec504468389260f140c5807d0d063ca460a85ef18ba095c1288b112155429e21a81409e531a0c24990a88d07124c1e2818b00fa02a402f8683182a09142f78c5d05b22c4405b86250de6192c8538f28962303845d6468389260f140c5807d0d06038c06c8c2f206e2c42855cbf9185e3f8e0fe8fe2a15309542f78c5ca14f0aac83290929e5309140548bf90bde317416c82d505123ca2341c05f010e407c10c8bf9036209243414f2980be3ca40fe8c4705b630ba852c17f176d428e1d9805f05da0cca850c05f0665427e16d8c528c3b017c80f8219180a06c4123861d17bd427602f83c11f4a4212847c0e301b22c12842c05f0efd41e6249818b00fa017c1b78c091fda2f8c06c8035078207f482c5063816e188438186a907b5415e0fe8f2c87e702241c4802307e52f56043821900422f527a6c23112150fce04483f307092f562f18087042a086406a81b117a93d1e1988f3b886a04f260fc05f034e00440d6833320c62fe25f9c02301a90fce1f980d497ab03c411a4ba780fa03947a6468397aa187605b81fb0072415a054cf470d06036407280a915ee2e2479a90848c032c5c79a8c8a8aa7319c6308b0b09262fca1b7cc1b1602305c2498f35182902a634180e101b22be40728bb11e6a2eb42a9902f172e14fc05482eb13722e9c1b783a1133502a634180e101b22be40728bb11e6a2eb42a9902f172e14fc0718b9b015a3d1c592861d176e066c5a580fd0c022e440d782250151180602f80390356180410846839e8e3cec3418b851db24212341cc1f1e8e154c8178b2502fa017c341819d20f2058431b87050c4602dc2b289b88d07154c817908f20f20914341909b9eca302a847c5531e76423c60f8f47205e2c940be805f016e188c3828637164a05f40b0506b8bde41aa84cd05d181918ae31580b6a12f17bc643509396e6124c5b4505f8bde31fa60fc55320be06740cd9079183e424c76c862f0296411a849c19b2125) (ReplayFast.packedGroup 6 0x132c264843500be0bb419886930e061aa43ff83de83d302b41b7859b0b26178c1e583d103d2316c822820f185615e4002857117ee14b40fe88fb0abe23f2107c0a901a602b41b783d1211e07a6056836f07a20f2c2cd85930bc607a4630820f186615e40028bfd0a5a147c0fe851d91f2154447d420f8152034c056836f079607a463082d505b6312a0f4c0ad06de0f3c1e585e303d2083c2bc851d000a3174611853f0ae2275228ec36f0796178c107857903d20f3c1e8859b0b2614b428e853f0cbb26642ab89d48a3b02a402f8c2f17f23f0c0fe8f98841f02b41b783cf1622083c62e8f65188d083e58880ad06de07a412283b101a60334255807d00be0bb429f820f139e14742ab89d50a7607cc4eb81a71e0a08447df87090cba1c0c38586f30d521bd434b83df0ba611bc198420f8a2e428c34a87050cb6083a588c0ad06de07a41e780d301522c4462e82d505b6311a588c36f0b260f442cd852d015a034c054853f139e147c58841e9815a07a4842902f000a3032842c36f0796178c0f4857907a2166c2c9852d13323e3628f907917cd26667d589d0926708fc1248be683d302b40f4902f213630320f4c0ad06de0f3c1e883cb0762034c063807d0152017c2cd85930a5a266457d81e90d062f8c1248f8d126618120f4c1e902fe2be257dc5e50bc6022c1c783ab0731266660a8fc318ba08547d582d504de27421ccc99b0abe26620f4c3b116022bfc1248afa815b0dbc054859f0b260b240f480d701c2038c06c80e5173619fc57c8083015a41147f08399175a2eac5ca8f8505722d2c83ac28d20df14fc4a4504587960f4463c40ad83d2038406c80e515f2020c0718b9b0cfe035c05480ad1fc23f7c79a8bb09fc301ac12780d4815b0dbc1e780ac9fbf0cac2cd85930a5a2eb45ca8c1f8a7e3e8258acc830a7e307a33fcb970d062be2056c1e901ca036407180af015a06241b7805f019a034c1e58c8318662c541768683182e14fc60f8f6d0e0a1a5433f83330a2e421a7b6c65b1ed9307e195859b0b263f7c5fe41e986de02a460f83cf098a07a47f0906f190a1594822506f86de0f3c05484c501120f3c1c28ed902b617942cd85930a5a0ee41cc8c7901160fbc0bb901f8ffe20b27f0c3c303d13216044838905e2008c1c285e3049e2fcc06a80ef1d8107a660f808906de0f3c1c480a9098a0e141c582e7099210d40f4824300fa062402f80b70c421c0c35486250de61a5c83a861709960f647f04c1f86de02a460f83b10992407c8378c751f0a11246428b68a0df0efc60f504585920b8c4c8501f86563d2a60fc1e9048606241b7807d0152017c05b86230e0a196c60f8f6d18ea3e141e88b6909921124642c14f19093ef67de8b6c87bb062403e83dc983f07a4121807d0312017c05b86250de61a5c311870506de02a460f84c9086a0cc47f6c63700fa003c0ae4c1f83d2090c03e818900be02dc31187050cb63db47f6806b0c4a1bcc34b80d3183e082a7f6c1e9048601f40c4805f016e188c382865b1eda41fc5fc4f6d848601f48224c6b80be0cc483b83d883d306241b7807d03d2022476c83cf070a0e241c5802f05e241bc7f6901f043209341e18bf7185631ac1dc81fd00760e647b6909e9fdb02241e780a9098a0e141b68fed076a0fa460b506f81520f3c264843501120e24173802f1db20b2402f906f203e0864323824d016e1894379869720ea42145fb507580be0cc2837c3cf01120e24173836d00be3fb433290678d2e1bcc832c62520cd07a61b780a903d23d2c1df8f8520ca18ba0f4c24b03120dbc03e80a900be02dc31086250e061bcc354869703d240bc60a860118263e141e88b550992112460cc14f1831180617686010cc930de1ef907706611996054805f20e91806176902f00be0f2c60b90a3066210d425f84cb0aae0f7a0f4c24b03120dbc3008afb03d20dbc0c4807d0cca30060548bf71f0a0f445a984c90892053c60046658496017c05b86210e061994054909d01a613248428f85089241bc61b814f16b1427e125825ea13b02a42f2908507a213242628bd5211b112427450858c421c0c332824b185641be0fe825e83d3021c125807d0312017c05b86250de6192c34b80a9065641bc5fc8fc3185e07f40f381e9034e0044144828d04320ce45b480cb214d41be03e805f016e1894379869701520bb482b8be720de034c83ac4c9086a0cc2837c0870c421c0c306805f043206c45dd803903fe01d282bc2ed010e017c05b86250de61a5c054851f21460ce421a84c901a60f2c10c8c33034e415a57dc08700fa017c05b836f0152093410b8683043200840d38afb20de41ce2f283d10992131406a844901ee13a2837c6210e06185c03e8bd1161e00e40464afb80fa017c05b86210e06185c57d803920e640de02f851f03f63cb257dc6210e06185c03e907515f51806125807d0312017c05b86250de61a5c0548c1517c63e346098f8507a218045aa4f8d8152017c176851f0672428c21a8c171e530f2c2644601899203f414684351ef10fc611e824717cd0f7607e828d1ef10dbe1ee83f11db231fc1b786010c52319c852862d9f1a09141e1807d00be06b4316851f20de3cb2314c60100fa0624314460181b203943004629848a3b6463f83c30112017c05b86210e06185c3148c3b206e41e46458f35078e)) (q (ReplayFast.packedGroup 6 0x21c7e487c48e132fbc2cd859306561c22374c1e906ea31845f7807d00be0f1c1e48c5d18b6191c317c2ed0a3e3e7a1bac1e9015a02a42cf859306ea1ba41e188fb1db23e1415c862f1fa60a342b2897091f70ec405484c51e9631e40448f8c8dd30f141e183bf0dd2417a1bac18903d201f402f837511f6191c05b86250de61a5c1bf8c0106ea07a447d818900fa017c0548647016e1894379869706fe13142648435095601bc1ee8fbd09be3f4463e48fb815a166c2c983cb07a241145fe87098a5a083a1bacbd103d20dd405687091db223ec83589b891f701b405485ef1916306c07b8c448e1302b42cd85930a5a083c82f437583d20dd482f83c90ccb17bc64543758b36164c195852d11f62f420f4c3b906ea2fbc0f480ad015231ac26484c5086a132c384859b0b260cac332851f0a5a1a4c54587030aa23f7a635c0ad00fa0f441e78c5b18ba147c17690a318961a541bec7050d410dd61dc81e907aa02a42f2837d09921314323908d06e93116043824d01a90dd605484c9086a01f40c4805f016e189437986970cca188c38286a10cb618dc31087030d52183426284cb17ee0f641c5837518ea2d3e044838486eb02b403e8375071e420458786831825199602f866486fb06240f480ad00fa017c1e883cf0c8e02dc31086230c4a1c0c38286f30d521a8434b837d17ee2fe41768b4f18d50df603e818900be02dc31187050d42196c31b86210e0618342c9859b07a214b41e780ad11f631d41be837506ed23ee056820f8a3e26da0f4c0ad00fa017c0f48c4511f6083a622c3b707662f0247dc1e90c8e417c03e818900be02dc76c86230e0a1a84056807d11f631148409096988b3b6431187050d4202b403e85ef188923ee31187050c6e062447d4f9980be02dc31087030c1a01d40008f2c9e3b09c406a420f98ce316c0c58ed918ba191c05b86230e0a18dc350820f189742041bb8c0d071e1a0c5854c45990e306c1bb8683071e2c5a5e8c5ef18090df6123807d071e2c3c341907f18250dd60c4807d00be000c1ba8075182607ec10b8bd083d302b403e805f0b36164c19583b503d2191c296837d18ce2fbc0c5851f016e2a2c31086250aa21c0c37986a90d2e0f7c258866486fb07a432383b500fa017c0c4837d016d2d3e840838f16232f8c3418afe86fb0ed431286f30d2e188c38286a10c6e188438186a903120df4044838507120e2c17383db0aae42821bec3b5065602b403e88fb21423f0c28f837d180a2e542a78ff091f702b403e820e8ccb0cac588833083d30ed419580ad00fa017c2cd859303d2319c5f7818b0c8e14b428f80b71516188431285510e061bcc354869707be12c419b461d96161a0c60641e9876a01f402f81890c8e02dc31187050c6e199421a861d019a02b405481e88c3b01f40c4805f016e188c382863701a6031c056815b1e3a187410b8219087e2d3c0d3903716a5199631286f30d2e188c382863703120ed4056807d00be0dbe198820f801e057a0f4c13d031201f407c8162815b02a41b780ad03d2035c07080e301b203945d18b9b15f2094416a808317620b6c1e5866483d331140f48005189507a662288fb041e0dbc05481e9098a1324037824f18960b641558f9909be2d0a7ccc5e5211a31e2622c8fb041e0dbc05481e9098a1324255806f18963e647f284df188a3f467c28b42988b164c2ce8bf7185611847e88c449fcb01f40548bfd186631e47de81fd1db2061c7f28c829f33312c107836f015207a426284c90b3e164c7cc825109be0b5416c82db056a116463ecbab02ae31f27efc6a907bd3e6626284c90bca167c2c9825105aa0b6427482db089a0ad2625c20f06de02a40f484c9015a1c2662d8f8508922d840a78c64841f0dbc05481e9098a02b410787091f320014625815717453e66107832b03d20dbc03e805f0b36164c29683c306fe24cc34b86f30c4a02dc0bf8b9b172a147c0fe88aa9f1b0fa41c24c4b98c2137c6324709841e0dbc05481e9098a132c2648435015a017c1da8709000a308c2b883df0d5a1bcc34b9079066d1c26107836f015207a426284cb099210d402f85930656166c2968f8d0e11083e195836f015207a426284c9015a01f402f85930b3a083c642824f11f63d2c75d82451f7e02dc7cc8c5d1896320a7dfc15b02fe2f345d18fab85560b627ccc2ed086a017c31286f320853aee81784c50992164c2ce8c17181a312e26f82d90556118247dc1e906de02a426484c507aa179433fc48309d1083e0f480ad06de01f4054805f0786083c47d837f0d2e1bcc31280b702fe19fc5d68ba307e709441f9467f83d20f0c03e80a9041e23ec02f836f06fe1a5c3798625016e05fc34987030c2e056c2f2836d1fbe19fc0458035011e0dc4623c17710550dfe1e1832b0152132421a805f06fe2c4617382ed11fa3f0c19b48fd81120e2247dc237048a092432382d517c62ff416d808701ee199678f80d486ff0f0c332420f83d20f0c1b780a9098a132c264843500fa017c107837f11fa147c47d8245207202da47ec05f03d20dbc05484c9086a1314265832b0b26166c296870891f70cac7e1851f01120e245f1802f17151c261e18fab066e3aec1ef437f87860cac31086250e061bcc354869707b20cc419b838b05ce0dfc7e1420f865607a41e185930b3614b41b780a9098a) (ReplayFast.packedGroup 6 0x3348178ed31e4e031c054816d005603e475d83b1202e0a247ae8bf31762322c5b68c17087e01fc7bc4f5d80f22c6c7f3853f1fe53b4e03c8b1b01522e245f98f7c989701e44528ebb01a6031c0548c4b1da63c9c0b6802b020208646428f3b9db22fcc63c4ed397120f245c24ebb81a6031c03c8b1b01520f2c1e78b89190605b429f802b0432305a625c8a501a602a46258bf30cc9312e03c86370c8e034c06380a918963c9c0b6802b020231f610c8c8498970ec406980c700f22c6c5bc8b871efa020410b868304322ddc57b81a701b240da452c0d3019a031c03c80a91896229431b8ed3049631f4793816d005604040f98ebb07aa0cfc1e94ed380f2312c45286370c8e3b4a452c0d3019a031c03c8b1b015241cc1e788a50a7e31d2769c0d3018e02a463e8f2702da00ac0808219190a3aee76c8b3996ce051c59c4c8580f22c6c5958c7f8a7e2cea595c06f165531f607283b100f22c6c02f8b851db23df45c382170d0602045bb8af7016e00e41c78fae9897312c446c0a911192d1606980c7015205b4015821902023c9c03c8b1b168a0f3c63e818d20a531f61258079163631f4635851f1fa931f607283b1041e2cee5b4814716752d1679380c7015205b408085ef16e6051c5a24c6b8a3e2f8a625c0791636312c8178c6a989701e412580e507622c6c5bc851f189631ae7be8c4f879e3d9a625c07900be085c3418b7715ee07ec7d34c1980f23d9a605c24717c530060428f4902da007c0808c0101a92ec607080e517612cfe0a38b3e980303bc0bd4bd58662297e7a7860c914b01e40548b8518263e240b64637831a06445b98f271719083e02f80810c0a428a056cbef0b36164c2968c5b0a3e2a2a03cc0ad00f107a67ab869480f3229403980ad03d201e431b80051f063f4c0fe88a480f307a4056820f0c6e001403c88a486df017c0fe836e91f710d4264463783d202b4171898886ff06240bf8ba2841f23ec0f480ad015230cc1bf820f18563e041e486372096302231bc25517a9083e002820e86ff23ec0f48c3306fe0d3c615437f83d2308c0c4807d00be092c05b86250de61a5c47d837f205e18da1bfcc3314be0f2c1bf46378c6e302203cc1fd00f12f4602f81fd1e49297e5de8c228c6f01f402f81e920e202dc31286f30d2e188c3828637015a02a43b8816301f2003c07e83311e762d6247dc0ad03d20f542f18579137215444dd47c5987610fc5ac4775951e157c546420f8656164c2cd852d041e2f9a314c57107b50dbe06980c70432069c76941e9815a02a40f4806b049e0dbc1d883b9078a0efc31480f701aa15943e246299916320c64284c486df07a412780a917a218a40f4824f00d602b40ad80a90bca0dbc3ba82d90556297c47d80f701aa020c0bb872094bf23ec1e48fee91f72ec40a58b6c8eeb0dbc31481e9049e40bc03580ad015218b447d85ef0ee923ee63080f717e623ec06a462da08a18b42f78c008c5b31841e48c5a8acf305c1e48c1286df18a40f4824f205e02b403e80a906560dbc16482d905120aac52f8c0b01fa159c31684c91d7610d41228f7894bf0dbc0f480a9049e0b6415582890c5240bc056807d00be302c2b3862d07960f3c60b8c83048a297a300c601016d159e19585930b3a12ac232856698170dbc0f480a9049e0b641558629205e02b403e805f16da2d545f9824516d2297e05b89b70c030df4311456780fa03f421f8a5f0ace3de21b7c62903d2093c81780ad00fa02a402f8601212202dc31187050d42302c2f7836e981730346308bf3136e3172314c1e9049e02a43148bd183123efa5aec4c9098a1a8e24184608c5318a40f480a9049e2d72314c6a303d218a45e8877491f723ec62e4775849e40bc03580ad0152300426484c5190a302c4dc87750a7e41cc63a4c0b982611642248c1916a9300663f8c1b1db2412c6434bd183d218a481780ad0bde2f42314c6a303d240bc056807d0152017c6009091016e188c38286a106de303463389b7098a321462e436f8c4a1bcc34b86230e0a1a8431b81e9205e02b403e80a900be18a4264843506dd18a6056807d183618a44db8c8698031a8c0f4824f205e01ac056807d00be424405b86230e0a1a842f78c0d136e3174044906c8d4707a412780a90d462d7616c8f6505563d745ae49b785da4202316c62d18351a8e35181e9205e02b44db8bd1981a316c76c904b18b926de0f4902f0d4602b42f78b9f137214fc2af89b70a5631fc1e78c74973f306c1e88c128d4707a4056807d0152017c3008189030e1c245b083cf18ba0bb462586a30de61a5c5cf460183d240bc848807d00be02dc31187050cb618dc5e880ad0c02422c0b14601a05e306c1e786250de61a5c31087030d5240bc3008c1497a307a4056807d0152017c05b86250de61a5c2f78bd1173f2e7c61f4bd189560cac2c9859d08ca2d8421f8a5f0abe0cda5cfc24f00d60a8480b81f70056145c0a18435066d1c260c4818b18cd17f629f8c0a83d307a412880a905aa0b6c2fe8bea8dd32e541ea85e509ca30142688a830abe2a022fec0a903d2094416a82db00fa09246278b9e86eb3ddc05b41e9815a0dd40f48ffd0e1217f20f4c375015a02a40f48c6717461c2462d8f8520c107a60f4837518c203dc05680a903161ba43848c5b00da3b6462e88fb01aa09348258c0c91f7)))) (q (q (q (ReplayFast.packedGroup 6 0x17bc4cc8c87098a13242268b288e7b179432584c509921134349c36709d1192e29f85ef1fc518be7be81da87130a3c2b383b101622c943168f8507963e6c1c48bf918ea0fcc28f80b70c46189438286f31fda1dfa1c4cb25051e159c3168f851f360f2c25583b10162192c5f78c5b071218ba325c1290c962c547de464b8b26166c2968f9b076214fc7b689cf0e0a188c05b80e9172a147c5d5462d8c960cac1e4862d212e3172316c5e509ca0ec4058862d18ce30145db8c8b00c61a0607490331ed918b6249862d0bde2e8c268853f1505192e1b383d28acf01e42cd859315922b8c29f89b91d663e142968fa115c10fce64180e917590e2663080e917450dbe03c8ac101d22b9a147cc15077e2f8c0318079159a03cc03480b1164a2e5c147836f016e036c7988b0086df0efc5f180630c4a1bcc34b90991f0a1324609843505da31ac19c428f972e30541df8be300c602c414780b701d2305c1e59098851f0efc5f180630c4a1bcc34b904d173e0bb463583328517011c7a140b18162090c1208bee8163302c60640a98926314a03cc0a905160fcc03c825705b20aac058828f179a192c1e78bb0851f01e4002828a81630a2c03c80a904ae0b64155902f1eb901e60548567011201e40b6802d07120f3c32540798ace022414783f3015602c4145807901522de45be868116f6095416c8219051200bc1b783888d030a3c03c8b7d16f207f42b38ed9170a0db41f980b3015602c402f8fc10c063e522b3c28b0152159c042816d00563e1c59585668c973c9c1f9864b0296063c5db464b969606145b94567851e0fcc05580b1051601e4054805f16f22df40fe88a5010e095410c82d9034e3d8a1f9c88d0152159c14583f30c961a4a1f9c28b0152038407283f30d011a4e4468567051e3b6403c859b0b262de45c28b7d03fa14b41e1851f0e7a3d822b3c88d0516159c054864b84ae0b6414d807916fd159e145859f0b26159c3258f270d021a2e8118f5105b60ad2325c0e100f22dd22b3c88d051e01e45be8b8716f20efc0fe8079170e02047b0428f851601e4054859f0b26094416a82d905b6401c15a428b851601e48068b81010a02a4147428b851601e42b3864b00d640bc1c2868b03061a4c7938b748d173b64044836d00f202a43458b8502da00b41c483cf0d451a2e04480a900be1ebc345816d0d0200b40808389070e0ec41e383cf07162ef458d80b700fe2d543d48c1a9637188438186a90c522cfc5b6468b80f202a402f8b7d168e2c9407183c3016e189437986970d1623f41738331086a10fc2648b8c8f5f01e4054805f1e4e2df459280e3078602dc31286f30d2e1a2c47e802d05ce3d1a345c079189d192e2b38ed9051601e4054805f0c9602ac0598637079e132447e8693086a0b9c1788f2717062df45c28b79007607f45ea80748c97159c76c808900f202a43258b851e4e05b40808b388c970a2c2b380890152192c0b6802d07122d141e383cf0cc9192e1f8836d00f2017c5be8b791f820f0c07181fd1f32180c00481e68acf159c81788a5010a02a40b681011e4e2cec2b3902f114a0214054816d02023c9c03c8b1b205e1a2a2b3c7af0516191c3258f270d260a2c3d786470c960214054816d02023c9c59d864705161ebc32583bf010a02a40b681010d023c9c58e856701022f4258ecb59028e2cba325c07901522df45c38b8516f202041df864b031a18dc7c28b468c9707f407180791636017c05b86210c4a1c0c379860d0c962c745a3828d06ea153c7914b1d83fa038c03c8b3501fe407458e4b35815201b402f813b05122ed40f247af8f5e40bc4528b2b810a02a40b681011e4e32123e2cc2f0a7e30223d7c28b0c8e2cac79386930516191c5958085015205b4080802b0b263c9c195859d166a2d74323828b1656021479380a902da04042b3828b0c8e2cac79387af010a02a40b680f90d020cac7a58bd10f891ebe2ce8593065611942cd852d01022da46438fc3087e1eba3e2cc2f20122d643e280811ef12cd60698c7c96570cac7a58079114a2e1c5bc8b2b03062dd2595c08100f22df407190571ecd2ca61fa84e88d2706340c18b4a8d0303840718b9a8acf2d4c0a38b28870b41c43408c08851701e4054828b17024034042828f82da04040a38b34851702a42f285e30ace0a2c817824f17623b4c45283d501120e141c48fa51fc10a2e2b3807901520a2c14780891db20e245c2802d02d90a3e145856700f22c6c054828f010a3c9c0b68bb10202093463f869318291a8e2f78bc08d270214054816d02023c9c03c8b1b0d1714fc595428f80f202a45c288a500da021c12690731ecd0a2e323856700f202a402f8bf3099210d4351836d01120e141c4838b005e00b417382f11e1a2e0c5bc8fc100760f0c19c86930d2a1a6c38187050d8a1a2c2fb864f061a0c2c5c58079163613bc02f8b2516f606b47ca8fdd002607ec147828b080a3eea351c56701522fcc2648435098a0cac32385930b3a300479386a298030cac7a5807900be2de45c388a50a3e0bb410b833916ee1a6c0d481fb0d8a193c0f34bf38ace01e40548bf301120e240168f0d1ecd2fce2b38079163602a460c8bb1049a41ac82e4bb18bca3002452c0792105159e03c8b1b0152034c4528ebb0c6e312c817824b1762159c29f8f3b18ea0f246414bb181a6) (ReplayFast.packedGroup 6 0x121422682b905890966056859f0b260b8c12c835d17f217bc643819b05720a3c5b4435d84b202b4171859f0b261dfc0cd82b906ba2e541478b4a86bb26241f8818900fa0d74073899106e60f745a980611fe90f764c880631fe90d762cf859305722f9c8048942851f0a344a14259815a0b8c1f8818900fa01e41478ae317f230bc5d6806301ce09642f78c8706ba022c1ee84c51f1618fc37186271fd602da1eec3b10d010d766178bad01ce01f42f2817706ba034c41e84c50aca132c790425980f22b8c03382e30bc6096430e808301da264439e80d50aa20f2c2bc8992851f02b4171828f0d461dfc1ee863d00f202c4560463d87e2062403e80e70c7a3f4c38e84c51f1618fc3718627016e01847cd8f8516a51c762cd85930bc60f2c1e8857917fa14b4446463d81ce062403e8063077e02dc31087030c7a1a047c584c48d03018c04380d3079608541108f731e4a07e45ec43dd87e2062403e85e502ee0d7406984c50992132c21a8681172a411c57c806301ba02dc1ee862516961bcc7c286971f222eaa340c18900fa039c38e86808eff02b43bf80b112891dfe17185e502ee207a351c3f117ce2e6c7c185ef18761a8c031818900fa2c1406d80b70c4a1bcc34b835d01a6132421a83dd16b23e147c9435d810e178c7a98214851f02b417183f1031201f42cd85930bc609643bf835d0f5e019c3e2808301da03541e583d10af23e6c2968947102a0a3c31187051ed9251e60b888d8ae2281a3e2c0ad05c617940bb87c4902b2c5463c47c58bc608c43fd47af80f22b3429f89908eff1f144c8473d9312179464384b7095e261c4c5848309c51a8e03c80b115a11a060d2883d106a18fc1b98fd68c97189c05b435d815a0b8c1ae80b10c3b178c7a6435d80f23acc4c4428f87663f3a058c04700ce3d0a056c0b102fa02b45c08b8716f2020403182470c5e085c34183bf16ee2bdc01f828f1f62036c5ba428f80f22af41c8838f17060d745c440ad80f202b4147835715b10d460258ede851f02b403c828f06ae2b8a147c647015a17942cf85930c3a0ae432582170d0605dc147835100fa01e45648ab915822b145588063051a0efc01f80db10363ecc1b88814851f02c43258683042e02b403e817d051d192e2cf85930c3a0ae405683570d450a3e1ab828e8c3b02c40cd80ad06ae25121c4c4d1136502b603e80b102fa3e6c7a58647071231745f78c5b200a0bb428f80ad16c203f4325853f181a187410b8bc9007e004c2fb87050c461a5405b8f8f01b641a2325c59317de316c28f859b0a5a273a056cbef18b6147c2c9859b0a5a1794094904f092602b429f8c0d0d0605dc43143898b2602c42cd852d0b3e1a041c480b10b26166c2968f9b00fa033c06185e50b3e192c15c873d0412085c341821902ee069c3d7888d17ee2d4c5ca8b1117760bb407e803f01b6004c3bf808c911b01e4146836715711ebe03c87af06ce2b223d7c36700f22b8428f88188e7b0d9c35143898b2602c42cd852d0b3e0e24340cbf91f861a0415c888d16d11a060cd9096871302c432385930b3614b47a58f9b00fa05f42cf864b05721cf4045868307121ebc3408b10871341bc1c446a380f21a8c566473d8b26166c296873d17fa2bec57f473d8bc617941d5896f12be251a325c0b1019e030c0cd89450c962bd484c40b1816201e45808abc816302c403c8b0115b102c603e80b1010e093410c80210d06085c0c4873d161e2c0403c828f15c52c3e07b83c901a92c060588087049a2bd63168218851f01e41df8ac900c60a3a4b7c28d16da2bec57a4947928e25ba4afc51f18f22c3c1c7855f12bd251e4be837112b91cf603e81891e963e6c0588087049a08640108683042e251c50b862d0e79285e07b83cb01a9251e0588087049a08644a2862d81e618b24a2c079114b17bc57647a9887e285a3bfd0950c351cf603c828f15c518b60108567803601da147c07915922b9c5628ab1048e00fc1c780df1f6102c62cd8593016218bc0c481870e1231745f78c0d16c23e1429f852d1f42316a058cb2500f21794147862f0ace1cf40588ad918ba14fc316864f098a132422489448c9f01e456c832b21121ea2058c59f0b260ae4058877f17f22da403181ad01fa0a344a485ef0abe321c0f583d10992193c21a86c50c6204ca3bfc59f0b260ae4452904b0d4641bc3bf84c5099211242f2894586a213a2452c59f0b260ae4351862d87a218b23bfc49321260a34602473d8ace164c2cd852d0efe164c2cd852d0b3e0a3c15c873d17f22da47e1888d851a251a39ec5670c5e167c2c9828f057202c4592864b111a0f2c39e488d8b2616745ae47af851a2d9c8288fa08e7b412c3518f4b1f361cf43d7868197fa1a045ca47af9f3606b41468b6716962db4828851f01d23e5a39ec5e50bc625241b8894506c20e92351c079159241d455c45678b3e164c14782b900f22b346068be316aa0a341c4905d06a20f4426484491d6e13121c4c59b0b26304c2968c6b128d0a3e147862f07121cf47c2832b0ace02c43518c5d211214fc3d4c35118ce2e8c2f284e518c2134454146a39f0a0cac3178b250d463e141958129077e14fc3be89b909263db45db87050c4602dc07483511f791cf62c9859b0a5a159c39e877f98ba2fbc60f8c5a8e7b164c2cd852d0bca1cf45fc8c750a3e)) (q (ReplayFast.packedGroup 6 0x862109c087042508560438214885b16b4216413b80d204ea0a0c0690281050e03481428147020c05140a18106028209fc069027d04f6034813c8a2b16ac28a44338b5a10ca217c5ad085d10ae2d6842a886316b421845e18b5217820b3c08502cd0596042816482d702140b5407786da01da31bc087171518d60c486368c5f01e4392462780f22bb2312c07915d5188e03c8ae68c4301e4571461d80f22b822fec07915b917de03c8ad08acf01e4566456580f22b222a9c07915890fce03c8ac087bb01e455c438980f22ad21b9c07915610d0e03c8abc851701e456c425980d23cfa10bc54b045d083611e80e704bd076e02380691e85057e333865a8187152c1d240ad80fa02b205bc06d068502b60b182110cbe18e2054c6c50d0901de048859f0b2601dc793868a80ef0244128808100ee0b64168817d0332067405482170d063cac13780c3016e1974048807704a20b6416880a91e5609bc040817d0332067410b8683018602dc056820c818701e40af8ab8815b0244128807705b2067480580c2815301dc05680a90122402c12882d9033225c4147819d11de02dc54581e314d21ba41b28bfc816f166c2c983570a5902a605681db0122094403b80a8815b024403b900b0bf902a616c819d201602a203bc091015a3c7c05b80f300ee021c2b38b8a818702a45bf4077816e02b406180770bca311a061c0911e3e0a2a03bc0910b26167c05682b503323c7c12885e50b36178c0bb80771f0a14b429f8be31826147c3918863142e0dc41d5884280ef18bc03b85e502ee0e24249872080ef01dc29f8b9680ef024405b85930b3e02b415a81991e3e01dc061420d8aa21dd2061c5e502ee209203bc25101e603541d8808109260dc46028c1b162e018c12080db1f6600cc03b40b7851e02b6048825101020b6c82482d5179a030c06480bd033a02b41ee809104a20b6c16a80bd019202dc798809104a20b6c16a80bd06e609d205bc2590122094416d82d5033a02f48248bcd015e020403c8ac915da2b341de8241035a09e4106865b0e0a15dc311836f016d0966056809104a20b6c16a819d017a03240619049179a020412c83dd842e1a0c5c5801b00ee057e03c8abd15823acc5628ab101fa00fc06d808d02be185c1bdc7030c690966048825105b60b5405e825904ea032479883738bc60d44119425980f214fc56640ad8122094416d82d5033a41245a39093015a41444fb40ad8122412412882db05aa06745a390930bca1a0c0bb8834812302b40488259051d02460488373205e0b8c05682591e4e01e455c8ac106f6051455a437b8bc63fe47a64373815a3c9c2cf85930572024417182bc84b309641bd80670bca01dc7a180bd06e5096608084631e1905a6299827881230244056816900f22b641bd806b1db905a6048806b015a05a40798258871314fc60d416d805a0ca20b4c091049e01ac056807915c605a44528085032e285a0b4c079205e2b341df82431e4e2ae40308ac103060204127806b06de02dc31187050bee01e47938ab900c2020404285ef15da065c839816d02d22b8407c8101158a0bb455a81ab0086004a147c07915a90246056809100f20a3c56c437b809202142f2901486e705ec7a44091815a3c9c2cf859305720a3c048435d83923ab2147c0f300ce096604285e500ee3cc400c8049202502be030806316a502460ad8091010a01e4571853f159a093410c802b1e1a065c45240ad815a40bc31780af05c626442a8855f06ba264a105c1af03ad02be0568079015e2b642a980af18ba02b48178c0d0a7e01e456c8ba30bca178c630836906c2319427483a518ae134c1c68a22815f02b403c80af15c6154c14780af06e601e457180ad205e30540c49091049e2c9412c8c8307e60ee410580b686e701840328b6906e631d2057c0ad205e2c941bd83dd0aca02bc079902f2122093c03582590ade14fc7b687050dc215b428b83888acb40bc5cb80e906ce305a1eec0ad205e2c941bd83dd0aa715dc12c43dd815a40bc592828f06f6062484883dd04b2154c1ab8f4b016e14fc3be4553849e082e03586230e0a196c10581a70a6607ca1f8c34108c10f768179091182e0efc1ee835718250f7603282ed016e188431287030de61aa434b82590ade30da1bdc189205e424403c8acd077e14fc3be8f6d0e0a188c34a80b706de0dec570857700f240bc566853f13aa14ac3ff437b877e0bb42bb877d13aa155c199428f815a40bc592806b00f21c241478ad918ba30345d18c6701e60ef424990910a7e1efc3278c5b136e1a843828623016e036c7988b0a851f425c056894501e61c24127902f164a178c1a8828f06f608cc82a43898ace07ca1bdc0f306f50a3e33285ef176e03a41d985e509ca092c14785ef183614fc0d5877d0bf10a3e5ef8b9109260e2212cc35101e6093c817806b0bc609dc7988232815b096405682e3051e2df42f18579171215c44c9437383363e121aec533131d0a3e03c83671579096612c80ad18ba01f45d1817f1ffa0d7461f807915b20d9c6118ba301ce2fbc031823b05c631842b88373010e0a3c10c81b10cb23c8a147c0cf01a60a3a1b9c0e700c608ec05b86230e0a196c2a98c0c86bb317403c8ad918ce124c1b38c671746308c2f285e30af2318427284d10ae22a12147c5e50b3e164c26284c909d2) (ReplayFast.packedGroup 6 0x33e2666c06900ce32f47598ccc9d3b03340648487098e3a72759c14519593a762ef83631d191c3e0368e868dd717c4375870e8d8f1b1c7754e97843609d23a8c1c90ea1376608b876a99e301b403480671bb233c40a58e128e4f1cd409887269c6b01ac0338cdd1cb207fc7144e2383fa07ec71a46c78d761b1a70fc3ff19163bdc7754c8b822e2c72643cec3003607c2301c60303cd32162d085a50381320e0c98451027931fe0d48c7d8492079a63cc123023a31d6253842a816b0ccc05a81e698d70f6437dc6fb0d59319e12b8faa98cb0bc41c141638926058a5b3c23916cd31860c380fd02653176030818f201d316e17f85a698af006c08e4c4f848207aa093c16f024d312e24184e116da3aa2623c177144630fe0808f0c986f0bfc1c1484b822e212a38fc1170e3d30be6bf8d850876356260fc06b03e6009c06a4c1b8dee1b4c2824c19881a17342d34c17891a19f22c1c583050d305627785049827128c272457f8afe1a04283857b0b06175478182868aff19cc37e82870afe1752606c1c9050e19cc33a86810d06141c2c0841e9817173422d4495895e1252604c54b013e08c20b6c01902d9301608882869803121c5d64bfd8262377a5fcc48517592fde1f484e897e71a0c20e4bef8106009400b8085024605e25f1c48908552f7e34086728e03020c043826f0e012f662f582309793020c0428bc887e317241f84bd5893e11f45764bd189de141a5e4c4a302ed1c6e374871a97830dc424a4bbd88ee3be25ddc3ff08da107a5dbc3710a811ba60418025002e02143748172976b0b2c11947018a8a08c2305c017004e075a149c5b70526175c3058700976317ac0bb4bad8b8a1782302c60506612eae12981b703e52e8e1278b9e837f06f40df85a6973f06bc0f94b97898e02f41fd4b9581ee0fea5c8c3bf05da147c19c4b8d8a3e0cda5c5c081077a1a225c4cb89099a134c70f4b899d2a134470e4b8397063a7c2688e20970713342698e2297033fa437a4b7f9d5617525b6c06916d92dde1c7838d1a452dd630386fc96e734ac0a78d1096db01b422e466589260dda331c6650cc52da602a812296cf02345b0cfb920052d7629f837882bb061c07e815c96ab409c0464b53810e095406a4b4b84ae07c25a3c059168b144c0eb4b3f89fa2cee2e585a682bf08e412f815f2005029e28a85470a92029a59cc193020e050a57dc4a915f52cd612882d8965f0b943d784e8965713b42834b1d87fe11a420f4b1b893e10aa093c10102c90486093801902412c5e1648ffe962b0c5c2194b118b2617b2587c0f101492c2e25784d6960b1bdc77f4b018d661b4c28285810839127625b849c95ff16ac2f64afb813e05ea57cc5cd08c92bde206842e95eb0c6c2194aed881a10b2575c3210a292b9e257849895c7095416a4ae18bf61aaa56ec6f70bad2b6627d84f9006109a61348f1c95ab12242704ad184de0b8a566c26f0af10e56040807b07292b16040807f15890e561eb83949593409437cc6c30df2175a562c4ef0a81126e200849a958309547fd4abd80c61a6c7ce8f331f4600240f34ab98032074255ac05503ad2ac630c869495170ccc52f807494d3018421f86af1da204ca165c5ab03ad02a611e900f01520b2a511c4a302f527de02380a2936f152c1d649b3832604ea391c0df00821c8a4c4c03900e9261e4c383b707823a5a4c3ce9d076a3a624b8c5010b4d25be252895f8b5a17b24a3c08302f1251625385ec85f712a405242f985f60be42d346a580fe090c35242f584520bd2348c6910d8612524a1c0f720f922961e880b6911b0edc344483580d2066406a4825833604ea40aced500323b0a3ffc3b920c51f162a185ec8f7f151411947af84a2067450b477f88fe103433e477d89a60f6239ec2e906611c9600883328e470e4c0474721894a10b238ec5a90bd91c2e21f81328e130bbc05b470780420742382c2891ef11c0e11585ec83b33b340ec46fb8c1e01d2379c04b1d850e8e174833285eb0e8c05242f385ea0bcc2d346f183161a22376c0491d851bae34284d48dc708ec0fc86e28dd3048c372c4a702ed1b8e06e803f0dc10ade2e682b0855f0abc2cc82b68dc301ec7bd46db80f63ec236ac0631e590dd603183748d9f036c7d9462981d618a2107c3bb041d180e03286028d9b03941ec46c5876e3fc235ec25b20f1099611e82648d7301947ee46af877a3e3a353c0551dad1a8e1da90a08d4301e4759469f80aa074203ac05f00e9057603e815c83cb018c0f2416380fa058a19ac06506690cce0328332811b01ec046437981020de2198c06506610ce60328338866f019419b416180fa05820f5c06303d5079e03181e682670184099437781020dda047c07b011d084603f82108d2f01a47b546918df61bc2346c6fb0d791a2e38386a680271bcc00946438de6190a344c7031ee917ce38185f28d0f1c0c34f46778d1219da32bc6890cad1a1636786cc8d071b3c35c46818dd61b522c3c70b0b0d199e38586da8ccb1a1c372465f8d0e1aba32dc6870d21191636286448c7f1b8c31f45fb8e0a1a322c3c6ed0b0d004e2fd80128be717cc009465980d6405a327c5c51e1518f60438ee68c73015476d40a78106029a052c083014907c603581f0870702241c1438781120e1a0fac06b03e907ce03581f283ef01ac0fb4219810e))) (q (q (ReplayFast.packedGroup 6 0x311e2518c468d4b062435246e181ba1b825dac5e717692d9e06e8b66972f0f2c5cb4a69831e29a2765c3b90c51083e072820e990f093c64341638316058a60cc5ad18312e361e18b8c807b00f4046449d880e1272671c24320051b1607486c484cb039c13246b9848a1ae2357c0650d5d2f8e24f8be2990701647b5437787660dda633c1971ec92e1e0cb8164970b00f479647ab89521eaa5bdc19918cd2de60838c829367041c4d942f581e20bd2592c0f3102901e603c8eca8e0b01f40408b871db22e1403f8b7b205e2de42cd85931f4905ae0b5802d1e92034447e8195012103f601080cb0432007c0648f0d164a01a403383dd068603f4036861d0046033447e86210776338c035856504763b9c31384c9086a061c0488fcb0e0a0b627b9c1971ee53cee2408f3a82cf065c0b346038a3e180a7d2c51f0a5a1dea7d0c3d709a92b9e03e808115ce1f0a7cbc48909d13e560d781f09777045c5dd4f938392141a7c8c5eb0856165c2f046f98df23a8a7c7c47f08553e3612781f69f17080c59586d30ca53e26015801903ad3e1e0d781f49f0b1a24005833096eb15cc5ba85d89f03038c301479f8b4a0ad219ac2e90669180e3cf86029efb06742624c4f835a313a7bdc05502493dde24f842c94532cac28384ef14513dd607982789ee704347864f6d89a60f7a4fbc0ed13ed3dae10d8513036207527b3c0df07721b6a798c4ff00610dde175838d06ed18f60db863c9cb7396c0fe8f309ecb0f3c26248038fc207244014f6384ea151413c42ad894635b2154c08900d20ab41548f090b4e0bfc0184f6183320b5a570c24f03e517ee1c9804101be0ed41748ae10e7a1a547ce85fb0d5a0c2c23b83d895c30e4c02080df08da11c41858ae107b13d7603e80fd030e17fa524c46d08e211cc5244f5385d20ed41c980410e461b6c30d812f1ea33e741984c1b8b6613b460d85d4999f333c2ea4c7d8a3e31f217dc0bb002a0bec0504f4d895205ea321c61b0c86072a7a5c4a508613d1e2c7858908c9137e26f84c09e870e6c2f64f3f8bda15d413b4f3183f638e2383c0150e0d3cb606d808e8f8b12843e24f1d8b4210c277bc4a5081a10c2773c4ab019a0324036806900ce008c00f859d0b260f7447e8f0d08ca10fc35087a69dbb06a40f24edb8b6a175a759c1ad0da938d61208fb49baf2e041694d6d8a8a17b2671c06719c617da683c0cb017609e267dc01f002a16b40914ce3819a01ac033802311fa01de03b8620992f341c1c88c9699a3174c667c5870de92a2e339865504051b3e03e86ce8faf172478f47ad9bae052c70847ab8a96027c1d746cb8d9617623cfc01100022a2a3cec4ed0a091ce613782e48e4f1c9c24387388ea701a40338d6c8e731ce439385df019a0324263801f002a048c0348d5f1d651ce624687268e671e7c39947359562023a038c0710bfd1cc60eb85490bd91c9e29c87310e4e1cd400a802103ae3cb40fd8f308e631cd43d683d500da019c39b836b0a7614e429a83030e821ce439d83d709da1cc428283170dae1ccc341811708451c9e39a80cb017601ac03380150042343c6708edd19c61c9c29d853904f233b40eb8cd903f21cba393c06900ce32ec00f80151e021d4c3938f1f02461ccc08b8caa8ea73c04035806719c201a465d8015004214e40eb8cd903f233b416d8cfb051a07243af47358ea61cdc2388ccf0b8a1cd23cbc06b00d21d760a781571b651d4e3a9875d0bba3b6a3aecf010eba3c7429a8ef71e763b9a3a9c7ad002a00843a985c70a761e5c29c81d719a21eaa3cbc3d500da019c1b585390f921f5c1eb8797062e11dc3ce4cd1839202ec065827900d2019c71a8cd1029e36fa71ac06900ce07f4658814d19811d4e71a85350ea538d629c853b0176032c13c80150042075c71a4dbd887636f23c6c1c90f1938d615e8e349cb738ac0ff8e5a9e77171478f47538f1e078c3a94f3783f207ec6764f3180d2019c74ecdc319b2052c7004ccf8e6e3a742388f1f0e691eae00a802103ae007c7968d5b199e048c78f87ab08e21cdc0e487c89e5b01ac034806719c23c8e6e5814b1c191d7600f80150eba3c7c0918d5b80d601a40338f23196605546ad4f2380d6019c0a781491945333e035806900ce333a790c27d039213b459585bf1e6d1d7629c87ab002a00840eb806b00d211c43ae87370f9204c40e48dbc8f57005401081d700d601a403387350f560724667cccf029e36f278fc06d00d210342304f1d8a6a3a7478e84770f3f1e7c0f187569e3b1d740f187ca9d3b1cdc23b873299c7033406485c5098d1eb63d680cd019213123d6ce9d19c601a46f687ad197a3c2e0a58e2699c73a743d68ce3197a01a40ab8dba9def11c43ae87cb03c61cda671ce9d0f5a053c65ec06d00d2019c6878cbd087634123d6ce9d1dee338c034806d08ba3c2c15d87598e6a1d640f185350f593c2e0348e9d00da11743c44ce380d201ac0338e7919c6053c6e64f038a72075a77bce9d1db53b9e3d6875903c61cd276ec0cd01923b7276dc0cd019201a476d8ee7029e3b746ef4ee7819a03247478edd975a131a76dc0cd0192019c5d684c719f13b5e67b814d196d35b66af8d6d194e01a40338ed3828a32da6b6c0691abe019c6634d5f9ada052c0a88d5e9adb35b40a38db49da307ac79e81329d77052c70c4eb380ce) (ReplayFast.packedGroup 6 0x32423f87a488970334064844b0f4b13145b6444b8b9217342e285af08961f4c3ed851b8ece09f439b87a500da01ac00f801502461f1c08b84af177a10046cb8da50a361ac23e9c5af08ce1cdc2eb85c50b9a386c3b847cd88fe3c7a3e4c06d00d6398c21f8e6a8e6f1f2439b47cb890e2db23e4c7cd0f9214ec3e947c98f9a14dc3e490c90f9643f627685b306b9432629987cc8fa3152478e85148f9b1f442a887cca14b027c8644f53894242927a4c54b1e912bae2a38aea807b036c01e43a980c23d4a054c18301510e9e1d485eb074d43ee136826701a943e6369850aa1ef3e741994e25871a389287ac2350466099c10c4f6b81263daa1d6c08301120eb2879c0ed014943c60a88145196941362088f0c950f05ec0bb810116d1298e8268a63150d0f4e25f83d2a1df03445a780909da711ec5064d5f9abe331c7698ca69ed33da42fb50ed86420eba71ec5ef1c7943ae1e584c6a003093410a4feda00205da13ac0d304e93fa60c9813c84eb030413a4fcb9f963fb47f44ab980562ae2874c0fd02ee05ec0428f4102023cbc02b809105e200c26b8c38709f20bc428a4caba1ca35c4655814b1ac1439e1378234a1cb438c65d81511b71438e0a28147199543861618738a1bf095410c50dd8a7e08427a0c02f00563c347a080d121b723f404850d9856a0ac40cc813ca1af16742f650a199ee39f40fe8e68a13f02f485040fb848603ea80ec25703e528fe84f901d147d40268048b4e9c47172c86885a699d333a46698e231c51435608585a685ab02fc05e82d4a1a7173483650d184fe4342867c2990b4d33a68678ce8a1a30a040184a638962298a4abc9570abe25525c4cb891381433e0ff81f919b943362538555006204642164ce99cb2388c67450cb80ae048a57cc13915f1040e08181050b4d432625489b6a18f0b1c15850c5820205da836c2c720d9146e28d8586a187128c2f650c1802a008c033806d06520daa85fc35d11b928e623c8a3894fb29642368a7c947311cc51c50ad894642b2412c461104a116a85ec3e9215542ee104836d0a8142e605f80bd05ad42de16382b4a16b128c2714ee9896e3ba2859c3e9182542c60988ddc9dd3101c77450af89062ca2856c54d0bd919fe251867ea157128c27450a986fa1aaa853c4a3214b123c5fb50a18182132284fc401080e28f284ec4a70859426e2378a3481f703ec31d4f318b92169c27ec4fd1e61249e23c8926a0bb0c0c82e4f05862610c270dc4af0dea3a9c70d8f04970316c45c05013a026141a564c46f15911b0e23f8aec8d6b1b0c35a8bbca133150c1d750979f520f62343c6870c2d425635b86f699a316dc6684eab8ba63aac5e850938d761bd2847c14508852e9e0448ba6910f0724443508d89022bb2776ceed04ed422e253905694c312bc2588a609f9f10847e78c1498030af460042f985f202da844cfcf0a15421e22f846107a21312842c17502ee420e0278122959316d45645081821604fa363c6c709a93a8e06883fa8d1b1a34751507f879e2d3a83ec3c7169d41e600d802b02453bae20384ad1dd541d61e78382a0e7056c0ba4bbd822e2ef259dc5ab09ee2cea838ced908b50c962548547003a026c1928ff2a0df09f42db8290a0db04f4157506b849a03bc13b5069818213024a3c085128d418e06980c104ed3fce7f983aca0c30c040184f8f881a129c7c7505f881a3e3a829c52f20a541761fe842aa0af1034240842aa0ab0bc41c350538aae24f27e9c40d1fa51a3634686c2a0a3175c37f8685095e135270dc2c91c35296e2578a5a911307244444fd389023f4a827c5cb09fe169a449c1c91125413625b84af14d9411e2d08597208d412e24f84e49077157c41d504783de14b2532c4b714c941162e485a6a087016402a8430959b15145664b7f96fe305237cc46f0df12fce5f986d6a03b0ffc53148838392220a783c4a91e0d334613e8cd08d6f0c14580441da03a1adc20e50399aea147c6bf43ef89420fba643c0f3190d403680686d6a06f13b42d98eaca06709f42df8586a047172c15a501d8d02305280bc3d50af1316e17e8c5aa02b11ac23a8a64a0273aac77f500d8d06108a804c3c70af1401e2998870a00b0f1c1c147e583921f927feca9508d229ca1f7c3ef09c91dee297877a9d9f0bf40868ecf11f90e5e2528397078e10ac20788fc9feb17242964ff391fa0f1c1d74ff1805a23f252dc4b114b53fbe2528317023a10c27f6c02b005a086406988fc9f97033c0688fca9fd7065416a4fe996d23c340bc4fe78aa229627f2c27d050d104e20980309fc716c4304c1170c113f7e0888afa9fbb0b1c5e14fd7805a00740914fd585fe23f2667c4f50b66333a7e9c5c508b53f462108fcf8d061b5a7e5c219005e23f243ec55110f93f2629788789f87161420f4fc189de3e4a7dfc1c916553ed67da8a549f7b21ec2ab88769f771714243845a9f7303dc13c4fb58aae294254cc5510abe2a627d9c5510abe294a533c4b714cd3ec602c81d69f5f03ac8314fab89de0d727d3c01d03ad3e9601080cb04313dae136823497032e042eb4f65863214527a4c3251e5b073c28a4e938b623ab270dc2c305c136b61a78d6f8a5a14f25c4c55f137d106e2338d6f099a134c5c4841b1ae535be6b78e93099e386a6b7c41b1b5a133c6b74ee781fa17b2635c0e518d5)) (q (ReplayFast.packedGroup 6 0x16ac2d485ad08d211bc49a51019d8643ca7d4cfa907b543fe5d58ba3046543ce2d482c715a543c61638b9d02a22cc2869c00f0661432608b884c87370e6c3d85073818a02e4041808704f208c2838c3d709b1416e1ff846b083d1b962a3905a810b020c04286e4a0db1224594505b894a0c841d650598636417a57ac49f09122bd23dfc083010e1efa757c54b1d5d3fa601a86e09f8f103423e84609f031a7465e41e98d5e07a40b14a8b95160a1a58ac48d16293cb62a2871c9e3b12941908f1d15d52bfe2a48afe9e3f15241938f2c9e1708cc77fc0ef01453aee2d58eba976b0c1460a4747804e021c00b8083176a1d1a76dc0e501c630c276bcbd70aee2efa49aca4f0392237a444c88912693aee11281d2910b16ac2d68885039224a2429c4670bd216a40a4815302aa214c23c847b173a2d2455f82c705860a741718351171e1a4c739c5ab0b5a29040e488d490a705540a9811110a617a4739817a9d4b16a41638b9c90a7045c4294e7381622afa24bd073092d38be14290369c5706a40f3c23b03cd312e1ce8328897712ec6254a4388f6290a429c5a90b5a214a70dc11710a5379e0498234928b16b44a242fd85fa23f26eecb0115b90a962d3852d1e12095c15281f09b9b1294190842a9b77017c0308065197135ce26881a49ac706bc55a4d5d8b6a12b4770416589460592389c4a70e25341602390f299e3015c2154bc1880e2f02676c4a70861180e1e18602999b036403a4cbd830603a43154cb7894a10ca335c1a50c7e19aa5feced702ae052c6ee4b87970e055c0a58dd2970f2ff465a41e1970e055c0f04bfd829a33b25c3ccd9029a32c2151c1f703e60a8c7844b6d8056047256acecd15692b2624f895e926f197c1ec492d8a4a169a493c16b068522761238688902f0bb41dd83328fbf066c0a0432d865a43c4652415f8356057a32dc65b0c3d1f6e0cd8eb48fb3205c3f681e310d51f4e0db825303e11f262d781f70216033c09d47c7820e3fa23e0c04902451ef61e682f7016d1eee55e83330f6f002c00886d48f630bc483a47a7878a0ee426a47a580c2018c14a47958a8a08ba3c5c0ff027d1e260cc81408ef31acc5dd476f87660f6a3adc49f07ea2b523a6c92d08ee24da3a1c47b124d1cde25283ae8e27155421544b98972192a20ac41508c11c4676490708e1f08ec7c0470b8da61acc2858285084118ee02f90588b5f3c240fa451b87821cf228cc08704a60352225c3bb05da0cc221ec107170d0cbe0c7870a865b05440a58d5c83c3052c6e1412f81c601d2038c32f00ba01c40f0812f065a119c39b8edb0dea3a9c2e8806d00d601a41618fff05920ae42d1852d0ef10cbe02e807103c204bc19687370ba2033406484c70586119c76d86ff0d0a1bd475385b500da01ac03484b11ffe0b2415c827b087a147c3a1832f1bcd10f6036806b00d239cc6e68519087a161a196c4670e6e3b6c37a8ea7019a0324263832d08ce1cdc06680c9098e3b6c37a8ea70b6a01b4035806909623ffc7438e6b0592147c15787610a5a13dc27587630ebe14cc2a8835d11390cb603584b1065a3ffa097c1e100e2119c3c487371dfe1bfc342874d025e13541ea8acd0f6e15443d841e18896146c06680c9098e1cdc0f087a500d233342d78d730296358a2d7c14702a236ea0f0c1e10e6d146e0388737003e0054091851b091a1e9228dc7270f09112e3dd812f0e4d01c6038876e865b0cb47354071825e033406484c7197a1cdc03484711e1637b202ec05d00e2174422540718e6e01c423d8071019a03242d784c50a3516be238873680e30174038844a8a3716bc3dd85cd0b922db43ed847f0a35112e39b87950e4e1714258878880e3017400f80150ba201c4255844b0f1217345b6847f0582135e0918752889701740388737095a1e2a038c5d100ba0324035801f17020b24869807100ba1744035801f002a0b04678875302461e242e4878f08fe147c734407180ba03242e880cd00d2019c21a84c700e20b04221cddf02573aec67c4071886a032402e85d100d6007c5c082c920d901763e380cd0896032426387130e6e01c42e885af00ba04ac38885d717021bfc125868509ae13540d081a30772192c315905b0d3a3f1c2e78517066e0b0c387412b8ba216bc7528b810dea092c35d84430b9618ec774812a8c7701a43d3875a88872e0412585d10b5e173c144812b0f7a157c3e0412b9d4a1bd435d84071592110c095863a8f8f01c423d87368f4f0b0c5fe474380da019c28f8d048e27112c097432f8296135a196c069051a377a0f0c4b10e4d077e1ea836a825f04bc39b407188961cdc0388727025f12c425787a680e3112c06680c900d601a43dd832d00e2371c26387c880e30cb43a1844b00d2019c00a802100e232dc3e381fb0ece37040f181d70a5e1f6a038c7bb0e261cdc06680c900da019c02e8131025604bc3b385cb0fb6131c3d281df03c233e40388e86865b1d0c22587bb0e261cdc06680c900da019c02e801500421f4c19685330a6e1f6c3ec81d703920cbc0ef81e1098e1e94095812f1c9e01c466d432f819a0324036806b1c5610fc2638e2e865b1f7c6d287670b96155c3ed4071865a0cbc03980709b4b0a2416147d385861f1e39b80cd019201b403580690b961f6c26387a51b9a147c6f347a589621eea225c44b019a) (q (ReplayFast.packedGroup 6 0x1aa436691091fb906ee09e8d10837331ac5788aef08aa34b40dc81bb088a34ac26681b71a360d246918ed921e30ee41ea8d271b4e3f7429f82eb21e131ae01780b70f7a0ec41e88d271a5a31ac68c81b71a3614fc1a98357069234ac6488d2316ee133417590f10d9931ae1e88d2d076231aa899c1851d7131ae1a98357069234ac6488d2316ee1334175803b0d9a31ac35581fb06fa345c1bc81b10a7e346a630c249087e147c63050658772419287bcd21031a34440c48d13020e444c78650d38786147c19942fd83fa04ba154cd231a4a0ba41da80650112454488983cf1a2a0aa403380f3224e3f8462282511a32346c690851f030643dc89142a981120f3c68a8d251a460f548898af115de32441b58b450a2e147c68c8ba3049e3f8402d8f8d03e600ac89982fd055234425a2c2e9076a0194199814b0d3a347c688844d168a1f7c3e38d19053a344c1248d2100fa32f27eed15107aa349c6d383b307b12cee88982d785b60b5a261cd230986349a293d12d22a20f0c032824500fe192c344862b0a4e183434e8b3b1fba147c68c8ba31f1a345c144803900ea44f4688843f21a60cba7eec07f048a0f0c59d806522a2403c799862b0d3a444c504914b066e344421a913d1a323f740a04b3b80ca4544315869d22262bc428b8a0922960cdc6888435027a0504140810b22422cec7c48d16a1bb091486e516b8a2e147c68c824f1f1a09e413b90ff0a9214f415d8d1ea2d33ccc6275167829a34aa8a8c0e91a29444e8a88d2522260d5c64851538692348a8a8d15122c234a41da914f1a22064c689807d02fa454c68c80631a2a03a40cc8d21048e3e8c7ce819b1a5a0da46958437171945967ce8336a2c345841b38c90a2c70d3c692516186c645328afc14b1a2145760738d14a2b7444469051598a5607ca8abc3b70c7545561e0914aa2a7453c68880bd019e444c6488ec3003618a40f8514fa29e32440a58d14a2a3444c648514f9a2a44160a69104a227444c8a6cd2b227f055c68a51139a2a033c5788aef0296344468f91131a320a840fb913f03e214a42238f08a22745340a58d1106a63494070817d00be0664690824b0326344c03e8fa31f3a453c1af91130665453e28f83531a4945361e2914d1a5a066c5b9514d87860ee4692834d1a51452e21f8336a29317bc6965147843609da8a2c28903e1050e0cc8142a2830f3c6964b45876a093c0729145228200cc01c803b1a2e348c0d78b44a28b0194306860f1e9e0ccc28b8bab03e607dc68d802b05563484891817d0312450e7868d12a28303941da8065049e198c3e38d1300fa44f428b83331f3a44fc1558d21049606247d1513f83e200ac09f513d849e2e8c0fb91211a2d44ee1768332a273145c1298d1b00c2448c7ce852b066e349289bc0d3019e17bc768c4c91a5900360c68061051a001c7d18f791fb600340f54007800e0024768443d84ae10f468c5135846e093c1288d191a4206b41468c6183d63cf46304faf8ae23eba86ac10921a93ce679c8074a2673454079814b192144c60a5912f82763442896c1851a2944ae22c8d2c9d730edc75c5129869e34a2893c06701e60352892c183047a1a22891c07f04863e8a890c1fb223f347c1508d18a23b063468f82a11a21446e0cd813ca23334740ff80eb047e15c413044b389660f7a88bc2db1a3d44560a18d10a2270ba4691510586d234aa331c0e500e918a61508d1e89670f0c35190a3066e441469384b30c5234b22b6c2450422198c2b651118536347a759c07f1d65443e0fe8c91221710f47b6c3671a5110f628f83c301d615c48858c9106d234ac68a8f6d0d5a3e74199833705ce0bb488284371a4e34b41e7843d0705443628f83c31f3a3f6c199801118f9442e075824903fa180a884c38b070110f60c0817f1a22344c7a6843c98cf2bc457785ec8c5305f42b880eb076a44241998f9d0d5a18a41ef838b099641d4633802d1a2606240c38d211a220aac09d510985ce3b22882c23f0ae2002c07583b500ca3dba7c0c3c30a3e01fc124806306661a6c7ce8f330d720a247398e371f4539ce0708d149c6f26cc719cd131c2f05fc68a4b2586ae34941b08d2300fe0924031851f07860ba468a8d1f164a34841b383331f0234a26abc51f066919ae10681830cd5115e26984cd1c05113e23c847b1481111622784450b4d115622a84571e11331e70b8cc7029e36d2677c14f02aa055c6ab474d8e861d323d6c7ad19dd36865bb8da09b4f38cc6d383911a5138ce1c9838d1a4d38c671b8e31047a38ca71bc239048638da37dc0e50df61dba138ce7304de43cc1b4827104de44142d687c12211082e2d5820aa21316a41638a9510a63132882ce7304de43ca7b6c3b51ed939ce2d4826f058e39cc13885ad04de2e748418151152939ce88280e50a8a39cc01c85a904de0b1c881808d0c36183c03a81fb17d2441e29990fea20b16a413782c70aee3122881c5a9058e2c1a625c0530b5616b46255101871a1dbc29f90f18d560df41bc4fdd85121ae2092c0570249312e1788c4a9d4b16a47ee4e7384de39cc752476f871a1dba739c27104de16a47ee85ad02a22da454a42718b5209bc16382711ce603fc5ad814b173939ce138826f0b5243c254ac5a9058e2cc2138c01904e209bc88049358b5616a449a8e7308d62a540e488f4926b) (ReplayFast.packedGroup 6 0x1fc7b0824f1a3a45740568d1104ae34840c680d301f200ac88988fb021500460088d13021a00b400c801f004a00ac5788aef03e207cc2928e22820f007c012911301ae454406a83cb1a51001e01580071a32061c12b9145000e34640c38257015a34440c7818b1a4a10fc7b080f9020e3de403f902f1a35041e01581070a2e07ca0c3c5ef1a41001e0568d11000e0a340f48d20800f061c68e818b1a4a147c0c480ad1a22063c21f8f6101f2041c0038f7883d3061c68e818b1a4a147c0c4911305120b5c68f4189831634940568d1101f209341288d1b1a420a340c4832e830f45740568d11031e062c692843f1ec2147c88780a8821f147c054cabd0f6e0ce2008c0a91a3202b46888187031634947b0851f078600440f48d1d22ba442c0878c91051a0dd469041e98022034c0c58d250152346428f80ad1a22444c12682511a3634840d69135051a318421a843b021e34b4695915109be34a2008c18b1a4a02a468c851f015a344407c801f004a444c00880d722a2035469483cb078e34b40f48d268023062c69283c30152346428f80ad1a22061c03e80611ec2403c3158f330d3a043c0f58d1d221e31f40088131067107ae0568d11015234640878d1f051a34840f58b3a821f062c69283c3015a34440c38f6100fa0184315869d201e3ccc0548d190a3e043a0f5c18b1a4a0f0c0548d190a3e02b4688818700fa01847b08289020e058e807862b1e661a74087c72503d5041e0c58d25015a344407c801f004a444c06b915101aa34a41e583c71a5a29a469340a98056043c054915d15c23472054c10f02c600ac1548257049e348468e810701510aa6087913c82c7062c1e18d24821f00ac0878257222207c2087d13b0a2e3484087818b1a4a0f0c0568d11030e01f40308f6101f2007c01291130c563de434e8435087e10ec6968d2b226e058c68e8a1706d234a464890a31a4e0d7c15441638a2e3484087818b1a4a0f0c054c0ad1a2201f403080a91a29043e0c58d25078602b4688818700fa01847b080f9005a00ac8898289021e34748ae81f1206218ac0698f570d3a23f469382ed02c60ce447d8d2c87930f24694437584a2095468e8d1b22ba07f47594355815a344400f802522261ebc07b8d211fc20a3468c400183fa0bf400081e48423060468a418b815a34440c58c9106a62dca0c5c35522ce34520c4cf3d189d043e127802b2289042e7bc8107851207d2056c189015a041c689807d021604247b08af115de043c68e824d049e346c68c818b04222c9464883750a4634921bacd1900c60f0c73990308423062c32480ad021e34741278d1900c6041c689824d1a3606b40c4807d1ec245b481882111a4a31f4592807319210846056810f1a3a093c68c80630312041c689807d1ec2062c8b6903122a244a20c5c0ad021e34741268d1b049e34640d680d31ec200b47db82110a7e45ba087c10f1a3200ac084810b15e22bbc68f82a103ea14a4496410f821e07f488782651921043e8ae810f1a5a0f140c58c91221609961ab8d248317062403181071a2601f47b08fa31f3a403c79991130316349428f8c7d06ea00441448339086a05020c5c189020e344c03e8f610c7600ec8a9410fa2b6018c8ae8189015a041c689807d021604247b0802d201e19b4799810f1a42062c6488d1504ca15c47b6418b8312018c0838d1300fa3d847d180ad01a600b40c5910d1a49062e22c80b70a2e3e62087c0d304aa346c0d68c7d021e34920c4c1071c65043e5788aef08b2148c05b40ad821e349c0568ff0821f0efc012801f222602b406a80d72212346403181071a2601f40848f6101f20624692864b021e062c696464b877e009400f9113015a035406b91091a32041c6898f6101f2192c7684189a212346428f8189004a007c88980ad01aa035c8848d19020e344c7b083bb1c2e1eea325c06300fa062e0c5864b1ee2058a0c4c025003e444c05680d5031234848848d1911de34941ab8c9103fa347c68e829d05b642e2477c025003e444c05680d5221234640838d131ec200b428f910f1a3a449c07b8c911a2a34a40bf820f22dd02b60c48d212212346447780ad1a4a443c68e90491a3d02b68848d1922763d0c68d81ad020e344c7b080f907a20f346968d270316124c29f80ac91df44ec7a18d1b020e344c8b98d2507a20f346968d27092614fc4775173a212346489d8f431a3606b41d881071a263d8463e851f0ca23acc34e818b22e634b41769175879e349a89dd13b1ce6324289dd1511ed93d0e0c48d211e86347c14e8e369e870ec48848d1900c6041c689807d1ec22bc45778fa31f3a44ec1e68d250a3e45cc1748d23005a00ac10983870a963d0a8b9c3b1066544ee0838d1300fa3d841d891091a32018c3258f711f463e7407c8d2702c634b41e88d250a3e44ea8b8c3bb22df23f46934189803e0094889818901ae454406a8d29079645228b6c109020e0f141e183bf1a5a3494693810f0f7906260838d130312442468c80631ec200b401582191a3606b48b682110a7e349c7649148a2db01f47b08fb72062456e1e1914b877e349476c8d26a21318a4884513d805607ca884c02b03e13d867b08237005607c47b0824b22b53d861248d1898d70a7411b823f1a3a0b6c7b044cd832238dc14e8d2088ab444c09e444580be13341db91510d12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61c0dd8d1b048205a46949151034a324402f80b300fe3e8c7ed8c4f05120934055806d000e444c1518d2701120354128828d9a420a3489742a38376346c12081691a5245440d28c9100be02cc0f5c1ad03d502ce12681bb1a3606b468f8d1d015601b40c39113016643dc12882db01aa09e4044856f1a4e14fc2b6424d8376346c0d68241034a324468f81691a52454468e80ab00be0ec41e883cd1a5a349c0f584cd031e34420f5c07f201e198486e41bb834a32440f58d1f03f6345c0b48d2922a23474055806d00be444c622824d03760f441e6856f05b634b46938d151a42020412481831d7107ae0b48d2922a23474055806d030e444c68f82a3188a07ac1d883d1079a345c6968d270352020463f82491e660d5436a42a39a3e05a469491511a3a02ac0368187034a324402f91131a3601fc1208e351fb63ccc151833901aa0ec41e8900f1a5a0d562668c5d1a210ce668d808904ea349a151cd1b00fe45440d28c9100be094469090f720c909d629f873e83d705a46948d1d015601b40d28c91222631141268c83079a15bc6918d2700761bea0b4cd1d069e02ae8b080ab1a4a061c0d28c91222634a48a883b503d6349c8518f9d0d5a05a468d8087188a3f8468c8275067215bc1ed8b7704920d5464181fb1a2d09d60348d11034a3244108820f048e0dd20b4cd25030e06946488d2903d6349c851869b1e6605a413a8d190482313c151820f051238dc688427583d6349c05591131fc214fc3c1416983d6349c6928d290156444c13a8d19049e05a460f4275830e069464890a30d2a3edc0d690dc83d7349469483b5034a32448a880ab030e017c003911301123f8468c81eb04ea0ce468d827904a2348487b91231f3a3f6c19b86b9086a0a2414691148673444c6838c4484eb02ac88980891fc2346413a8d2485470ed40d28c9122a2017c68f82db1a4243dc14691231fb6313a13ac3b5034a32448a8805f000e444c124835503f6345c68f82db1a2a34840c1824d1a36448c7ed86b9051244c2126c24d228d07ae055911301123f8468c8d291a4a0694648824906aa07ec68b81eb04de1c1c77841eb9a5215d45788aef0bda0694648824906aa07ec68b81bb1a36149c69681870736348c1748f8116e62d1468a41bb849a3a5a055cd25030e034c19c85eb015606ec4a182791a5215bc0f591071a3107ae1d881a5192209241aa81fb1a2e086c68d8527035a0a8a0ddc0ab030e09d468c81bb03d634a21bad1171a4107ae0d28c9104920d540fd8d171a3e086c16d8d1b21ee149c10781ea837706946488d1501c20ec406980cd018e017c0039113142e0f1c1248d2d1a4e06140408fa31f3a2e44357843503750d560d28c9122a2180a13ac0ab0bd60d5413a8d1486ab1f4c590823284eb06940568c908157061c0698277034a32442bb8d2904ea001c88983551a32347c68a80ab22610d560d28c910492347c16d8d151a42060c1078d27079e452219cc0d315e22bbc79f83b101a60694648805f18ce3d8c10f82271a36345c03f81ab1a3e0b6c68a8d2101c2060c121900f0cc2338a151c56d1a5a14fc8ba41878546346428f8d2505463464124911300da0d3c1a983491a52348c19c8c45030e346c696807f065d061e889806d188a346c0d28c911a56145c1aa81870f790d5669490f109a6345219cc3d1079a34b46938081065f0d2469183531a560694648912d0889072e0fd81a90072198c0e586450c250a8e28b824f17462eac7c682a31a5215dc4a182770466152429e83631e010a8e28b8bab1a36444c122824f183e0cbc69281a519220ec48a885271a5a45ac1e785751a4e0bb429f82a321fe09d2151c1a519222e8c68b8039049e07cc0d38f8d00be2bc4577826f111e44846888d1f1eba0a8c7b98d12865f093c0c483c885df00e479c42d79e1207ca026c04d1d850aa68958d1083d300c417782f703d2348a132c23f1f4507ae8a08d2683d31dbc69341a59a2a06948828d10834b3db468a8007222606940bf91428373001c22a41a584ca06941b08d22834b0ed468a9151000e0ba40dc90411a5a13440d241b985d234541da91511a56134c0d2cd15000e444c09e843506621a6431f81a483170ed41d1418983724562099c10b06a60f4468e8133016e061e22c8b7282c7454412b82531a42346c0c6807f20c904ce8a882e705de0bdc6918d2707662eac68d85712201042e7c681079a2a02b668f80ab8542457a054c00716e63b5468f40018476001c889860f1fb600045b982890275004609e813b088e114c867400d830a2e2a003c02d0316349400383b122e1001e0568d110032001c68e8d1502963b7c6484007831634940088d190a3e001c696800d020e042c0568d111ec2443c10880a8801b042c0088d19031634940568d111ec202ac28f800d1a42094412a8d1d1a36443c21e8e351a52194434e8b911aae130a055c0d30216004468c80071a5a062c69280ad1a2203e4055915122ba34a468e8355049a04cc68d86310a3e45a2085c0071a5a062c69280ad1a22444c21a843b1a56042c8a881071a52034c26f410b815a344410880ad1a2204c40088d19031634940568d1100c23d8428f8163000e34b401680811d92349a008c0110216001c696824f1a3a45740568d1104ae34840c680d3222623ec89c410b800e34b400882531a36) (ReplayFast.packedGroup 6 0x1d4330803700011ae635c8ab10e450ece03e86f0801b0ecc074800d20f5250e1dc8fae925b0c14806828c853f0b9414f82e291f7027c2a58ff28be316ec2f848ef88220472446cdcd0b422baa3ddc367075d1ede1eb85728f5f11fc09047a99c8a39f40fc8e688f3f04445ea4783829a32723b7c083045913860c3825709c11cfe2068b1a8e4b09e411642b38b460aca383c4791da51b6e06e86da8df7157c4f246eb848e090c72b46d586ce15e2220c5b5080e12b42e9909308811b3624490bc8a53127c294432f89420cba35cc3b50e791abe10e906a8d47129478246999eaa3da2344c4a51629199613787948cc300d4666451b886e146a32dc54521cd192e2dd8ee88c9333ec77341498292438a322c27f209d18ee0e981d703622f621dec0551df90dde1de838d09a20ddc85486cc89c3165c3cf448b893e122c27046318236046427e462986320e9230ac36706c21eaa307c25703ed180e18284751bb917e625886ea8beb15144a245838a0614f2222c54504de111487341ef8bbe38520b3c16708c107060f781c08adb0da46af4529891610b2293c4a3165e0b82291c3410b92103422d451988e642c2283c1b50a1a2ad226fc4df1556157c55644df8aa2155c55444d38b921182266c18503062e02263c3f50921130e252842a896701fc2fc445989ee411216bc46101fe2092159c2b3056a095c16b44559c0e371c0a58cdc88a719dc1434449865611821edc3b507b50c2e020830b0cb6023a223c46f1d5511160e981d70a8a40f221ec11b0852418220fc4890245104e0a5814d19310f3e12985011dde315a004c3bf00110f3667f838f19f90f2601a803f008233521c0c381200a0daa1ddc3bd0cc90e8e0bb804f02e90e7602a805102f10dd61828fce86ab04142094339809e028a197c5890b263afa154c2a9065e33140fd8e04865f07fc0fc8cc2855337dc66081fd1be90a8e36986710b06141a146c3050a0909d61918f4a84cb15f420f42618a9608d2129c02d003a0472126c11710a1084652481bb08f211ec51941e988f2290a0ddca49037629b20f2c3e91d8106ee5248477147906e652e84b1150106965308a848313065c78641878b2e1694159416384de0b7a09dcbfd198d04ce18b8cb6821f152428a410b8b122c42083c19d098d03c607880a08167168c2ca82b0815b0e7482a40ab81ce0992054c4930f510046074888c80130bac5ae40078c2619b412f40018002453c68840018002035c0d28c9100be001c88981b9086a34540088f4f001244c40ab80ad1a3e34ac68c829d08a234846928183048e3e12004c001001203dc69481b9076a0edc8958d24802300240dc81a519222bc457780111a32042c2e480ab1a56111c7848659223e00463548d15034a324405481fb1a2e347c00881571a55004600080091a2a03dc69481b901ae0304003911315e22bbc228844708a611340088d251d9a34b41da8b4709a20f64691838b186e3f72054c0010012345407b8d29037210d40d28c9102ae34ac228844d1a4a34b41da81850152091c68f8c6b1a4100260dc80091a4a114469580ab834a44fc6484009834a324468e80091a3206e421a80ab1a5a11348a640ab8476069464881fd078244b4054c00101ae043a004c007222618a409d4001800200241088d10801306e400081071a4a069464880091a22063c696844916e500260048d21020e34940d28c9108a202a2004c001020e34940c68191055100060b18d290266041c692806d015602cc68c823b034a32440fe915d000e444c0008d1b030e348c01d81690c76183404080091eb2349c0f283cd05122d4c1464187820e0d246924001826602ac0598d1904760694648915d00be01fc7d181a5192202ac0598d1903fa058c694860f02d2348c0838d25068e00020b4c03b0cc5058e08391628267452c083c1a5192202ac0598d19047607f48ae8602816702cc05591611a5215c41dc82531a3601fc12b8d21046e0314035915d034a32441268d17035e041c0b18d2502d234b40998341226d05a60d28c9100be001c0c891570d1200cc35481e882c70ee48ae81a51922058c28b8f87030e06bc03581a51922001c019803b0062348c18881d682c715c40b48188820f02ac059823704a6346c8b08d2900fe058c69281bb020d058e0d28c910a560cbc0998d2c820f348c0d28c910156347c8ae80b3046e094c68d824d1a2e4584694832b05d20dac0b181071f0d058e0d28c9100be001c8898af115de145c29286a300223e740b18d10849b00e40ff81ab00ea18342fa90028377069464881ff1a2e06bc5a34187a23a18ea059c06b015645740d28c9100be444c0598d291e2a349c04081bb1a4a061c1dd82ed03fe345c68f8b9f1e323e54150823f0a2e3484688818d1f3d06ee0599128830f02cc694806b2226061c69683cb0a32035413a8d1a830f0eec04080ab22ba0694648823f225a282431d851700722e7c68b40b3815606946489113030e34940598517047e15c40b4818903fe345c68f8f191f2a0a846908d110bde0634696820f1a4e0f3c5d34189a2ba0694648866300061a8c34d866d04c105a62b883b5034a32448ae860d0c2a3d3c32f84b2816702ac12d81a519222e7c68b803903fe198c309866d223102ae68e80ab02d234a40598d19049e061e2958188816705a469483b91a3a)) (q (ReplayFast.packedGroup 6 0x234607f911a8f0b2eac3c2405180a201540bd47d788f211ec52347d589d20fdc37645d78bae1bdc35986711f860a1a3e6c10521951f2e06787c5817a09da3cdd02115c608ba3c2c78503e50fee05f80d307f51d5650b87548f2f2e54172478f8d3202423c6c11919d911ae23a846b14311e16127822e8ee317342068760864f0c9c222476b93fe157c500476788e611e451a4765861e0c4a0eac02f003a0752216ca6514fd0d66216835908611d8e05e90688ec316b42d385e508591a6603b86988ebf16b415484848eb3426c520475591a211bc46a4751816208ca3a2cddb029633d23a0c22f141208c239fc13702391cee678842c8e6716c48284731861e00c2397c60911d91cae08c85748e4f1544500471f859e035238cc11119d90fbe24f83ee8e2f0c0c23ec47d0e7d0fbe23e84e28747128c17282e10e722cd40ce819518260fbc0bb83a3161d1c5616185268e27027c25481768a4f2f2429390b489b7103426d41e183c21c4c700814f1b611c4e0f08cc08d6f38747128e20803f007c64b838d07263252324c2c305c918c6117823304f303bc13c46299d9a3ec22bec9b302e9040e0ca8174802b00540814575802a29a21dec0150779155600a86308a4f0054293443d802a10f21aac01506a913f600a84fc89b7005479844d7802a3bca245c0151e29121600a8e22888b005456c43cd802a1c4a196c01521f50c4e00a90cc85f700548684269802a09a215dc0151de1035600a80d4856b00547544031802a00c2154c0150aa90a7e14e87888527160414641658a961c7208fc3050c0615ec2be8bf30a0903f635b8adc819711e406540cd8a96027c11940cb8d6e2c12038c29b0fa501a618984c280cf10fc35c405d81ee3f82011c0ff0279008686a813c803f0f3464940158046005429a873b0a76155c3a04015819a032c02e80150e5e008c00f8f3b024601c45fc82bb090a008403480670a6a14e439987d5022e07246508d59029e3612066c0cb00ba008c038872f17f20aec0f1853b0aae1d92065c05d002a008c00f8f3b024601c4242806900ce2bbc6ad90e4819310ec664405d819601c400a801f00ba047455e90b480bb01c402e849f019610cc01180cd01920d6c264848a80bb032c07e872f00460aec00f8015024601746ad811f08da14d43cb411f8eb2008a02ec015003e048c065805c81fb1f14065c78d004501c6011872709561f2c0384021804600540108f0280bb01a40338caa80471cac011805d00e21f343b587851fc61dc205dc46f1ab902a672a8d0f03f639e2051c1f9158d01b60968191052501ae2a3862880471cbc07e806b00ce032c011826f0a8a01b438b86490bda0cb4154406d8e5e14dc05d80150946128405184448047032c29b801f053e032c1fa84a1093e1e3c24184db09460bec0648165002a008c194802103aa007c08f80cd070601b4034871f0ea235646bf8d7d1b0636046b280011b0e0e4c054429f819603f400a8021053e0b0c0e88aa90a6e15d43a88bc30bd90a7e14f82b5002a007c08e802103a203f429b85750ea2135c38f8b230bd9135e07e895e856b005400f829f023a00840e883f5019a032429b8751162a1c7c2448aed0992412a14fc3f50e5e01ac034801f002a2ac4091879b0bce16442c482b505720b6c2bc40cb89ae1c64398829f0222008400a81d1019602ec13b87550912376214fc021002a074406580bb04ee1cbc00f8715053e1d14091875e8e8b0334064806d00d212247e387448ebf01ac03382a9017600545118b15065a02943a885471dcd1c6625187188e6303f4036806b0e6217b42c4858d0b5635ba196c06b00d2019c196875716a207f455b47578296051455947318192007c00a873104521c645118177024641342448b1b0ea70d6c27447318a921c5c064801f0a7a1cc43a98f0d21091d560358067055201a45c381e1195607e46ad4753819a032424487d70e8b132485a47318a9602ec00a80a31f4a08b238bc0fd002a00841658730856b01ac03485910b120ad226bc4d70ece1c5c3b0875f01fa01a4033874505861d4c09d8cfb08ce122475785d90eae42543aa47618eca1d8c2a7852f0ec12c5603580671aea32840fe8d769623362465281fb1aed135e6d287c50912007c00a84d68f8b01a4033813a8f3703f405d801514460ab43e280a48f2f1ccc3cd87970ead2bbe0358d5b1b291e5e03580690262372c035806900ce04c43cb8cb2956b07ec6e247939eb2183417e47918a922512130c09f04c11e3e29b90c0885310a486545c38b8617823c6c487091e01c2397c72f0f1e1e343c9854f0f211cbe3c680cb01760054010852f0e5e09e40eb8ab5155301ac0338ce88f1b1e34299878e8f1b2ad4036806b15521e34720851f1c511e3629b878d0e5d2aa600a802115512ad655a8aef058d2bc60ff8ce095df14d42ab878e957b033406484c8956b1e4c29d82c69563127c83644f9894e10ca081c5ad0206109c1de431589f23c4418a851490c3218425b8856955b001486d4aab80f6020469a4aa98a6e075a006c4d100192a161e1833694db122424f843294d315542184a5d85d2290a524c43b08723a02521c06507863e7a223c5b5088d28ce0258ec3017e3d6c5cf4a1788d611d447043df877215c41ef41259ef6049428a42658d660992504c05103ad1bc60a78e0c8cc3) (ReplayFast.packedGroup 6 0x153c3f8463183be0c6c29b87f70fc220042f5852f00da174451387fd0c61289e21583fd19a2244c27a88068c6323d431848018a5e16ac18d85150b42166c2ca85af0a6e077c2e887e10f521ff612d85b70ba61bf43038801101215cc1eb87fc8f5318c416187a88c630da41618ce883bf077c18d853717c61684087880885f3067426441df893e077c82c8ae283bf1744161856f093e16ac18d8af5091241645f18f0f0b2e16842d284110a5e043c08e85b3003601242e981f50dfa181c318825b20c615cc17c81de8c6342843f141ed975607b43184a258b9a169c230829d0121286e4a88339017e0862509ca991505283685a83631825282e6c68ca903f635ea502c0bd1d451c965398a8915462f0451340b9810e020c05c80c50e49280e01380290a0127ee72d8cdf03f233aa4b8cecd12e122ee3e98dca84d3151413448b9948a0f5c50948b1917622c445c811f1165180e45188a70c062282424c54f1099211e4fd8847080e21224d5c47b1355280645788ab915a153c455485788f6215a4fac9f5144927fe7fe8a4e93f710041ff885493f31ac433c829490af11cc42b498193f225b42de898093f316fc2e08a7891c311ec23988e091eb3e340fb825705c51d563aa88f511d211a446f49f588d2286a47dc4a911f527b67f58176907320e4518435580620d5407f845e81e33fcc02780f101420e940608fd493170d8421541c7838e0e924c2c54307d61cde18b873692b30c147e8828c92af299c53e4955834a155c0dc49539f663ed2319c5a50c652546785822e929f1324273494d8a162cac1828a2a917b12fc45e4895897e225245eca631d1d22560d28e8e90730c1452c4837833a1584262434382fe06041a18f2707b920ce76c8825005a1c42418ce9d03f63c8a3f2cda71b42367a3e2cca103f2328a3dfcd310826350a3c6cfd90ac91dae12882768cb319645a582e28eb71d6c79b8cd903fa38ea3adce5d15e238b2396c49306ed1c9e672853f1a111c5e1e584e28e1729cc25b8a88834b29840d246338b460c020d2ca6b096e06922b0c0d31f99146617282e1166a09443e24505893e123c20686c30b8a415c1a482d689fb13b4496447d8dca0c843c64447967e13f42424445871a0e4c6a9440b8b021082149c2930e151026043808304650dae2778b7f15da2f42134c7bf04d2379c06a42c1941a11bc50541c78f7a0daa0acc4ef0a0a41742c34013802602aa036c15900da11e44f281c700da11ec0ac89fd146a127c23e8a0520b20c0c60d8a00838f01b423989ef02b305640368479129a01b423d847302b2253c4a88a3512ad0686181811109f1056603684790342056448d41a1834201b423d847302b2071c24f90591239071e20484a7106d0686036847b08e6056448f85b70baa1bdc369891d08fa0c0c60a892082b30564036847910620684036847302b2071c24f90591065071e0d0806d08e605642db8833038e20e20d0c06d08f620dc0acc06d08f22614036847b08e6174416084a702b2102422281a082b309f42db840b088a05643938a02888b1b342d682ad0eb60b4483f8090881701b423d898a8343416429781a10a9e27b2204d05913d1071e38b8b7e82b3175437b84ef16fe1bbc181815880db26440368409038e254c2978954881301b40e3853712a5071e44a84ef0392404a0d0c49f09124164534851880db01b42a8899282b30ff45f140fd82360464222406d8a6e01b441c85b700da174c37b86d3019b1f945e8406d8b6e174c37b86d302b201b406689f513c20334520855f13fd03362db85d30dee1b4c0ac86df09de2f4460a81c30606033460a830309de16dc7c7835d116603f445841599242220c5e8406d8b6e01b44c685450ba61bdc35986d317a23054181815903920a14459905b11690566564859d17c501b6299806d117a27b44ff89fb0392111a036c5b70ba61bfc34284f504fa10240d0901109b201b40ac84b113d505662db85d30dfe18cc0e38e2f01ca0562204c8b906ba27e20d0c1a303421dac0e3c6f70da62f4460a80450dbe2b142b184f50dea072481981c70e5a22d420584090ac217fa4aac9550a9e25624fac5b70ba61bdc35981171df227d2576c1c30606033208fc475023d0f7e07583de888311bc220477d81d21df23e6c0e915d9109e21387cc962b17948744aab80fa2aaa351c40f0d452c3e0bf8b7d03023c9c5ac4b058bc618de11a86370465011e2f28047009205ea21ec4250879250e11f89428753037c1d44aef81ce4492008c185002119ae073866a8efb0ed43be4aed830a35ca387c1fd0e1d15f63c5857c819b033485d90a4933f11e4239899e95c711cc4114add803a027402b8ff28653015c1944ad98b920d04206847f1049016e04d805a957b119c274821095530d042e4840d05ae2bda395c72b006129fe25190c514451c5624487148a3314644f84a69827e1e2c2088f768a4711fc2914a6788e611e451d4a35893e28d252fca5f102d296e23f8af680cf386470a8d391c22384c0338db4948f0474018830f0ae910b652d842c83d709240f54a1788be0d1c2324759a02a1d622d9c5b3142d1e362d0878d088906e60dc84af14cd29062538a358b920d0423f840d05ae1b0a50cc19d0332117226bc0bf017a030416c84d6935711cc4d54a178b6a16dc4b4495f8a9625ba26dc5ad09b5))) (q (q (ReplayFast.packedGroup 6 0x26e20f6c25d05a61bdc36988af03da0f9c1cc425d85a61bdc36988a71f8227020f6c2d30dfe1a1437a86bb0dee1b4c2d888af03920d7428582a30b020c0c08884f91f1e26ec23389b1034a423c585411f85a61bdc2d881c503da0b4c37b86d3038a0c7c37e86070b62236c08f87a30f4222e40e4835d08f61edc2ad8ee10a160a8c27884f3047e097425a8309022617fa0f6c4ef0aa242fa059c1cb05a61bdc00981ed04d202cc45682938aa222ba0f6c1cb05a61bdc369829303da071427041ed83da07245e889a48527072c00982698526272a0f6c8db0aa223720e5c2570396151413786650cb602640f684a70bea1674804809121be00ac2bc835906c60d6c63c41ed84d2095c0e581ed05a61bdc36985b107ce0e6430143e785a61bdc2d881c50c063eac4d2431f948a3f0446a42698396095c009831f04d222a218fc1cb04ae15140f6826f00260c1e22789bd04aa26d212bc4eb04ae0b4c37b86d3063e0f9c2ca88451f820c1a2cac42305a61bdc3698fc110da11ec1eb873310c913ae00988270fc6072481b853310511386183839983920ace5e8899a84af0acc009839909c2095a183c3071199138616986f707ce02cc211c5510fe50f9e2d887f51f5621ea1ccc2b305a61bdc36983e707321f9c0e48bd120320a8a1ccc2b307320f9a0e2c6d303890f9e00982568567072c18f83e708460acc45044238b62265c23c81170bae072445043e7863e072c32d89f704de15141cc8ac905664024456862106e21faa1ccc0cb10410c7e009882686232b045d8426984de199432d85f5205e02c413442b38a8a09bc332865b159240bc4fb82698f1a17da08fca9b145a047c52a4255a02e1cca0f6c66504de07b417182c904aa0b3c6eb826909560f9c60942938aa2272212bc8750aa221ca0f6c5d121c1072e0e581e991020b4c37b86d303922f4448a40b38da60724151850b022202ca0e5c013122107161828292830f0c14285410fa06e2f4449e40b3860629b2052c1f704ae0b7a009c52f07321d4c009831b0dd2100a009c0b30a6e07a41cc84a3038a004c2e881cb0636122457a905917c6046c08c82c70b42043c0f6818709c20b5405289ec83db446c27141cb8a6e0e6425181c50026174405984670ea62fbc0e585490b5607b408784fb058e13aa0f6c311063e0bec2e68549069207b416382b114321e6a0e5ca390aa2299a059c537038a004c2d585d10ea615240e5810f0b46165427d81ed058e0acc27580b321b204d421141cb8ea607142e8853700261524281835f06c20d6c1638e4519ee3a2c0e58e6903db07b43c247178e2e13a23a9c1c512151a2e0278a1a873307141cc42b3858e0aca275c7850b9a0acc05981990847437c810822e873320ec41e41c58a5e1dd40e2831b0f2215242018027010643d207ec5a101fa33b20e2c7750f22108c29b81c505b613ac0f487750f22108c29b81c505b60e64275c5490b56149c861859b0ea507163ba8791084614dc2a48235045e1a2c0588bab06be07140f4875b1401108e3ba87910a9213ac171826f03d20b8c3c885490eea13ac13783998bb21bf4303825b08460e643db8b888847108c4ea44eb8b5613ac86142b597920ad433f47918a6e077a345c5490d1608ba159c5a10b360aca3bac5370ddd1d4e1af810e8ddf20ac2a8882c8d17043c27d90de8c63129c08d817a89ef024416d828e838309fc0e044eb9ae202420efc1df122d07a60f485570fad10661af87528027004c29b89490aa2252a009c0130a6e1062211c55f13a11066457852f1155101647983d711950c1e2a888ca83bf244c2a789148027077c0098307080a129c82c89aa880b077c00985370b6e174c37a8679072a15246b887f10f21100e253810f01fa1f421cac7a9122d0c1e0ef806d0c62004e00985371001004e23c8012838b0d6c85540138fda1ff408784f70a6e254c2db85d30dee09f43f687fd021e13ac37784f70b5615246b881df0dea19e43f88775218610044048013143e153c50e4013880a100c2db827d0ba61bd433c87a50dfe1a1437e86070dee1acc34586710ba2108c1838419050e071483887b71f420e540c287a700252026541854f1501108e2118285058638fa3fec77503be1fb42a485ab1ae216dc2e986f50cf21fc486185370ffa200629789528ffb0c0c2e986f70d66406c3fe8551143d1ff618185d30dee1acc80d8423050a14bc1ad835f1ca20f5c50947758fda14dc2db85d30dee09f44008303021e13ac27b86ef0eea10043fe48018b6e174c37b86b30ffa406c547855f0a5e2a323feca550abe14bc52947f18b36024408782c906c241bc1478fd9201617da3f6c7150f53154448a47158a6e245a318c5d10e291466161851883bf14dc318881d03be18c4428863110f609f44338401199e3f22318c631103614bc400463183be18c42db85510c122192318c84f0a5e21220efc7a9063618c42338f0f0a5e14dc0ef806d0b5617443f68549021e16842ca84fb085e16bc161885705ae0d5c674826d067243d23f6c8071012153c48947a98c62077c23d87ec8c630c6c297853703be16ac2e88631021e16842cd85950b5e1fc43d4825b0ff920062a788188ffb176437e86070ffa20044378a278abe21e2437c54f0f6e210a400c8450f6e21ea3fec86f10d6153c43647f18a6e14bc3fa87e18fe6) (ReplayFast.packedGroup 6 0x17dc1b983c300820dfc36d40098b3e166c2c9859d063217fa002c59b1e9204042a480050466029c10b80ad07420d8404880770ace18842a9836f02f22dec0d583bf07ba14fc1228061096500162f2859b0b26152428983ad0012001411889b7075e15dc76c83c706ce187402e85650a5a147c4cc4005812e166c7a480051d8605e2002c1010a92166c7a48097015e001478983850bca144c1d28ed906da05ac382817d024a28cc2fe85670c460dbc31786bd0d1d05f62fb8c2b18662e6c6138f83184628cc03282e9197a2f9c34e90d2800b179428983a51db23c4c0b58705000a24cc0be8c2b18662e6c5878c2717ce147c0f6417d9e2605ac0928bcd02f22054172881e82f30d0c1f941258bca144c1d28ed91f3605ac382838b1d86250c31140af9e263cd41b38091124e159c2fb83f30c4205fc07380050a7e0efc0d68564801315242f28513075a04040b587050716033c05e80d102fa02bc0168ff321b623f4789819d106a0e941b385fd0ace17dc1f983dd0c4e188455689330012039c03083c50c0102be0be80cf0a92179428983ad039a166c7a4810102d61c142c9859d07161ff40bc8f13039e0e9440f82f705ca0b8c7e28f19033a119405784e50a5e14dc29c8a4709be04944a9865d0b62175454c86ff08361a144aa84d5128630ea0e7c17d01a202f4067859b0b3a3cd41b38301012218842b385f707e6456441a83bf01ce02bc0f5856482f3144c2f28101071615244db83af06da0d9c1b9862f0bfa249c2b380650786010412286cf07e504060bc8513214a07340e78afb0e26040476781a118f105e628484a9013e0c842a485ab0bda16742c9859b0b3e2c147a085ff0056432c0bc450981120c64852440b8a121a0c20544538db209f422945ff8b5614542f185a680a33e2402884e10bfe075a270c4e103a51a1e42583951c3507e60fc875a87770bac1c883bb0d0e023a2b1c01b16d90de62b1837890131cf419b851f1cc1074602881d0900f046c1544801912624ea348c407096e1a423fec1cf039a00c23fac9f514291fce681843919711fc673884391b911a3e03f824514b9160e1c9830d8c3e197c30d868f1f3a0ba40c583db061a145c2b785828f8305ec0bb81010f811fb644189208fd7114409f47e780b2014c31b47d7a1ae10c23e8c19900450eae041808907551ea66798cf9092632fa3d2ce9f1cf23a6c7428d0f077e1c3e28f870e8f43151c7b2479b8436074a3c8c3931d7a062a3c1c13f0282006405e8ec28e0f3a145248dd5086e37420fcc7070f061e440fc89fb087632ca3c8ccd7087632c23c1ce5b03fe07f46de4149995633bc3c1814902a632ba3c1ccef0f06327a3c6ce551d0a07e473c478588da11c446a47078e0e10ec6df8ab519691dbe21f8d0e8ecb1f4c7c6822c8ea7316c1c1470793f638e202dc11b00b51b261408ef48d170da44c5465b8ae20692319ce63078239aa301c24d0aae43220d6c06303590ac67618a331e2e0ac2120c4fb09762f8a0d6c1ad048212ca257c48d1e0110f6257843c89f7152427d81cd0a2912ee2d08f1f0551100e2578efb1df10c86190840281ab12ec06a4327864e03f22ffcf41210913fe2e584fe8bf31b247d045d38392223a2ddc1c9112116de1f986230aa60c2431342af859e04e4157459580423bbc09e457b84a61a8a2b0cc5b070d156e23f84eb0647046c18e8cec862701a41898323023610ca235c1bf12a1115e22b8e5280b70c8c02d42c188d60b0227fd02301fe436204cc0990c61021e043876e89d71d941e643978cfa23bc0994395820601b20e2c3ed1e0d047e1a9852c821f3d141704103823e043c18b81c5021e047c08187ab214a06841cb4103821e0714042811f095217441ca85430205135e18b83a6821f071408f810f15f6027c25481770202152c7eb90cb1fe506861af83630f55043e48a84d703421d0c29985b10ba61bdc369810f0392220226bc551122d09ae07a8f068207135c16182e105ca15841358b35106a040c231828f0bda13265ce8b5b02962b4a1d1c0ff21090c2626888888343071408f84a90342027c0bb90b3032e311a0d0c1a10ba214620d0c1c50ba20b0c1d1411f8166070c0e2830908ce047c749857b0baa1bdc15181a121f1047e18484c909d6047c38343098166070c26484ff0bb21bdc3698bd1133607144e0830913a900be0178fa689ff140c05981c5094601440eb81c3096a176437b82a30222288c0ba822b1e822514275c5d1038a02cc28184b509460b0c543822505c913863818a86899317448708503096b074c05941c5838a01b219dc33b0c65113e1f484a11f2d0716227882b0aa220b40e2849587d62b32227c2d30dee1b4c281880317a2201a21ec4b110a9108623d84d8838b071440785b70732070c75684ef108907162d8839903860b4c75686f70b0213bc36986710d82206c2858fe5038a0c0c088884f14b629b4432885d10da02ec1c6849487cf1a2c31b43998166207a1acc30508410c7e244849f033a13a420c83e320be13220e0c4ff038101a6207806885f3179425f84e907d241f404883e305f109a608c843c84bb03a489942578b7617e20f6c0e914b9072e0bb8f2f02f502ce00982d30dee1b4c12b81cb016609a412e81ed09c20c2616986f70da60f9c1eb8551115a072428582a30606044427c84670e66)) (q (ReplayFast.packedGroup 6 0x10ca18cc1170fd10c4e44c855f11350c2e2da86f884833e1c3b241ed863609020e8c4a70625042608481ec839f16cc4c0416b82d617947a081d1044a3fb40ca8ff703ae073c877430180de20c217ac47f15510036020800c846f42d48558f010fbe16a4251836702922d0c08c811b031205dc18f823685db10342ad42dd8392142c5ef8286856f0adc29d89c50a6614dc4df88a721fa26f215bc9c30aa22702153c4a5039d0a660f18245800602967c680a4846f42ac86182f505c5036606c8b550cc108ce3468eea84632bac009422187160e6210dc78905c5085e81682c284270f141df8e9883db0a6409f41eb9a8a34f421f8d2e839f001457f41bd9c7a391a0d6c7f103f61fca0bfc5ab08b105f64008bc282f32acc4298ae882c30d042e48ad908fe1052093c78b21023d2a092c4a720b1047e4b3855712c9045668287c0817716d405d86f907aa0db4772411383c6000a082cd871b2e07ec65640ed903a155c40c40af8de2330a056c0af124a248c49080ad03a60b1c3a4891f0e9611ec2bf81170bb2404c722811502261bdc27984f106c643e472183d71dc502be49280ad03a602bc07682c71c8a11e448d40ed815e074c4928921015a0b1c72284730afe1e7c48e40af924a122423385d90dee246c2418779123902b649189210aa2174a053cdc119a6052c6fc40979af236640ff8ca680f70b943b582e080c306ac86e400d876a0e4c006405d94c60e5421640038006381a010c121023a0414215400f9f3a2a12006c0df1f52023a001c003001a33740078dc7028a1bb46c5401187260c2a007c00d19ba000c1b48e6902a61a5c6c5400d80de05440ab84551b1639a407f800d1cd6003c00884510fd604f43e384ff01a237c438487bd1cc239941a6849306ee399a008c06f02ae39a40068455002239ac0cc85ef1cbd0046010806f02ae39a400681511b16115407f813d0022352423f9082802337c43198e631cd60614070803501fe04f421a807d00be000c2148e610e7a0eec34a8f9d00223992010c06f02ae39a400686331cd606140a88d8b08aa03840c981271a921f1c21a8e6301fe00d40108e650852398422583910e69008603d87c7086a064c07f805f000610a4730873d0d2a3e74008c6191f461c8c11b848b1ccd003e03781571cd2003473581511b16115407f80e10b32168c0078d49006a004415384291cc200843198e6b030a038472f803500be01ec046824b1f59008622887c71be20eec732811f0f7900460078d4900de055c734800d1cd606140a88d8b08aa03fc07090290f161fac21a8e630c66004472f807b00be419c39e400f80de055c734800d1cd606140a88d8b08aa03fc070805f004206640c98df100ba1e2c3f586331cc610d403e8e5f019e013c041800f037a00c417383311f3a3e8c11e8e59043a084a007ce631cae1a94891800f1ea101760c98df100fa066472f80cf009e020c735818504fe0bec09c82e700ba1bac03089a90926399417b8e630c661812030c4b700fa05847b884b880bb397c109821d0442396416e8ce90cd622dc25688b48043013c04185a30b32003422a8be917d6018401082a700ba10d42288e5f024e0b9c73186331be201f4833833080ef409c391400b8726425c39140039c0e000c66e80ad02ae39a2001c00306ae398a001c0ed1a9202b4734800b014e399c0578e61012e029c73383b51c0e03b46a480ad1cd202f43be86ad0d563e7430c8b851b1601dc0018331086a10ec092407781da01dc6a440af9c0e03b46a480a71cce035c1c980410efa1aac30c808e815b0da4006800a812f0e2c1c787b11cc901de06b808e801b381c0578cdc8017002c0538e671cd61344703400b9cd6025c731800b001a3522008c4291cc1003603280a71cce0edc06b80111cb203cc7038cdd015a3994176838f07b2003435686ab00ee0df41bc40ad802239640798cdd1c0e01940538e67015a05e436286ad0ad601da0bcc0111cb2381c0798cdd014e399c1db80d7018215643c88e6100ee1ab41ec838b18c901de05e8f9d150a455421a8dc702a201da056ccdd1c0e061403d80a71cce0edc06b80bd1f463e740ab8e6906be02b2008c07b00ca029c733823f0ae20974703400b812e398c0328e6b014e399c0778e591c0e002c7328081047e15c412e400b814e399c1db80d70182002c1ec838b169d002e70380ed00ca029c73383b701ae1ab43548f9d02f200441d9800b08aa37c419884350f8d05e6077823f1cb1025e735809702f23b647324179814e399c1db80bd02f21aac30c823f1cb203bc0798d491c0e33741c78b851b16055c22a8e6908a2008a0bcc0a71cce035c1ec838d02f1025e73580971a9203b40778e5902fa337402f8e07014e399c1db80d70d520ecc0ab84551be22de4734417d814e0f7c7334097812e381a0bcc3491cc1025e03d80a71cce39ac1db809702f2004204bc0a71cce035c35483d9072639841a38e690696025a0bcc05f06ae3372092c0231b8d02be22a8151089a23446c540a7814e0d8c73440ad99ba381c22a81511b16008c21a84511012398a053c0f51c0e025e0ab8cdc80ef008c6c540619c0e337422a815104b2362a02ec2fb056d002604886991e320a3a002c5e502020e2c2a48005205e00240e6821b0a26088486f89b7075e191c1b68ed906ce18bc7cd85fd124e) (ReplayFast.packedGroup 6 0x59e004853902523c043bf880f10820a64421403f807e007c0fd816702ae382469b83911c15059e73684451ce900fe0e48840804b1dfc20685390b8a025c78085a9211a2bdc2f2834906c20c742d7816708c23f4c412819b073600947c4820705b63bfc5058001155606e401f8803065a0ec4100818301b508066b581fb193d036e06d808d0402185c031889c837332846c281571ad104a60a98539001204840dc80b106c20d9c1ab833103720d5c1b3836101623c04004812102a614e4094859d1d6e0d2c41b8fba86970d2c1a882e2869702c4090812905c618b458241b98372054c0048f01024216a42e283890f920804120c34b105108066518d9502ae35aa0dcc00902420524004812102a614e42e28f0101620d841b38357000211842ce81b90253090410081290697078c406420780563e240fa8372825301bc426887110320724151827d0ca604a4103884304b6152c122816482cf26cc0b34331800206e60e988031b0a360c6be85fb1afd059e0b3845c82a70024088815315ee432429d833082a73c042e28361001214ec29c81b9050a054c66c81511c01054e0888153069506e60888f890c0610340dc8af68663155c12642dd822e2042143cf7d05c5080e6708153198504a60e48305050e19cc33a86810815002629d8535001204a41018f010a72058c18882dd0aa22a7216ecf0102c60724198896512ba045c182811f0b0a0b72198cf0102c60cc42a88a508663045c13e81c905ba3f9418286730d0228a2188c97f153e294c0e4811708a62532101cf0102c6080c16fc4a9052302c43e042038b8a3c042d48539138e07244898eaf013e09042ce85531066074c04f878e8253002429a8a770aa229d2004c53b012e3c0400485dd0a72080c0b18557121224ac49c81e3022e13b42dd8fe50cde09f42df86790cce40cc14a852107fa04a4224420392060a644974073846a0c44116400985be145c78080090162090429d853902c60d841b383570c2a42ac2ab80728403364c0008d910d72363a039c073149a25ec54981e308ee39b473a8d4b0d7239c2004c53b012e3c042d485dd0a720b7c0b1855706fe07240398eaf1d62027c2a98833001101ce039812d8392259c2df827d03c6080a039c1c909da01cc4b0811716562f7c198407383c609f42df81c909da045c1518fe51516194c33d86dd0ce6017c0398201052a0a442908681047a04b41e1828d0f323dba1bfc55f15410b7e29c853b1e02155c2dc896b0f721ed4538837f04fa078c0e483fd05be0a8c54586530cf601cc1008291052a08f40c685691edd0b7e0888117213a28ea101c20316550a660f1827d0b7e13b40e48f9304071b4436c86790cae19dc14a8203028e3f920b1c5c502c5091611a804b0c7506e61a4882482eb3c0425190ab02ea0d9c4d9814882c7422c206909d06920b5a052cf0111e9025e29d82df0372058c05285e10b2e2eb478088af012e09140f1896b1b3a0a64090852712ee12c41c242999636225204bc53b037222bc16f8163014a17842cb85c3175a3c0414c85271636048404b811312d611b44b3409783ea3e1c0fb8f8d003602fc7618096853322bc14c896b08e225da197cf8916d10b7e29d82df0372058c2e18f01053222ba16fc2df03723c0429c897a85bf06e416f8f010a76058c2af898285bf029418181630f3a1b6433b8fe5039206e429d88ae837b3abc44041b98aae058e29c81630b8614ec28e41638372170c5d68f01037a25a44bc8975120e07244be8bd10aa21b444bf8ea7162e058a0dec1b9014a170c19781c91fca19cc3408bd1152e0cbc0e480a505461c347f286750d0619cc3408bd1071a2c740dc85e11ffe0b2416f81d31d8e06f216fc1c917a2029415186e70bc2164c2e1816305be096c5288aa712be1edc514438d8b862eb453a432f837217842e18bad152229bc258832f070b3b1c747432f94de0c862388a90837317842cb81b91636127c20c41b98a72149c05285e10b862eb419086d70d060e140dc885b100a0ffc197835910850e1629385c310990c8629385c3109a149c2f085c30372149c402832f10862ed443b41b98b8621c208fc30521120d62052c11f014a17842c985c30b5243240dc8eaf122506e608f80a50b8606e408b8a108373047c05285c32192149c1c28bad0a76045c52989a107ae12c42388e8b172e3a3a08fc53b022217842cb80a50b8614a45d681b90e4242741c2811f10d6210c431887907ae101c1904385814a178408885970b862eb408b8a37213a216a052c11f0b863c04052800303c614ec2ab88ae848b170c780824486ff239c7908a70823f0dfc29d85c31e02045c08f437f822217842cb85c31e02427440c85e10b2e0444780909d0a76155c40e437988d2105c78085a90a760dfc1be838520ee323c7578378870b387c482437f9c3e25ea1bec4691916387c35985f912b50de6090884b1b5d095e238825686ef0a3c4b741599356267c0ac837708ce127c7878afe86ef11cc4864159933e05641bb8ab10aa211cc538415982b20dde23989ae82b313bc4cf846706ee129c0ac437790ae13bc4cf8467093e05662d885d51d5a1bdc37a86d3050605621b9cb110f8a07fc0fe8d7485af103416b40af815e36ca1a5ce01198205546b443479a7635041c68d3e86630a1c2c28958864311c436340218042)))) (q (q (q (ReplayFast.packedGroup 6 0x1e0c058806f093e128c0908535000a00d401f84dd213e0134761801d114a41d411981c90242212c3f28840807f00041b384e6804b000400484350de602f406083f7129d000600f849f0946048400484351e0200043ef8148800300fc00f849f0946179429a8035001210d404b8f0109ce0fd41f1800105b60a7c307834f03f100061a782e31e02025c7c681210bba0d6c3018005006a002421a80971e0216a450581050322029459c8109004a1d4c00081b915560f2410080db0782084a052cc2f035a10fc21b8d60807f002400f8f01086a127c2518121007d007e00484351e0204fc29c8693003e3e2405280af96d20522052c4e3001210d429c801f03a60be438e8227063e0b8a00fc693046e138c2748009086a1c5c5948f01027e14d401a8245014a07e438d8243065a065c0bb81e1003e02bc0fd8ccb019232ba00fc0351e02090400f4243801210d412142458a6a3c0447a8693046e138c2748009086a0be45948f01027e00d42d481f90bda08a4121c7cb1e5108de1a784e8846730bc16e90c91096078c7c5422d8a6a23d20b6cdaf1bda0514713415389422fda002cf53000904fe3ef84e281ef18941ee843b0c39001600280f70a72074a002c0f7000a054c2a5813f001210d4780803f8a7200fa09fc0b106a214e412240f782da054c07b8035001210d478082330f0614e41ab813f001210d425f8035045a3b140e4842c846705b40a980f7001210d425f8539006a002421a8f01027e08b40e4842d195a04140ff85351f1a366a116c0091b0a05962368471134104fe21a884b05ba40640e485c104fa13bc5e886d1108e161a002c54b02da054c07b8035001210d47808165097e001409f822d0712154c0e4884a845b152c05883610f7504fe21a802f1f1204fc10380b106c23fca103c6270c4a10e41ee416d82a62bec01a80f70a723c040048153095210d42be816d022e2684238820682db074c21a816d1b0a356421c84bf1b0d05d629a88a482a703dc0908fd702ea00240a98471121d05d62d48eaf013e2c5447d415381ee048425481bd0a7200d40ba815302ca05b20dec2910241054e0a9812116d22ae40808f8881ef129401a80091e0214e429a81330cfa04442ce816503a603dc0af816d02a624047f286730cde1a0433c81bd06422f442388a96837b09f42e081e302620a520b6c1c91221057e0588463209a05da0a9c009086a3c043c58e9c81ef14e4252867d0b3a059478081330a6a054c15b87f7001210d4780878b0ac607d423881d3006a0024073c131060232ea046c3710d2100d63f18009006a11b4046878509462ca4143408d801200d4238808d056d024e6db8157197102360048435046d00d629c81bd114214ec0de8009086a3c04457803521022ce43c5813f028215f43ef8783043642740b9802d01a2128c0b686af07062e5435b808d1a161c9c202408d82a2359c6d78da31b521cb46d5403585be025c7808db9011a0b6c6e980e701ee00d46e1822d01620ca4111815f1b9d00d6780809705be0b6c6e980351e361bcc6e58cbb065208ec1158298806b374c05f80931a6208b46e18f951b9608ec3708041006a378c1b08cba845b34c46e981c30dc622ec11640f785be22bc11983d503a6370c04682c9001203dc12b888881ef0b7c5b881bd0b5242b2046c8af05be06f4171808d20c608cc07b8b950486128c05886ed02f5090e04681bd0a9a0ca2119c1d31b8642ac6f583d71111023617182df1b722dc413683130662370c119824319760ca40708229043e34c46e7808d0356190a121c04d0dda13e46b0811711ad08ce171826d05ae0b7c0048243016201343768d3109f2378c51183050722234c11989a084870b7c5b882e30662370c13683131b72378465d80e1065208a410f8d311b9e023412181ab16c10ca60a482df16e206f44a2871d1fae0ca40b88de31a620e441c08de8866309b47c486f3044e05244a28b68862700cc7618cbb007200d46e182251a610b7e004813105af3c0429a831285333fa469841bd8b5205d40de428d9e5609ae80082e2840f044487280b11e9905d62f18625008e0d841358ec2801300240b1853b115e14d4471854f11c9058e00481630a7622bc29a87e082cf0a342c0835882c700240b382070a763c040b185c50b520a642518bc9216a42ac0ba8717097a0d9c12c8b43218614e4270854d065a0b8c0399083069e105214cc299118a23cc08b88eb08020dd429c88f0840f059c85382b682cf002478085a902c6081c16f88a308ee059a103c53b115e3c040b1853505ae11dc10388d885af14ec29c88af1e02058c29a82d707ae230444b88c70662232216bc5390a6a0a6408b82d711ee232449684ef11f10b5e78082d7112e231c198c4ed11862ef420090330d610b5e08b84fd080623b214cc53b1e02058c143c53511b222bc103c54f11b5059e31281bc801314d4004401f803e33840a68cb2803f1d7418040098012007c42d8f010012007c29c8813053221620a9c12100920e5a094c6a7007f3e2409f8148804b04fc10d80191dfd007e0048f010b8a054c09485050efe009416b833d003e158c12985c50106013c77f828706a9007e094877f0b8a3c040048153004a0b5c1a48253067a0e0c2b181f5069e0d5c29c86a7007e059c00f820702ae37fc6fd8393068d081e72884451c91) (ReplayFast.packedGroup 6 0x5c057847f0126012c02085cd0b5a04e401f81bf0b9a431c81087950a7900fe05b809105aa1a5a017c02508fe103401f842b0e7600ba01fc0250efe173420685ad0bd61794029402588fe1dfc04980410b9a10342d686c3007e296c3b8909d0bd6179418e80250812136c02b40af88fe1dfc04980410b9a10342d68017015e306405c86c3007e42742f58056817316b405785cd0082103400b80931832280c1e782ed037e1994025853c815f11fc3bf80410b9a10342f1859b0bca10243b0842b0e764154017809102323dac16782cd01aa421c34b80b6802f11fc3bf80410b9a10342d683f10682148c09b80170b361d8483f8a25012202bc78b8696802f11fc20683f1026e1dfc02085cd0b5a2cfc32280b9002e0bb4223873b0bd6014a00bc47f081a0fc409c81370a46005c06280c7023a0ad426240b98d86296c2f5831d081200c205bc0af05e21c42029c05307cd02be1478ed5012102a62528adc812701040498c19081a05fc025877f0a1a14dc04bc01309bd024e2f290588097012c18d8093211a1204206873b0096010401780970b36193c054809f162902a620685ad20aa0d245124097808210342d685cd00961204049873b211a00bc0058f2d15aa02e408c8447012d02962a889ca812f264c2ab898e805f00bc08e4093809601042e6840d0b5a17ac2f284a5094e3064179853500af14044b88053803611aa025c4810082103482b908b09862bdc2f585e51832158c28383e68083012c020828104fe11fc52d8f8f012e0472025c041050209fc02584a50a960eb40528ef70062047417b90a480970104140827f081a029477b811d00961c4a020c04104fe0a04398831b04fe0a0402086e9023a024c361404184fe029402b805900a61f9c04b85eb090205ec02040a5881a152c04e827500aa18da04bc40d0e7617ac25387e715ee18e41f340938bd6075c20440738692302a025c28103122be47864041873220ba01fc30f14b500d61cc883e804b0d7c2e68137004900be09b85cd0f5e00961a48414803f40ac1724011990e0044172401596622ccc2f6401180020b0a004c5830e45000629a8000800b06bc50440018012000400581651e0210d40088783000a00d400a858b0a7212fc00f816c802b00240008435097e002401a800500020044780800b02ca0054761801b03ea1bcc3c68539003f12c400f40159e0202f405f82d905c5004629c8009006a0094008801500163c0401a853b004a00442ab812c802300947808097001200d40028001001614ec00f80110bba16a40b28625005e258c5078a4d0262078c1eb8deb0f9239d2017cf01001200d400280010016007c2588378804b3c040048035000a0004005853b003e0c440128a4b09620df2012cf01001200d40028001001605944d181c907fe045c606811f04fa257200fc9a107fe007c5488a210392045c08f401f8b7a00544b98bbb04fa04c40f189f8802b3efc36b86831775004600484351e020014000853b140a050400580111f1202ba008c009086a3c0400280010a7628140a083fb03ee0d3c005803503f22e541e5816503c20c0405481ad0ede32ea005c5350016007c0088c7509f2046c37483cd1e0223d4642859d128a0a3410f822300e60b8a008cf01045a14d41b0800b003e3c040048435094e15f40008035069203dc4a2850f03c207244de847101ce0c046818ce10a3e25e2005c01f094e002c008851308550046005801f0b3a14444a2400b803e3c040048435094e15f420b8001000a16a40e9802f0c16005463a84f9070e16744038d63128a17d438181a70362089c00886f306ce0d5c29a876312aa1c1c00583bf130d002e01f80a5004a01040058b671cf500fe7508d5500163a52008c005003e0e1c63a859d0bea000400484350a6a00fc0ba834f016e0ec44aa8417006a0044025800b1a1a39dc0fe8e828097353464d81fd1a9d00466808e6f03fa39fa005c0df001600441758b82807f14d400f8c7509f2201c0d384a70b3a17d47808009086a15f400084bf007e012c38387a5012602966f2843b1d21024e0208b671c1e055c673404b8002002421a8954807f10d425f81eb007e1efc2098437012500fe3d280259a6610ec6a84015812e182c01781d3003e3c040048435094e15f42d4805903ae06d42ee8361069203dc00a870302f5007e00f80250162012c1a885390c760d8401040259e02002421a801f0a7204a200fc0a5003e002421a8f01004a10cc21785eb0b42420428a8149000200d4004843501620d9c1ab803f039210b406d816c807f04147298e4f1caa351c2fd8e4a804b029400f8035001210d4780878b04a6158c06480b10dda162c02480bf018203d401085350a7207c405b85eb046a200c01f80251bfa10dc70140c98a72002421a8f010f1600d400f81e101920724000842d0152036e23888688193158c7808658814b000400f803500123c041b080a5019214d429c80db03c2072441340db886a1e2c06d8105886a12c443040db8152041423881550fb2080a064c5351f1902961b08097003e032405285dd0a6a3c0400482070b5216bc2138148814b03241b08035014a0022064c009086a3c0410d40a5869207e201fc01f000200d40048803004a0adc2678456804b1e346e1843f1c99007e0048435097e000600f80250a723c0400484350002)) (q (ReplayFast.packedGroup 6 0x17a42d485e7002a2b4c70d804d81e60d44058804d06ce0ebc1cc406f8b520b0c09b4019803216b409085e90b52179c0378b1f002a052c16182a1163101be2d585a90b5a1a1c0a3815102822e7200cc06f0b5a048401e85a9014200642488211176605445a040a18b1216442d48d5f042e0b1a00cc5e9027213a41a984e5083200f42d4819b2236040c015801905960b1c2d681210b5616342c485a90bce14b429e827104e602840f280b3027d04e62d5858d0b1216a42bb8dac826b17a42d687c7074501fe5698b9d0bd216b42f384c902a2064c00a80ff00fd040e5ce85e90bce2b4c264815100460052070cb8f0b520b0c2f485ad02a2040c5918193026a01fa062c10302a2008c59140818b5616a402e40418d3a031201ec041068200f4020858d1fe900f601e80410a2e10d42c7852b0102134c1b48dbb09920b6c09c80e117522d245d0824b031a0d7c1b18ba5175e039407340e181c2052c5b28b5f0786092c0c19165017d04e6020858f09a60da428b8ab7157e2b7c56b818104960d7c1b18adb15ca03a407341038b5616b40a8814b16320cbc5a6408181020aac01e82a105c103562d585a903a605f2040c5ab0102074c06a87cb007a16a42d682c317862004081892908f231341b48148810317a42d485ad02720b0c0de8369010104e609c80d10b520b0c0a4cad3173a17a42f381510296005412c8b5a827300f413682670e8e16a41618ad305c22e7441a814b16b504de2f485ab0b5216b42f38121027103562998040807b00f4017c5a9005d00f62c485910b5200f4128824f218d00f606a80411f7209e47ba8517086a16a42d68341058e43cc8818b9d1892310c1da86b902960cdc6208b5b0d2a04dc30c90cb007a2a52020c5ab0b52010429e41318b5a1d0a08ac5ab0f35010602080f3026209c42f485ab0b1216a42d6858f0aee0d840e9836906ae118434b808103b60b1c84c84b5022a04fe4e988011c3640e209cc6870029010602080d584e216ac0e987ed1d4901062d485ab04e2074c098856f04b616242c8813f008220045618bb91786017c16d8b8f05722f1c0ab824717b611345ee80d51dad010613881310b56074c2b7825b096a0e2c0208ac317723b5c5e1805f01ca0b6c5c78bc704920522020c271026204fc4428289026211e4020813900060abc0b0413984e216ac23c8289026216242c882db057204e40b08b9317fe15dc226848317f60c24601416184e216ac25a81fb0072092476e86511eb21a7430684350bd2179c2bb83ab05762e34331833d18ed01062d58271096a0e2c2b78ac715a6018c16d8577157e2b5c57280e9099a091c02041498306010209fc5a90b56074c1618ad31786000c40081fb0206222a098c13f02622e8c12785ad03ee07cc00d802b0246052456982a1156e1d5c55f41498906119c0a4816306a605820b1c2a10556113461e85ef18a105867a384ab056e1b2c0a581511631052613885ab0b5220045e18b2302a2051c0a0c2a1169104fe3168ae08263093c096c5ad03ee07cc00d802b025a0a840918148825b16b40918080817b063c21f80bc81bb037412f412985821fd208fc095187e3d32082c1050005044e21e886082131bec4f1852f13c2044c4f382d30dee1b4c08489e482271bec29a89e282132f440e488b2820b244c0f1890081ef169413d8c05086103d62a390ec808301043ff40e78082297206fc0411485036e0208aee8157010405540d580820972064c0411285031e02085f2818b010431540bf80823e8a05ec0411ef102e60208f6e816f0104792408181023132057c013064a11f411840a990a62cda040c853166101fe842812080fb0bdc17f852c80e725b408988e880af027c5114053839222ba020c04100a617542d8804080a7014c03986f70dbe015c3bb40738dee1b7c29b808100fe1f742a084f50ef5015e562878080a7154437b86c100ae014c3e740578d822b9a029c07d01021f0c24d849d09321e8c3d984ab07dd01063b480410f0e012e247800080830adc3c3877300820004246876c8083020403e86b5093500fe59e8571165900d6166871e806340fc13040258a9602a2005c00b002e14d4012802f80da2652012c0250efe005c0058a41146a2b64017853506362b347c4839910fa21fa005c0310016005c870800b004a0c6c29e40318016265400b806c801711fc00b800b180100be0b087db0a4500967c7802f08fe10d40b18025002e1922012ca5b004a015400b840d08fe10d41a8803102c60b0c63c80ff027500c67c7802f802e3004036883e804b005c0128c010efe3e3c01a8025804a3e3c3bf8399002e0bd423f843502c609bc26f4025a0be17ac7c7877f14b6005c23f8435046a27dc19c80bd04b204ec0128163058604ea012cc010589005e20685cd0082024c00b877f08fe0094187802f0b361d841c380910b9a00c450b846107a20674353834521561312018c0590b9a04dc05b829d056100be00b85ad0082024c01285cd081a18a2012d05f14b63e3c2f2805518320f3c23f840d0e7e0fc200bc0930082173420685ad002e0094013808314062c142d34025802e00bc7c7830f081a0c8c0128119015e012c2e685ad006200fc5d58f09058e178c3a8828e807f10340178f8f08fe01cc057804b0082173485b877f005e3e3c3d8840d06460c3c01281190062) (ReplayFast.packedGroup 6 0x2abc56d80618e460e4c30f865f1d95014e0069035000e06c4165805900aa00cc4578053003e15c406c8b1280a700646188acf1606309403b8168801b0014007800c802b001400788af000e005400fc57115c90056002800f115e001c00a857117f500560228005001e22bc00a80390a2e1e4c7154015800e15c45eb400f801e005456181fd177100560ff80a2801f00645678bbf03f62f92006c0450a2e00340028007003222bc2b88acf177e2f9476d89890c1a3d6463f400d800a001c00c8ae517f630c45eb8edb03fa0bbc71540058b5616a4002853c801300642d585e7035e007a002c009000e16ac295800503a600345728ac30ae216ec49c400d8a5600140048007001a16ac0e9851706be003c2b885890b52163c45781ff17862f6c00a846100770a8416140158b5216b44ab400f98ee2f5c11f81ff0072040c30686131e9e19b440b80dd1902312c589400d8b5614ac00281d30012145c003800d007631da006c019000e3b6c28b823f0ae222bc0ff8bcf001a2f2a002c0090a2e001c00c85ab0b52179c2c7800515ca15c4569800f002a0d7c561822f15d2014c3e98aa505420fc40ac400f95ca15c411f8adf01d62b6c006c18b1ebe1a6a002c009000e16ac02f800d18ee15c445781ff18862f3c00a80051e32018c6348b0d18b22d941c9818d019100360048517000e003c01d8019000e3b6c00485170b5615c445781ff00c22f0c6208005001a2c1a030c5a9058615c42d5829b054201845a68b63000a00345794061847e16ac0308bc718aa00141d48b0880c308fc02f818d0bde032406f80e7041e31cc1c582e720ea31b201dc0191db616a4637823f01ce3124161829b0542317c0c68b6a801f00642f38015046a08bc625800f17ae320401c8a5f0205003e3e9823f0ae222bc0ff8bd31786083c03882a1178e06345a640098a2e001c00c85e718622b3c29580e5185200240078b0300c208bc3e98c1d00e20a846108b5704960634073820f00763092030c019000e145c567852b185230c40078b0301ca00245df83b90b5616a40568801016630741c5806f184a312c61690a30c7a1a546038fb700c101be02f80e5003216a40c58f9d0d5a0b0c1ed829b054215746108b57031a02fa007c019186203940048bbf007217a42d585a90bce022c11a80ad100202cc1c583af06be30d4047861b08e6003a004c0190b5616a400a820b000a30940198009160500ee6258c2c802b0164105400786c600542d585a9000e2f6c1a780e10a79001e037801501f60d3c1ad803b000e03cc3068f4f1eb2031c00c80ab18522f9461282e903f60282055c1ff1c56031405a8bf0800f0054055806f01f60d3c1ad803b000e06dc5e281571739001e003860d01e703cc0ab80191732040e0ff812e800f0d6c7a780c7000e303c05a8c10818f2f3c5e580b585d202d2003cf4f00be00640d58007185230941748335018e10d421d80f916ae0aac0a1400783fe038c11c800700e903ee28b804480df16ac2c685890b5236b400a8ac3015600642d585a90bce03ec1f48ad300e20a6c117806f057d03ee05585a90b5614f400a8ac315d2163c01e817907e240ec56940c5803230a47158bf481570d8c0228517002a0d3c0558ac3179e2f6c1ad803b17960ba406280f380322efc2d482fd1772053c5e182c305422d3206dc1910782010428d40ab81b601141a78adf06b62b6c174806515ae145c1e183331f3a006456780f301562afa079c183157d036e1a780190072036c6148c5903fe038c03a86130cda08345d440db86b600e402f8045069e038400c80f318aa30940ff80e300ea18341e180db174903ce079801902ae2e62079c2e90072145c0ff80e3018a01d2070c51700322ba461a8c7b06b600e40ff80e318e201d417480c58c1a3d3c05ac3c3066502860d480b480ff3f9c52b40458b5616a429e403b80762b6c0228ac2802b0d3c00a4063803216ac2f381af05421f4c00fc74103a5005600a80190b5616342c485a90a7a0b0c163801f0a5900562d5858d0b1216a4569853d069e0d8c626852d0bd2179c0318155002901be25a8800807700ec01c8bca80c70154105404d8eb227fa021cc6300e2313201ec5ab0b5216b43aa893503921d6453940198bd216b400c82910032013401e804300c62b0c5c780e10189018e00c803d00de018c079807e80c700642d485ab00de200401e8063007a01fe03f85a90b5a072446f88e9119e045c1ff837511fd01fe2d585a90b5a29cc5278bbb0d621afc385872480df00f402685a900860b1c059806f01e6018c03f80a081e716a42d6846702a60842050c5b10b5616b439788d680ff16c44428609110d01be2d4804d00860b1c059803d05a61bdc35985ad0b5607243b38063110a045c77c893080c7068457d8bb315d204d40a58b6e808700f4021404d8bd216b475d8a86808701fc0814019803203cc2d68121007a096c2d585890b2216a403780a105120b1c16d82b90f8e04dc70d82d30dfa181c0268abf15ae2b1c55d8183048e018c07d8acb022a08845618803008609c410e824d155e3d9c2b9404d8bd2179c0264137807a17a42d485ad15660da41b38abd168103ce2d681210b5201bc05082a101e6386c58f8ab316320da40a68b4081e707742d6812104b617a42f382d30dfa19541028319009a2aca050c5ad0242))) (q (q (ReplayFast.packedGroup 6 0x152c1d683ed07c200d42bd90db12bd006600784a50a960c5c1d684fb09760d8c33e400f862e12943bf800f0a961cdc0588019038e123400e82a70a79008615b80bb1045007618b84a5001e152c1d687370f5602c43bf8019038e1224246809d003a15d452380ff159a0b1c25f811308850076007854b0e6e0c5c04e87ab00563fbc00dc59d12bd0066297800f0a961cdc04e8317094a030c1d687ab0efe15ec0118021091a02c476c88fd01a603441d88019003610c48238574803700141b68289084a158c08e821901f2006c16387410bda0b6c03c836f0c5e424405e83dc8037001414790230a4a1212007c4a50efe113c019800f0a8614dc0e98028801f001400e8033089e0c5c252877f001e1b94297854700d6071c00d87d7157223f48318425021600141de862300f2196c2fb401b8a8e1b9418b84a50f423c7407e80f0801f0074019802f062e003c04488fd01a614f425281d30ff2085402d81c10e55003e00e8033005e113c18b84a50efe0e9426b85e3005a003c00d833f07a5006e04180ad03a61fe404a809b006a0aa413581c0801f00142e58317010612947a58645001e006c3fc402d805e14f200ec01d0066113c252877f0a8614dc0ea8029800a12fc2db85ec803b00742a38314803b00143518037081e00cc0178317094a00741d2836d05fe14f428b85cb00fa18f41bb82970542169c7fc8bcd0ace17f41b7868f0c5d007601b840f005e0c5c2f1839f0a7a001400e802d00520cec2234037800a103c00e802d005200bc18b84a5130a1cdc07a83a70bc63b6417f853d0b9614b41528447052e0b84056403380660c5c05883a711fa1294207868a806702c40608ec30c621fe2017c4af1215008e2d282fb009e3d2a00fca6318a5006e02d85550ebd0066011813d082210c200ac11704ca175a008c0050bd9003e002904303b1001e7d09071000e061405b400d800a128c2a580571d5e027c3898add1e82075c31b400984de151412a8f7e800f03ac0d184d8800b00642f385e9000a16b40de80070af2002400684670b1216a42c7835708c2255c429803e801300142c683570b1216a42d580190bce0d9c2bc853d0a5a28cc004800d08ce17a405883af046a02b400884b505420352006c0190bce003436a8004801b003400285ab0b1a16242d4836906ae14f4296803b1899003600280190bce1b540068019186a08fc5b780050b5616342c485a90bce0d5c1b0836718f631c4644857101d614f445785170a5a039c519818d17b6010c0e4822f127100361b4800480130d84002400786ce00160068007002a001400c85890b52179c2c7857906c61184007801915a630742c48007002a163c00280190bce15e41b18461001a002401780330005003600280070bd242bc2c480090b22006c15c800d0336001400c85e71d6a15e200dc0190035001e2c88037000a001c1fa800d00121624875819b0572007a01bc00d000a001c1fa83cb020d00ce1e1870e805f005463d80a92076310a004c009000a001c00a85890b1e007c017853303ea00ac412402f86c6001a00fc00507ea00341e58019020e006e171802e8013001400383f5001a14cc1b1800921d6033c09640098032179c002853317560024117800706c60fd400a85890b1e11841508c4d02620352007c29d058500360038363000e00141fa800d003216242d485ad0b1e005422d800f003614cc1ad8755007a007c01985ef184100ce02f80e303fa00cc5fa8bf117da08f406d403380322eac0048e3117962f1c06d8bce803f006461c8bdd03fa300c5d580088037323400785ef18c5003e2c78589002a116c003800507d60fd4007800d00be006400d8533003e323461a8c7b078a038c11f803316de10fc0c780410e7900ce14e8080803f16b42d585a9009a04a401e83051342007c23781ba803f16a42d689ad206e28f200dc58f0b12005422d8005000e003c006801b07ea00642d485ad06b61d5401e8c2503fa2f2c78c8bf080370d6c6384015869e001a007c007000a31440078b9d07ea0d8c62684cf069e313462885890b1e310c22d843713d1003e00c82e4801b001c00285890b1e003c00a8ae908be003200ac007000a16a42d684c7001e001c1a68f46801f001c007836315d1003e00c80050b5216b42f38853156603fc8418b69046a0fd43a6400d8b5216b41fa8210800f001400c85e70af1001600280070032011428b800d001e00545678c0717ca3b6c71a8f590c1a00642d585ad131201d45df8033006e3e240918b2c802b003c0068045000a001c00a801f00323b6c2f385ab03a61d040d3801b1f1222bc28b85ad00a601d401b8123007d014e30686131eb219b40f3825f04722f8200fc00f115e001c00f400f801a01140028007001e014c02a8ae5158e2b4c565823b01d6145c2d482c30512313c7ed86690ae2098a02ac5ab0b5a07f41978b2702a22e4a029c00d003200140078045000e30c45678c0717ca307402a8c2506be014a02ac517003216a402a8c2903161a6c79982c30512313a02ac01906a6014e61a80190b5616b40aa832f1659003600380190b5200340d89035059600cc02c805500a630c45678b03184a2cb476d872307260c34614815506a630d2029c053001a06c41658059206a0014003806303fa2fec57e806117e1018e003800d206a06c4165805915ca) (ReplayFast.packedGroup 6 0x5c00285490a6e41cc0f684a30522002400b85d1000a0b1c251828f15fd005e00b800920a6154400bc7150013002400e801710e5007600e8009002e157c8034009802e00244e4401d802e0292004c017014a005c4c68017001200144884009803a00242a28017006609bc183401d802e2442004c0171319001e00b88a90fc6007c00e8025000e11d44514007803a001c00488ae800f00742ec86fd0dfe181c3428729000e2282012c01d0996007c09288e10bb21bf437f86070d0a1ca44508537115e001e3db823f0f4e001a004c89f0012220200fc1011101007600f8537115e0074211401f803a005c3f7401d802e22a400e801f000a220200fc537115e154445f401d802e23c447985370525005e16986f70da6007c00b802f0731005e16986f7003a07a42538031002e0a8c0888027045605ea00bc01f038602cc00e801703d2129c0168947084a070c043825b0106169401885450b3a165c00f8025081a056416986fd0c0e1bdc369802b132230542228573132500b600b801d038607a40188545072a0b4c37b86df1efe00ac28185d1005a26442778bb70412026429e81c1055100c600b859d128a0072013c017003a103425382d30dee1b043698f7f07fa2f44285830305460444536802d004e27f42568496802f0e5400e81e9002e00c401b85b100563dfc4c88283004e13bc046403785a61bdc369850b060600745e8803105461c6441e403185a61bdc369801d003e02cc0e1850b060600c46768111054500c616986f70da6007c059802f83862f44415402b806200ac2a8801f13b900ae00e801f03d200ac01785330066276c2af89dc806700342fa402f803e2672015c01f005e0e6200ec01f003a00ac01980cb13ba15444ef403380560b4c37b86b30da600c40b38285030d00c600f80b3003e00be16986f70da6070c159402d803e02ca015c01d134e15444d2401d85a61bdc369801d038600ac00f802d030e0b4c37b86d317a22772016c02b05a61bdc369801d03862f444f2401d83d2007c1cc802b0a8a1744016801d058e0a3c05880471dbe08d2016c01f005616c428181091162032c1ae84ef13b900ae00f80b300560b4c37b81c30da62cac16986f70da6070c5e8853314a100ae0e182d30dee045c151401f83d2007c16986f700563f7c151402b85a61bdc36f81e9003e1b4c2d8836b0055007e16986f7003e0a8c0e487e2803f003c00f824d0aa24062015c1c91159007e0f4849505a61bdc36980cd1079003600685e3003e08d40588031003f003400f8005013e02c401683f300563fe47938389028a0f72015c3f30c4e3dfc3508f350c46134415b401f8bca178c31b8f4102ed003600683510bca0b8c05881ca801b0a3c006828b0122007c2f2822502d605da00fc36d0c5e01942fb823d0e9e007c83e8b4f20fe188c1d886350ae202e200fc5e5001e027c7e58c08801b0b6c0174005800a040429b804b001a14bc04b400d800a2f240f684a315fe2a1c0588225006100162518005016229fc51187d50092107a002c02b05c600dc02582e5001a2f2418f80050166007c1e58032800b128c002401f806e19fc02584a300560b8c18f8abd0062007c255800d0592273451f803b107201fc1828551145d00ee03f8b01083a1c342f88a7a80670fdc01940378056012c17182e51792304c1fb83e3006700d4161403185ca0b8c017c3f3068619342fb402b801a00ac506802da0fe13da015c4a3002208a40bb8a7f03122832014c4870001009e4f780270052157c29889ac805327bc2a889f0804f27cc014802713d500a629789ad0abe27ba013c5d113de27cc16986f70da62f440e488b4800b00140284025800a1582011c0050d9100860028594803f00146b6401d800a0ab200dc0051d5d006600285a6801f00642468001001e0af400c848d001e006c18b877f024e1a2408d8f91038a3b0c09d401b803212340008c170b3a25bc2a587fa80331dfc7bf8019089e0074010801a803b0064417401b8032003c012882e80331b3400783170efe049c252801908660b0c2b64019803200143bf84bf0036009c0078317024e1294297854701fa2bac0e785cf038a0b0c0d786f303660a3c2d38425038e0f541a7801d14c6274c45e8ddf1d0e10ec039401d8baa1bfc34282b717fa108200cc77f001e017425f82c3003a152c0e98e470032200200ec00f062e1dfc09382c31bbe046c0e28ec30255006e18b801b094a00741d681d106c61cda00ec54b0a8e007200dc00f013e007c2a3801a803f00a43bf816f001e0c5c093896f097e067c01182c500da007a014c09f001e1dfc25f82d1128a00a45318395085a14dc28c40298162189a012c395104d008e161810e803b003c00dc91900330e54488400f8032242c00c800f07d20f5418b84a50efe12bc00d801d085604cc011815f1efe074c25f80251002298c66d8e5502ae380a012c2b708f61cca011c1d31016200c25f811302b2395200ec363001d006e007801b06c6223200dc005001e0fb41f086e5006a151c00c84a51e22436c2f64019800a003c00c801b06ca1234163828f1d5e207a00dc3170266006c0128396803701a447d4019894a0c5c00c801b08550066007836508ce00642a584af07d60fa41ea877f003a027c04c802314c606945ba825b0061008e25f862712bd007600784a5062e)) (q (ReplayFast.packedGroup 4 0x6400d8195023e09da00dc2e105ca094400c80111dd900561b4836300290066006801a802f002483c4015800a07bc2ef8744802700142b680008013002400240118a760012003c535000b001c002400b80163a22007c2e5002203bc114807a80173a342498df280131234000400580120012003c551000d002600580090e722b341f283f905861c0401a8ad0800b00144ec400b800a2652004c0051231001e4eb8005801214bc00485371efe001c0048015003e02bc00282d30dee0adc25386c1001e0e740ef81cd00161104203830b095a0cac24b836d010a0464275832704d1003e7bf80070012005400282d30dee0adc360815b204a002e005809303bd002e4d88551135d001e00a80170012174418d800f0026070c00e80070a6e002c2e782d30dee19c400c8f7f05a61bd435d815901da192c42e855110bd006600684a701ee1c6c27d80fd09760062003c009002a003c009801d1f0e001c2e882c30209005600e8009004a005429b89cf0aa224fa00ac025002a00240808828804b005400480250a6e040437740258a6e157c2ab8940802b0014004853705a61bdc00981c3056e254c23a8014803f002429b801f0aa2289a00fc0090a6e3ef200ec52f0011005e00b85370011005e00b85511321005e004852f140d001600487750012) (q (ReplayFast.packedGroup 3 0x1400180070a76407a001c005001a006c37485350052012c00c82e105ca094400880090f96418c13b8797224e035c07781731efe3f5c00b87d109820e0c34f901d0f52002c0018443014e07ec01c80750c1a18441bd863f0f9a36d40ae8dee801b006c008800d0026003c0bb4013800a14e400085db001a14d401482e1002a004c0cc8020802b0014014804b1efe12fc000836306be0d4c17087d102e2019c0028029009612fc000835f06d214e4004801508861eb426880e90f9a0edc4d08a650c820c1449b401b800a0b84172825100023fec1b4828f0a6a14e40ca80050b8e3c34086802280330b8417282510022) (ReplayFast.packedGroup 0 0x4400380030aae00044c94003931e000600280010bbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31075 : (runProg 6 (evenMask 217) (s31075,get4 s31075 0) p31075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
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
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h55 h63 h64 h76 h80 h84 h90 h93 h100 h109 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have good : Claims4 f s31075 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4930 u14 14) u22 22),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5639 u32 32) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),Z6436,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3325,(R Z7407 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R (R Z5059 u22 22) u29 29) u84 84) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5818 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2271,Z6654,Z2271,Z2271⟩,⟨Z3609,Z7715,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5208 u22 22) u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1706,Z6056,Z1706,Z1706⟩,⟨(R Z2556 u117 117),Z6860,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3864⟩,⟨⟨(R u7 Z710 7),Z5501,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1919 u109 109),Z6260,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2945 57),Z7089,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4969 u14 14) u29 29) u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,Z5733,Z1108,Z1108⟩,⟨(R (R Z2161 u46 46) u58 58),Z6498,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,(R Z7475 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z294,(R (R (R Z5104 u29 29) u84 84) u93 93),Z294,Z294⟩,⟨Z1375,(R Z5857 u117 117),Z1375,Z1375⟩,⟨(R u126 Z2388 126),Z6734,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3663,Z7843,Z3663,Z3663⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5241 u22 22) u32 32),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1755,(R Z6112 u80 80),Z1755,Z1755⟩,⟨(R Z2637 u52 52),Z6892,(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R Z4092 u14 14) u109 109)⟩,⟨⟨(R u12 Z765 12),(R (R Z5544 u29 29) u93 93),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1963,(R Z6314 u80 80),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z7147,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4573 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5006 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),Z5768,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2210,(R Z6538 u28 28),Z2210,Z2210⟩,⟨Z3475,(R Z7524 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u71 Z322 71),(R Z5138 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5972 u80 80),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2449 u109 109),(R Z6779 u80 80),(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3735⟩,⟨⟨(R Z544 u76 76),(R (R Z5307 u22 22) u117 117),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u100 Z1799 100),Z6154,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6941 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4178 u84 84)⟩,⟨⟨Z859,(R (R (R Z5568 u29 29) u93 93) u117 117),Z859,Z859⟩,⟨(R u7 Z1995 7),Z6360,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z7205 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4634 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5029 u14 14) u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1205 u22 22),(R Z5793 u109 109),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2239,Z6584,Z2239,Z2239⟩,⟨Z3524,(R Z7589 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z339 7),(R Z5158 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6004,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R Z2501 u128 128),Z6814,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3820⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z5461,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6200,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u55 Z2837 55),Z7049,(R u55 Z2837 55),(R u55 Z2837 55)⟩,Z4350⟩,⟨⟨Z924,(R Z5611 u32 32),Z924,Z924⟩,⟨(R u100 Z2057 100),Z6402,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z3120 u128 128),Z7261,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R (R Z4904 u14 14) u22 22) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4934 u14 14) u22 22),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z5647 u32 32) u117 117),Z1023,Z1023⟩,⟨(R u57 Z2097 57),Z6452,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3337,(R Z7415 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5066 u22 22) u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1341,(R Z5826 u109 109),Z1341,Z1341⟩,⟨(R u100 Z2279 100),Z6674,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3620,(R Z7754 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z427 65),(R Z5219 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1731,Z6066,Z1731,Z1731⟩,⟨(R (R Z2585 u54 54) u58 58),Z6870,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5513 u29 29) u32 32) u93 93) u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6276,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2949 121),Z7096,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4434 u32 32)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4974 u14 14) u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,(R Z5743 u117 117),Z1118,Z1118⟩,⟨Z2177,Z6506,Z2177,Z2177⟩,⟨Z3388,(R Z7491 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1381,(R Z5864 u117 117),Z1381,Z1381⟩,⟨(R u126 Z2394 126),Z6739,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3689⟩,⟨⟨Z493,(R Z5271 u22 22),Z493,Z493⟩,⟨Z1763,Z6120,Z1763,Z1763⟩,⟨(R u116 Z2648 116),Z6896,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R (R Z4133 u29 29) u84 84) u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5551 u29 29) u93 93) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1973,(R Z6322 u80 80),Z1973,Z1973⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7159,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4595⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5013 u14 14) u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z5772,(R u55 (R u7 Z1148 7) 55),(R u55 (R u7 Z1148 7) 55)⟩,⟨Z2220,(R Z6550 u28 28),Z2220,Z2220⟩,⟨Z3500,Z7542,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z327 71),(R Z5143 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1553,Z5980,Z1553,Z1553⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6786 u80 80),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3759⟩,⟨⟨(R u12 Z550 12),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z6174 u80 80),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u126 Z2816 126),(R Z6961 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4201 u22 22) u32 32)⟩,⟨⟨(R u26 Z879 26),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u71 Z2010 71),Z6368,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3058 121),Z7220,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4650⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5036 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1212,(R Z5798 u117 117),Z1212,Z1212⟩,⟨Z2243,Z6602,Z2243,Z2243⟩,⟨Z3547,(R Z7593 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z343 7),(R Z5163 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1663 1),Z6014,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6829 u28 28),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,Z3829⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5476,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6212,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u63 (R u55 Z2842 55) 63),(R Z7068 u80 80),(R u63 (R u55 Z2842 55) 63),(R u63 (R u55 Z2842 55) 63)⟩,(R (R (R Z4371 u29 29) u32 32) u93 93)⟩,⟨⟨Z942,(R Z5618 u32 32),Z942,Z942⟩,⟨(R u100 Z2067 100),(R Z6410 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3205 126),Z7279,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4911 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4956 u14 14),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1049 u29 29),Z5712,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u121 Z2119 121),Z6466,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R (R Z7445 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z5070 u22 22) u84 84),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1363 u28 28),Z5838,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2291 u76 76),Z6713,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3641,Z7800,Z3641,Z3641⟩⟩,⟨⟨Z440,(R (R (R Z5229 u22 22) u29 29) u93 93),Z440,Z440⟩,⟨(R u100 Z1741 100),Z6080,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u116 Z2599 116),Z6884,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3939⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5517 u29 29) u32 32) u93 93) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1931,(R Z6296 u80 80),Z1931,Z1931⟩,⟨(R u121 Z2953 121),Z7100,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4454 u32 32) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4981 u14 14) u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),Z5750,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2187,Z6514,Z2187,Z2187⟩,⟨Z3428,Z7501,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5116 u32 32) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1389,Z5956,Z1389,Z1389⟩,⟨(R u63 Z2407 63),Z6750,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3707⟩,⟨⟨(R u12 Z503 12),(R (R Z5286 u22 22) u109 109),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1787 u36 36),(R Z6130 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u116 Z2697 116),Z6913,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4146 u84 84)⟩,⟨⟨(R u65 Z843 65),(R (R Z5556 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,(R Z6332 u80 80),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7188 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4606 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5018 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1163 71),(R Z5779 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2224,(R Z6558 u28 28),Z2224,Z2224⟩,⟨Z3506,Z7557,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z331 71),(R Z5148 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5988,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2463,Z6795,Z2463,Z2463⟩,Z3775⟩,⟨⟨(R u12 Z557 12),(R Z5436 u32 32),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1851 100),Z6182,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 (R u55 Z2827 55) 63),Z7019,(R u63 (R u55 Z2827 55) 63),(R u63 (R u55 Z2827 55) 63)⟩,(R Z4230 u22 22)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5578 u29 29) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),Z6376,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z7241,Z3071,Z3071⟩,Z4662⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z5042 u14 14),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1224,Z5804,Z1224,Z1224⟩,⟨(R u12 Z2249 12),Z6614,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3564,Z7614,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z364 71),(R Z5172 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1692 65),Z6032,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2515 57),(R Z6841 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3837⟩,⟨⟨Z696,(R (R Z5484 u109 109) u117 117),Z696,Z696⟩,⟨Z1879,Z6220,Z1879,Z1879⟩,⟨(R u55 Z2888 55),(R Z7078 u80 80),(R u55 Z2888 55),(R u55 Z2888 55)⟩,(R (R (R Z4390 u29 29) u93 93) u109 109)⟩,⟨⟨(R Z964 u84 84),(R Z5622 u32 32),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2071,Z6418,Z2071,Z2071⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7322 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R (R Z4916 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4961 u14 14),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5718,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2145,Z6480,Z2145,Z2145⟩,⟨Z3373,(R (R Z7450 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z290,(R Z5097 u84 84),Z290,Z290⟩,⟨Z1370,Z5844,Z1370,Z1370⟩,⟨(R (R Z2319 u46 46) u61 61),Z6727,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3647,Z7820,Z3647,Z3647⟩⟩,⟨⟨Z473,(R (R (R Z5233 u22 22) u29 29) u93 93),Z473,Z473⟩,⟨(R u100 Z1750 100),Z6102,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u55 Z2625 55),Z6888,(R u55 Z2625 55),(R u55 Z2625 55)⟩,(R (R (R Z4066 u14 14) u29 29) u93 93)⟩,⟨⟨(R u71 Z748 71),(R (R Z5537 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1954,(R Z6306 u80 80),Z1954,Z1954⟩,⟨(R u121 Z2957 121),(R Z7118 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4543⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4985 u14 14) u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1132 7),(R Z5757 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2196,Z6522,Z2196,Z2196⟩,⟨Z3446,Z7515,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5120 u32 32) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,Z5964,Z1393,Z1393⟩,⟨(R u63 Z2418 63),Z6757,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3713⟩,⟨⟨Z538,(R Z5300 u22 22),Z538,Z538⟩,⟨Z1791,Z6144,Z1791,Z1791⟩,⟨(R u116 (R u100 Z2706 100) 116),(R (R Z6936 u28 28) u80 80),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5562 u29 29) u93 93) u109 109) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u55 (R u7 Z1987 7) 55),Z6350,(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7198 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4611⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5023 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1177 u119 119),Z5786,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2233,Z6574,Z2233,Z2233⟩,⟨Z3517,(R Z7578 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z335 7),(R Z5152 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5996,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6802,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3783⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5440 u32 32),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u100 Z1855 100),Z6192,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u55 Z2832 55),Z7039,(R u55 Z2832 55),(R u55 Z2832 55)⟩,Z4334⟩,⟨⟨(R Z915 u90 90),(R (R Z5584 u29 29) u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2052 u36 36),Z6384,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7250 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4686⟩⟩,⟨⟨⟨Z194,(R Z5048 u14 14),Z194,Z194⟩,⟨(R Z1233 u84 84),Z5809,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u12 Z2258 12),Z6636,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3572,Z7627,Z3572,Z3572⟩⟩,⟨⟨Z387,(R (R Z5183 u84 84) u117 117),Z387,Z387⟩,⟨(R u65 Z1700 65),(R Z6044 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),(R Z6845 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3860⟩,⟨⟨(R Z703 u94 94),Z5494,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1894,Z6244,Z1894,Z1894⟩,⟨(R (R Z2928 u119 119) u128 128),(R Z7085 u28 28),(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩,(R (R Z4402 u29 29) u93 93)⟩,⟨⟨Z971,(R Z5632 u32 32),Z971,Z971⟩,⟨(R u100 Z2075 100),Z6428,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3320,(R (R Z7401 u28 28) u80 80),Z3320,Z3320⟩,(R (R (R (R Z4923 u14 14) u22 22) u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4931 u14 14) u22 22),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5640 u32 32),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2091 57),Z6438,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3326,(R Z7408 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5060 u22 22) u32 32) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5819 u109 109) u117 117),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u100 Z2273 100),Z6656,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3610,Z7724,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z421 65),(R Z5213 u22 22),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1712,Z6058,Z1712,Z1712⟩,⟨Z2560,Z6865,Z2560,Z2560⟩,Z3866⟩,⟨⟨(R u7 Z713 7),(R Z5503 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1920 u117 117),Z6264,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),Z7090,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4970 u14 14) u29 29) u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,(R Z5734 u117 117),Z1112,Z1112⟩,⟨(R (R Z2162 u46 46) u58 58),Z6500,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3384,(R Z7476 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z295,(R (R (R Z5105 u29 29) u84 84) u93 93),Z295,Z295⟩,⟨Z1376,(R Z5858 u117 117),Z1376,Z1376⟩,⟨(R u126 Z2390 126),Z6735,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3665⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5244 u22 22) u32 32),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1756,Z6114,Z1756,Z1756⟩,⟨(R u116 Z2642 116),Z6893,(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4104 u14 14)⟩,⟨⟨(R u12 Z776 12),(R (R Z5546 u29 29) u93 93),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1966,(R Z6316 u80 80),Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z7148,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5007 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1143 7),Z5769,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2212,(R Z6542 u28 28),Z2212,Z2212⟩,⟨Z3491,(R Z7526 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5140 u84 84) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5974,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6780 u80 80),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3737⟩,⟨⟨Z545,(R (R (R Z5418 u29 29) u32 32) u93 93),Z545,Z545⟩,⟨Z1817,Z6156,Z1817,Z1817⟩,⟨(R u126 Z2812 126),(R Z6942 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4182 u84 84)⟩,⟨⟨Z864,(R (R Z5569 u29 29) u93 93),Z864,Z864⟩,⟨(R u55 (R u7 Z1996 7) 55),(R Z6362 u28 28),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u121 Z3046 121),Z7211,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5031 u14 14) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5794 u109 109),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2240,Z6586,Z2240,Z2240⟩,⟨Z3525,(R Z7590 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z340 7),(R Z5160 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6008,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6815,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3823⟩,⟨⟨(R Z625 u29 29),Z5467,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6202,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u55 Z2838 55),Z7050,(R u55 Z2838 55),(R u55 Z2838 55)⟩,(R Z4354 u117 117)⟩,⟨⟨Z926,(R Z5612 u32 32),Z926,Z926⟩,⟨(R u100 Z2061 100),Z6404,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u126 Z3197 126),Z7268,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R (R Z4907 u14 14) u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4935 u14 14) u22 22),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1044 u22 22) u29 29),Z5708,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u57 Z2099 57),(R Z6456 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3339,(R Z7417 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z247,(R (R Z5067 u22 22) u84 84),Z247,Z247⟩,⟨Z1352,(R (R Z5828 u109 109) u117 117),Z1352,Z1352⟩,⟨Z2280,Z6680,Z2280,Z2280⟩,⟨Z3632,(R Z7759 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R (R Z5222 u22 22) u29 29) u32 32) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1734 u36 36),Z6068,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6874,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3881⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5514 u29 29) u32 32) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,Z6280,Z1924,Z1924⟩,⟨(R u121 Z2950 121),(R Z7097 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4438 u32 32) u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z4975 u14 14) u29 29) u93 93) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,Z5744,Z1121,Z1121⟩,⟨Z2183,Z6508,Z2183,Z2183⟩,⟨Z3390,Z7494,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1384,Z5866,Z1384,Z1384⟩,⟨Z2401,Z6744,Z2401,Z2401⟩,Z3690⟩,⟨⟨(R u12 Z497 12),(R Z5274 u22 22),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1765,Z6124,Z1765,Z1765⟩,⟨(R u116 Z2649 116),Z6897,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R (R Z4134 u29 29) u84 84) u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5552 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1974,(R Z6324 u80 80),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7163,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4598⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5015 u14 14),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u55 (R u7 Z1149 7) 55),Z5774,(R u55 (R u7 Z1149 7) 55),(R u55 (R u7 Z1149 7) 55)⟩,⟨Z2221,(R Z6552 u28 28),Z2221,Z2221⟩,⟨Z3501,Z7543,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5144 u84 84) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1574 u29 29) u32 32),Z5982,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2454,(R Z6789 u80 80),Z2454,Z2454⟩,Z3760⟩,⟨⟨(R u12 Z551 12),(R (R Z5428 u29 29) u93 93),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u100 Z1848 100),(R Z6176 u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u126 Z2818 126),Z6967,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4203 u22 22) u32 32)⟩,⟨⟨(R Z887 u22 22),(R (R Z5574 u29 29) u93 93),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u71 Z2012 71),Z6370,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),Z7223,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5037 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1217,Z5799,Z1217,Z1217⟩,⟨Z2245,Z6604,Z2245,Z2245⟩,⟨Z3548,(R Z7594 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5165 u84 84) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1666 1),Z6016,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,Z6832,Z2507,Z2507⟩,Z3830⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5478,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u100 Z1866 100),Z6214,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u63 (R u55 Z2843 55) 63),(R Z7069 u80 80),(R u63 (R u55 Z2843 55) 63),(R u63 (R u55 Z2843 55) 63)⟩,(R (R Z4382 u29 29) u93 93)⟩,⟨⟨Z943,(R Z5619 u32 32),Z943,Z943⟩,⟨(R u100 Z2068 100),(R Z6412 u28 28),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 Z3207 126),Z7283,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R (R Z4913 u14 14) u84 84) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4957 u14 14),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1072 u117 117),(R Z5713 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2123 121),Z6468,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3357,(R (R Z7446 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z287,(R (R Z5071 u22 22) u84 84),Z287,Z287⟩,⟨(R Z1364 u28 28),Z5840,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,Z6723,Z2310,Z2310⟩,⟨Z3642,Z7809,Z3642,Z3642⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R (R Z5230 u22 22) u29 29) u93 93),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1743,Z6082,Z1743,Z1743⟩,⟨(R u116 Z2602 116),Z6885,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3967⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5518 u29 29) u32 32) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1937,(R Z6298 u80 80),Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z7102,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4458 u32 32)⟩⟩,⟨⟨⟨Z35,(R (R Z4982 u14 14) u32 32),Z35,Z35⟩,⟨(R Z1127 u94 94),Z5754,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2188,Z6516,Z2188,Z2188⟩,⟨Z3437,Z7503,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5117 u32 32) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1390,Z5958,Z1390,Z1390⟩,⟨Z2408,Z6751,Z2408,Z2408⟩,Z3708⟩,⟨⟨Z519,(R (R (R Z5288 u22 22) u109 109) u117 117),Z519,Z519⟩,⟨(R Z1788 u36 36),(R Z6132 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6914,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5559 u29 29) u93 93) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),(R Z6334 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),(R Z7189 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4607 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5019 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1167 71),Z5780,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2225,(R Z6560 u28 28),Z2225,Z2225⟩,⟨Z3509,Z7558,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5149 u84 84) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5990 u28 28),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2472,(R Z6796 u28 28),Z2472,Z2472⟩,Z3776⟩,⟨⟨(R u12 Z559 12),(R Z5437 u32 32),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6184,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u55 Z2828 55),Z7023,(R u55 Z2828 55),(R u55 Z2828 55)⟩,(R Z4318 u32 32)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5579 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2024 u119 119),Z6378,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7244,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4666⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z5043 u14 14) u117 117),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1228,Z5805,Z1228,Z1228⟩,⟨(R u12 Z2252 12),Z6618,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3568,Z7615,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5174 u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1694 65),Z6034,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2516 57),(R Z6842 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3854⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5488,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1885,Z6224,Z1885,Z1885⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7079 u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R (R Z4391 u29 29) u93 93) u109 109)⟩,⟨⟨(R Z966 u84 84),(R Z5623 u32 32),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2072,Z6420,Z2072,Z2072⟩,⟨Z3317,(R Z7357 u28 28),Z3317,Z3317⟩,(R (R (R Z4917 u14 14) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4962 u14 14) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,Z5723,Z1103,Z1103⟩,⟨Z2151,Z6484,Z2151,Z2151⟩,⟨Z3375,(R Z7463 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z291,(R (R Z5098 u84 84) u117 117),Z291,Z291⟩,⟨Z1372,(R Z5847 u117 117),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z6728,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3649,Z7827,Z3649,Z3649⟩⟩,⟨⟨Z484,(R (R Z5237 u22 22) u32 32),Z484,Z484⟩,⟨(R u100 Z1752 100),Z6104,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2629,Z6889,Z2629,Z2629⟩,(R (R (R Z4068 u14 14) u29 29) u93 93)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5538 u29 29) u93 93) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1955,(R Z6308 u80 80),Z1955,Z1955⟩,⟨(R u121 Z2958 121),Z7125,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4554⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4986 u14 14) u32 32),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1135 7),Z5758,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨Z3447,Z7518,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5121 u32 32) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1427,Z5966,Z1427,Z1427⟩,⟨Z2432,Z6760,Z2432,Z2432⟩,Z3716⟩,⟨⟨(R Z540 u76 76),(R Z5301 u22 22),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u100 Z1794 100),Z6148,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6938 u80 80),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5563 u29 29) u93 93) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),Z6352,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7199 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4614⟩⟩,⟨⟨⟨Z87,(R Z5024 u14 14),Z87,Z87⟩,⟨Z1182,(R Z5790 u109 109),Z1182,Z1182⟩,⟨Z2236,Z6576,Z2236,Z2236⟩,⟨Z3519,Z7581,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5153 u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1637,Z5998,Z1637,Z1637⟩,⟨Z2481,Z6803,Z2481,Z2481⟩,Z3784⟩,⟨⟨Z599,Z5458,Z599,Z599⟩,⟨(R u116 (R u100 Z1856 100) 116),(R Z6194 u28 28),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u63 (R u55 Z2833 55) 63),Z7040,(R u63 (R u55 Z2833 55) 63),(R u63 (R u55 Z2833 55) 63)⟩,(R Z4338 u109 109)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5603 u32 32),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2053 u36 36),Z6386,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u116 Z3105 116),(R Z7252 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5051 u14 14) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R Z5812 u117 117),Z1235,Z1235⟩,⟨(R u12 Z2261 12),Z6638,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3574,Z7679,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z392 1),(R Z5184 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1701 65),Z6048,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6852,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3861⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5496,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1895,Z6248,Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z7086,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z973,(R Z5633 u32 32),Z973,Z973⟩,⟨Z2080,Z6430,Z2080,Z2080⟩,⟨Z3321,(R Z7403 u80 80),Z3321,Z3321⟩,(R (R (R Z4924 u14 14) u22 22) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4932 u14 14) u22 22),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5643 u32 32) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u57 Z2093 57),Z6440,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3328,(R Z7412 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5063 u22 22) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5820 u109 109),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2274,Z6660,Z2274,Z2274⟩,⟨Z3611,Z7727,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z422 65),(R Z5216 u22 22),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,Z6060,Z1729,Z1729⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6866,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5511 u29 29) u32 32) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6268,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z7091,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4414 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z4971 u14 14) u29 29) u93 93) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z5736,Z1114,Z1114⟩,⟨Z2166,Z6502,Z2166,Z2166⟩,⟨Z3385,(R Z7479 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z296,(R (R (R (R Z5107 u29 29) u84 84) u93 93) u109 109),Z296,Z296⟩,⟨Z1378,Z5860,Z1378,Z1378⟩,⟨(R u126 Z2391 126),Z6737,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3666⟩,⟨⟨(R Z491 u90 90),(R (R Z5245 u22 22) u32 32),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1757,Z6116,Z1757,Z1757⟩,⟨(R u116 Z2643 116),Z6894,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R Z4105 u14 14) u117 117)⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R (R Z5547 u29 29) u93 93) u117 117),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1971,(R Z6318 u80 80),Z1971,Z1971⟩,⟨(R u121 Z2963 121),Z7155,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5008 u14 14) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u55 (R u7 Z1145 7) 55),(R Z5770 u117 117),(R u55 (R u7 Z1145 7) 55),(R u55 (R u7 Z1145 7) 55)⟩,⟨Z2217,(R Z6544 u28 28),Z2217,Z2217⟩,⟨Z3495,(R Z7527 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u71 Z325 71),(R Z5141 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5976,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6782 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3756⟩,⟨⟨(R u12 Z547 12),(R (R Z5420 u29 29) u93 93),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u100 Z1845 100),Z6160,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u126 Z2813 126),(R Z6943 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4194 u22 22)⟩,⟨⟨(R u26 Z866 26),(R (R Z5570 u29 29) u93 93),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R Z6364 u28 28),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u121 Z3047 121),Z7216,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5032 u14 14) u109 109) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1207 u32 32),Z5796,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2241,Z6588,Z2241,Z2241⟩,⟨Z3545,(R Z7591 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5161 u84 84) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6010,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6825,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,Z3825⟩,⟨⟨(R Z646 u93 93),Z5468,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u100 Z1862 100),Z6206,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u63 (R u55 Z2839 55) 63),Z7054,(R u63 (R u55 Z2839 55) 63),(R u63 (R u55 Z2839 55) 63)⟩,Z4358⟩,⟨⟨Z938,(R (R Z5613 u32 32) u117 117),Z938,Z938⟩,⟨(R u100 Z2062 100),Z6406,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 Z3198 126),Z7269,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4908 u14 14) u32 32) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4952 u14 14) u29 29) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u22 22),Z5710,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u121 Z2112 121),Z6460,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3351,(R Z7419 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z5068 u22 22) u84 84),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1358,(R Z5829 u109 109),Z1358,Z1358⟩,⟨(R u100 Z2282 100),Z6690,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3633,(R Z7760 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5226 u22 22) u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1735 u36 36),Z6074,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2590 116),Z6875,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3882⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5515 u29 29) u32 32) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1925,Z6284,Z1925,Z1925⟩,⟨(R u121 Z2951 121),Z7098,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4446 u32 32)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4976 u14 14) u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),(R Z5747 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2185,Z6510,Z2185,Z2185⟩,⟨Z3425,Z7497,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1387,(R Z5869 u117 117),Z1387,Z1387⟩,⟨Z2402,Z6745,Z2402,Z2402⟩,Z3691⟩,⟨⟨(R u12 Z499 12),(R Z5275 u22 22),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1779,Z6126,Z1779,Z1779⟩,⟨(R Z2665 u119 119),Z6898,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R (R Z4137 u32 32) u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5554 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1975,(R Z6328 u80 80),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7164,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5016 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1158 71),Z5776,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2222,(R Z6554 u28 28),Z2222,Z2222⟩,⟨Z3503,Z7548,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z329 71),(R Z5145 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1584,Z5984,Z1584,Z1584⟩,⟨Z2459,(R Z6790 u80 80),Z2459,Z2459⟩,Z3762⟩,⟨⟨(R u12 Z553 12),(R Z5433 u32 32),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u100 Z1849 100),Z6178,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2821 u117 117),Z6968,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4218 u22 22)⟩,⟨⟨Z897,(R (R Z5575 u29 29) u93 93),Z897,Z897⟩,⟨(R u71 Z2016 71),Z6372,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3060 121),Z7224,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5038 u14 14) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,Z5800,Z1222,Z1222⟩,⟨(R u12 Z2246 12),Z6606,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3550,Z7608,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5166 u84 84) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1672 1),Z6020,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6835,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3833⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z5479,(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1871,Z6216,Z1871,Z1871⟩,⟨(R u55 Z2848 55),(R (R Z7072 u28 28) u80 80),(R u55 Z2848 55),(R u55 Z2848 55)⟩,(R (R Z4383 u29 29) u93 93)⟩,⟨⟨Z954,(R Z5620 u32 32),Z954,Z954⟩,⟨(R u100 Z2069 100),Z6414,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7287,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4914 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4958 u14 14) u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5715,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),Z6472,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3359,(R (R Z7448 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z288,(R (R Z5089 u32 32) u84 84),Z288,Z288⟩,⟨(R Z1365 u28 28),Z5841,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6725,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3644,Z7812,Z3644,Z3644⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R (R (R (R Z5231 u22 22) u29 29) u93 93) u117 117),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1746,Z6084,Z1746,Z1746⟩,⟨Z2611,(R Z6886 u80 80),Z2611,Z2611⟩,(R (R Z4054 u14 14) u22 22)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5519 u29 29) u32 32) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6300 u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7103,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4462 u32 32)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4983 u14 14) u32 32) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1128 u94 94),Z5755,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2189,Z6518,Z2189,Z2189⟩,⟨Z3441,(R Z7512 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5118 u32 32) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1391,Z5960,Z1391,Z1391⟩,⟨(R u63 Z2411 63),Z6753,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3710⟩,⟨⟨Z531,(R Z5292 u22 22),Z531,Z531⟩,⟨(R Z1789 u36 36),Z6136,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6926,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5560 u29 29) u93 93) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),(R Z6336 u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R (R Z7192 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4609⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5021 u14 14) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1169 71),(R Z5783 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2226,Z6570,Z2226,Z2226⟩,⟨Z3512,Z7561,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z333 71),(R Z5150 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5992 u28 28),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6798,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3780⟩,⟨⟨(R u12 Z561 12),(R Z5438 u32 32),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1853 100),Z6188,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u55 Z2829 55),Z7031,(R u55 Z2829 55),(R u55 Z2829 55)⟩,Z4326⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5581 u29 29) u93 93) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2030,Z6380,Z2030,Z2030⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7245,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4674⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5044 u14 14),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1229 u84 84),(R Z5807 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2254,Z6632,Z2254,Z2254⟩,⟨Z3569,Z7623,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z367 71),(R Z5176 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1695 65),Z6036,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z6843 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3858⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5489,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1888,(R Z6236 u80 80),Z1888,Z1888⟩,⟨(R u116 Z2917 116),Z7082,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R (R Z4392 u29 29) u93 93) u109 109)⟩,⟨⟨(R Z967 u84 84),(R (R Z5626 u32 32) u109 109),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z2073 100),Z6422,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z3318,(R Z7398 u80 80),Z3318,Z3318⟩,(R (R Z4918 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4963 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z5727 u109 109),Z1105,Z1105⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6494 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3378,(R Z7464 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z292,(R Z5099 u84 84),Z292,Z292⟩,⟨Z1373,(R Z5853 u117 117),Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z6731,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3651,Z7834,Z3651,Z3651⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5238 u22 22) u32 32),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1753 100),Z6108,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u55 Z2630 55),Z6890,(R u55 Z2630 55),(R u55 Z2630 55)⟩,(R (R Z4069 u14 14) u32 32)⟩,⟨⟨(R u71 Z751 71),(R (R Z5539 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1957,(R (R Z6310 u28 28) u80 80),Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R Z7133 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1137 7),Z5759,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2204,(R Z6534 u28 28),Z2204,Z2204⟩,⟨Z3469,(R Z7522 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5122 u32 32) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5968,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2434,Z6761,Z2434,Z2434⟩,Z3719⟩,⟨⟨(R Z541 u76 76),(R (R Z5303 u22 22) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u100 Z1796 100),Z6150,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6939 u80 80),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,(R Z4171 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5566 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z6356,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z7202,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4630 u109 109)⟩⟩,⟨⟨⟨Z88,(R (R Z5025 u14 14) u117 117),Z88,Z88⟩,⟨Z1201,(R Z5791 u109 109),Z1201,Z1201⟩,⟨Z2237,Z6580,Z2237,Z2237⟩,⟨Z3521,Z7584,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z337 7),(R Z5154 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6000,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2482,(R Z6808 u28 28),Z2482,Z2482⟩,Z3786⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5459,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u100 Z1857 100),(R Z6196 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u63 (R u55 Z2834 55) 63),Z7042,(R u63 (R u55 Z2834 55) 63),(R u63 (R u55 Z2834 55) 63)⟩,Z4342⟩,⟨⟨Z917,(R (R Z5604 u32 32) u117 117),Z917,Z917⟩,⟨Z2054,Z6390,Z2054,Z2054⟩,⟨(R u116 Z3106 116),(R Z7253 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5052 u14 14) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5814,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2269,Z6640,Z2269,Z2269⟩,⟨Z3579,(R Z7693 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5187 u84 84) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1703 65),Z6050,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3862⟩,⟨⟨Z705,(R Z5499 u117 117),Z705,Z705⟩,⟨Z1897,Z6252,Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z7087,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4405 u29 29) u93 93) u117 117)⟩,⟨⟨Z976,(R (R Z5634 u32 32) u117 117),Z976,Z976⟩,⟨Z2083,Z6432,Z2083,Z2083⟩,⟨Z3322,(R Z7404 u80 80),Z3322,Z3322⟩,(R (R Z4926 u14 14) u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4933 u14 14) u22 22) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5644 u32 32),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),Z6450,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3335,(R (R Z7413 u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5065 u22 22) u84 84) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5821 u109 109),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u100 Z2276 100),Z6664,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3613,(R Z7751 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z424 65),(R Z5217 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1730,(R Z6062 u28 28),Z1730,Z1730⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6869,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3875⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5512 u29 29) u32 32) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6272,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7092,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4415 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4973 u14 14) u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,Z5741,Z1115,Z1115⟩,⟨Z2171,Z6504,Z2171,Z2171⟩,⟨Z3386,(R Z7483 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z298,(R (R (R Z5108 u29 29) u84 84) u93 93),Z298,Z298⟩,⟨Z1379,(R Z5863 u117 117),Z1379,Z1379⟩,⟨(R u126 Z2393 126),(R Z6738 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3672⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5270 u22 22),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1758,Z6118,Z1758,Z1758⟩,⟨(R u116 Z2647 116),Z6895,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4130 u84 84)⟩,⟨⟨Z811,(R (R Z5548 u29 29) u93 93),Z811,Z811⟩,⟨Z1972,(R Z6320 u80 80),Z1972,Z1972⟩,⟨(R u121 Z2964 121),Z7158,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5012 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1146 7),Z5771,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2219,(R Z6548 u28 28),Z2219,Z2219⟩,⟨Z3498,(R Z7528 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z326 71),(R Z5142 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5978,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2452 u127 127),(R (R Z6783 u28 28) u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3758⟩,⟨⟨(R u12 Z548 12),(R (R Z5426 u29 29) u93 93),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u100 Z1846 100),Z6172,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u126 Z2815 126),Z6956,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R (R Z4200 u22 22) u29 29) u93 93)⟩,⟨⟨(R u26 Z873 26),(R (R Z5572 u29 29) u93 93),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2007 71),Z6366,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3048 121),(R Z7217 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5033 u14 14) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1210,Z5797,Z1210,Z1210⟩,⟨Z2242,Z6592,Z2242,Z2242⟩,⟨Z3546,(R Z7592 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z342 7),(R Z5162 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1659,Z6012,Z1659,Z1659⟩,⟨(R (R Z2505 u80 80) u128 128),Z6826,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3827⟩,⟨⟨(R Z647 u109 109),Z5470,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6208,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u63 (R u55 Z2840 55) 63),Z7064,(R u63 (R u55 Z2840 55) 63),(R u63 (R u55 Z2840 55) 63)⟩,Z4362⟩,⟨⟨Z940,(R Z5615 u32 32),Z940,Z940⟩,⟨Z2064,Z6408,Z2064,Z2064⟩,⟨(R u126 Z3204 126),Z7275,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4910 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4955 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1047 u22 22) u29 29),Z5711,(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u121 Z2117 121),Z6462,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R Z7431 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5069 u22 22) u84 84) u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1359,(R (R Z5832 u109 109) u117 117),Z1359,Z1359⟩,⟨(R u100 Z2285 100),Z6692,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3635,(R Z7763 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z436,(R (R (R Z5228 u22 22) u29 29) u93 93),Z436,Z436⟩,⟨(R u100 Z1740 100),Z6076,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 Z2598 116),Z6878,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3885⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5516 u29 29) u32 32) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1928,(R Z6294 u80 80),Z1928,Z1928⟩,⟨(R u121 Z2952 121),Z7099,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4450 u32 32)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4977 u14 14) u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),(R Z5748 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2186,Z6512,Z2186,Z2186⟩,⟨Z3427,Z7498,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1388,Z5954,Z1388,Z1388⟩,⟨(R u63 Z2404 63),(R Z6749 u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3696⟩,⟨⟨(R u12 Z500 12),(R Z5279 u22 22),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1782,Z6128,Z1782,Z1782⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z6902 u80 80),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,(R (R Z4138 u32 32) u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5555 u29 29) u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1976,(R Z6330 u80 80),Z1976,Z1976⟩,⟨Z3018,Z7167,Z3018,Z3018⟩,Z4603⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5017 u14 14) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1161 71),Z5777,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2223,(R Z6556 u28 28),Z2223,Z2223⟩,⟨Z3505,Z7549,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z330 71),(R Z5146 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1585,Z5986,Z1585,Z1585⟩,⟨Z2461,Z6793,Z2461,Z2461⟩,Z3763⟩,⟨⟨(R u12 Z555 12),(R Z5434 u32 32),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6180,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u55 Z2826 55),Z6989,(R u55 Z2826 55),(R u55 Z2826 55)⟩,(R (R Z4221 u22 22) u109 109)⟩,⟨⟨Z909,(R (R (R Z5577 u29 29) u93 93) u117 117),Z909,Z909⟩,⟨(R u71 Z2018 71),Z6374,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3069 u127 127),Z7234,(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨Z141,(R Z5039 u14 14),Z141,Z141⟩,⟨Z1223,Z5802,Z1223,Z1223⟩,⟨Z2248,Z6610,Z2248,Z2248⟩,⟨Z3563,Z7609,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1689 65),Z6030,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2512 57),(R Z6840 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3835⟩,⟨⟨Z683,(R Z5483 u109 109),Z683,Z683⟩,⟨Z1876,Z6218,Z1876,Z1876⟩,⟨Z2878,(R Z7077 u80 80),Z2878,Z2878⟩,(R (R Z4386 u29 29) u93 93)⟩,⟨⟨Z958,(R (R Z5621 u32 32) u117 117),Z958,Z958⟩,⟨Z2070,Z6416,Z2070,Z2070⟩,⟨(R u63 (R u55 Z3231 55) 63),(R (R Z7297 u28 28) u80 80),(R u63 (R u55 Z3231 55) 63),(R u63 (R u55 Z3231 55) 63)⟩,(R (R Z4915 u14 14) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4959 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5717 u109 109),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2136,Z6476,Z2136,Z2136⟩,⟨Z3372,(R (R Z7449 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z289,(R Z5091 u84 84),Z289,Z289⟩,⟨Z1369,(R Z5843 u117 117),Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u61 61),Z6726,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3645,Z7818,Z3645,Z3645⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R (R Z5232 u22 22) u29 29) u93 93),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u100 Z1749 100),Z6092,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2613,Z6887,Z2613,Z2613⟩,(R Z4062 u14 14)⟩,⟨⟨(R u71 Z746 71),(R (R Z5532 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1951,(R Z6304 u80 80),Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z7104,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4530⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4984 u14 14) u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,Z5756,Z1129,Z1129⟩,⟨Z2194,Z6520,Z2194,Z2194⟩,⟨Z3443,Z7513,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5119 u32 32) u84 84) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨(R u63 Z2413 63),(R Z6754 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3712⟩,⟨⟨Z535,(R Z5296 u22 22),Z535,Z535⟩,⟨(R Z1790 u36 36),Z6142,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6933 u80 80),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5561 u29 29) u93 93) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),(R Z6340 u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),(R Z7195 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4610⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5022 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1172 71),(R Z5784 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2232,Z6572,Z2232,Z2232⟩,⟨Z3515,(R Z7568 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z334,(R Z5151 u84 84),Z334,Z334⟩,⟨(R Z1604 u127 127),Z5994,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6799,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3782⟩,⟨⟨(R u12 Z564 12),(R (R Z5439 u32 32) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6190,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u63 (R u55 Z2830 55) 63),(R Z7038 u80 80),(R u63 (R u55 Z2830 55) 63),(R u63 (R u55 Z2830 55) 63)⟩,Z4330⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5582 u29 29) u93 93) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2044,Z6382,Z2044,Z2044⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7249 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4682⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5047 u14 14) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1231 u84 84),Z5808,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u12 Z2255 12),Z6634,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3570,Z7624,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z370 71),(R Z5178 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1698 65),Z6040,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2535 121),(R Z6844 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3859⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5491,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1893,Z6240,Z1893,Z1893⟩,⟨(R u116 Z2923 116),Z7084,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨(R Z968 u84 84),(R (R (R Z5628 u32 32) u109 109) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z2074 100),Z6424,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3319,(R Z7400 u80 80),Z3319,Z3319⟩,(R (R Z4922 u14 14) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4966 u14 14) u29 29) u32 32) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1106,(R (R Z5728 u109 109) u117 117),Z1106,Z1106⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6496 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3380,(R Z7465 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z293,(R (R (R (R Z5102 u29 29) u32 32) u84 84) u93 93),Z293,Z293⟩,⟨Z1374,Z5854,Z1374,Z1374⟩,⟨(R u126 Z2386 126),(R Z6733 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3661,Z7837,Z3661,Z3661⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z5240 u22 22) u32 32),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u100 Z1754 100),(R Z6110 u80 80),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u55 Z2632 55),(R Z6891 u28 28),(R u55 Z2632 55),(R u55 Z2632 55)⟩,(R Z4082 u14 14)⟩,⟨⟨(R Z754 u80 80),(R (R Z5542 u29 29) u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1960,(R (R Z6312 u28 28) u80 80),Z1960,Z1960⟩,⟨(R u121 Z2960 121),Z7146,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4570⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4989 u14 14) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R Z5766 u109 109),(R u55 (R u7 Z1139 7) 55),(R u55 (R u7 Z1139 7) 55)⟩,⟨Z2207,(R Z6536 u28 28),Z2207,Z2207⟩,⟨Z3472,(R Z7523 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5123 u32 32) u84 84) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5970 u80 80),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6769 u28 28),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3733⟩,⟨⟨(R Z543 u76 76),(R Z5304 u22 22),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u100 Z1797 100),Z6152,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u55 Z2735 55),(R Z6940 u80 80),(R u55 Z2735 55),(R u55 Z2735 55)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u65 Z856 65),(R (R Z5567 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u55 (R u7 Z1993 7) 55),Z6358,(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u57 Z3033 57),Z7204,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5026 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z5792 u109 109) u117 117),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2238,Z6582,Z2238,Z2238⟩,⟨Z3522,(R Z7588 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z338 7),(R Z5155 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6002,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2485,Z6811,Z2485,Z2485⟩,Z3803⟩,⟨⟨(R Z621 u14 14),(R Z5460 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6198,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u63 (R u55 Z2836 55) 63),(R Z7043 u28 28),(R u63 (R u55 Z2836 55) 63),(R u63 (R u55 Z2836 55) 63)⟩,Z4346⟩,⟨⟨Z921,(R Z5605 u32 32),Z921,Z921⟩,⟨(R Z2055 u36 36),Z6392,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u116 Z3117 116),(R Z7254 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4722⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5054 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5817 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2270 100),Z6644,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3608,Z7709,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5188 u84 84) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1704 65),Z6052,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6858,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3863⟩,⟨⟨(R u7 Z707 7),Z5500,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z6256 u28 28),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R u57 Z2941 57),Z7088,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4406 u29 29) u93 93) u117 117)⟩,⟨⟨Z982,(R Z5638 u32 32),Z982,Z982⟩,⟨(R u57 Z2086 57),Z6434,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3324,(R Z7406 u80 80),Z3324,Z3324⟩,(R (R (R Z4929 u14 14) u22 22) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31075 ok31075)
