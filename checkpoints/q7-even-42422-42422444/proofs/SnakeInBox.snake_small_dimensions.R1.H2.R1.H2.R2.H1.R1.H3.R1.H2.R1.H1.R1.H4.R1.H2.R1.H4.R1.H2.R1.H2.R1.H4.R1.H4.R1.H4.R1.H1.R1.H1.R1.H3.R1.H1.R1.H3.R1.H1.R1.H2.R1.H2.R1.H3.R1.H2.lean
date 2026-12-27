import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s30074 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918836583665713163) (lf 90117) (lf 90117)) (node (lf 1008911880251736208) (lf 9150566947541339553850) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 55530236715075) (lf 765688909446594572) (lf 55530236715075) (lf 55530236715075)) (lf 57181383442468)) (node (node (lf 1155085) (lf 8855139800492854706200) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 1080990361923141704) (lf 1400875) (lf 1400875)) (node (lf 43985633050636) (lf 999900283486847014) (lf 43985633050636) (lf 43985633050636)) (lf 1974385)) (node (node (lf 12013756563) (lf 8855247889082935050268) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 1103478674856214536) (lf 16174686381) (lf 16174686381)) (lf 1728595) (lf 140203706269886)) (node (node (lf 85232590831888008332066826) (lf 9150666019036560490540) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088820228122) (lf 6124985639985762959368) (lf 34088820228122) (lf 34088820228122)) (lf 15101305037) (lf 3326271))) (node (node (node (lf 1204359) (lf 125353386082376) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1144019866924679232) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 7305793440084505690132) (lf 125907840311429) (lf 125907840311429)) (lf 131407143297191)) (node (node (lf 918828891648401540) (lf 9371756720948718764056) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26391299309604) (lf 8412697198885266473044) (lf 26391299309604) (lf 26391299309604)) (node (lf 5436465227) (lf 891820490707484740) (lf 5436465227) (lf 5436465227)) (lf 1153054011731607728)) (node (node (lf 99516339626131) (lf 9150503880653881835548) (lf 99516339626131) (lf 99516339626131)) (node (lf 1532083) (lf 1103472078591655956) (lf 1532083) (lf 1532083)) (lf 14295916741) (lf 3252619)) (node (node (lf 1286173) (lf 1080962874132201524) (lf 1286173) (lf 1286173)) (node (lf 11732417495893935505438) (lf 882806691161735176) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 123710025195679) (lf 3342673))) (node (node (node (lf 4630814725) (lf 1144030862041055243) (lf 4630814725) (lf 4630814725)) (node (lf 15369412773) (lf 9150620994035402981440) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 882787997316579350) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 13282196226605860044900)) (node (node (lf 1433759) (lf 1026904284635660312) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 9372062998708729348180) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 936853183077679166) (lf 16040714443) (lf 16040714443)) (lf 2040053)) (node (node (lf 10256524826167014998022) (lf 810742495758942252) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098979476296204436) (lf 1103492970520854566) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1745049) (lf 3260687)) (node (node (lf 2080595991) (lf 8412724202890844700724) (lf 2080595991) (lf 2080595991)) (node (lf 140200551866527) (lf 891787499989942280) (lf 140200551866527) (lf 140200551866527)) (lf 794704) (lf 1116976279532273688))) (node (node (node (lf 1122439) (lf 1117015860944044043) (lf 1122439) (lf 1122439)) (node (lf 11879637157) (lf 1117009263874179144) (lf 11879637157) (lf 11879637157)) (node (lf 13893214411) (lf 7674755346455666966554) (lf 13893214411) (lf 13893214411)) (lf 13503584177088541343790)) (node (node (lf 11879456905) (lf 8855419023669752184856) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 9150621011627589025888) (lf 16040583343) (lf 16040583343)) (lf 101553310987325458780586000) (lf 2007261)) (node (node (lf 10268893321) (lf 7822338316140471222316) (lf 10268893321) (lf 10268893321)) (node (lf 12416622745) (lf 134706147819630) (lf 12416622745) (lf 12416622745)) (lf 122610379350171) (lf 3162407)) (node (node (lf 12953313437) (lf 918836583665827898) (lf 12953313437) (lf 12953313437)) (node (lf 1153027620231119024) (lf 8191020978444014092300) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1859683) (lf 837764092583575563)))) (node (node (node (node (lf 548871) (lf 1080966172666970123) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 9150611983537613340730) (lf 2617548835) (lf 2617548835)) (node (lf 55530505183301) (lf 891813890684928012) (lf 55530505183301) (lf 55530505183301)) (lf 134155788370116)) (node (node (lf 81000834017446539126980612) (lf 7527046284777389129752) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 1144046255204073544) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 7674737338654227218470) (lf 112713566560397) (lf 112713566560397)) (lf 62129454063665)) (node (node (lf 29139004465171) (lf 9150422815860589019164) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460881) (lf 1103490769484300296) (lf 12953460881) (lf 12953460881)) (lf 14295916739) (lf 17249067201)) (node (node (lf 102815008792731) (lf 8264979113515059462196) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 7453151213295266594824) (lf 102816351084699) (lf 102816351084699)) (lf 14832738461) (lf 3162439))) (node (node (node (lf 1597603) (lf 136348502523976) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 8265096213702441074752) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026932878448541828) (lf 8191246162823429537812) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 130857387475110)) (node (node (lf 385041) (lf 8264979098121896673304) (lf 385041) (lf 385041)) (node (lf 97318390292621) (lf 9371927890719907987540) (lf 97318390292621) (lf 97318390292621)) (node (lf 5302214727) (lf 936857586492899398) (lf 5302214727) (lf 5302214727)) (lf 974899)) (node (node (lf 117108257235077) (lf 9150539909450900865052) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550824083) (lf 134700107366420) (lf 12550824083) (lf 12550824083)) (lf 14295802005) (lf 3178761)) (node (node (lf 15944663597068) (lf 8043735278220454035508) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691405487) (lf 101164197412872) (lf 106115691405487) (lf 106115691405487)) (lf 140202833862815) (lf 3309929))) (node (node (node (lf 13221568645) (lf 1035947767908483083) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 981896874993221704) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 7231862351899992031258) (lf 57729796874311) (lf 57729796874311)) (lf 16040878251)) (node (node (lf 1187857) (lf 1143997876692123672) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 9150593986731289870426) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 909834883848290372) (lf 1712209) (lf 1712209)) (lf 8523817079)) (node (node (lf 1252017190627065862) (lf 8043618180232095678508) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12819308695) (lf 1103478677137915946) (lf 12819308695) (lf 12819308695)) (lf 16711950549) (lf 3277077)) (node (node (lf 6375596055) (lf 9371954894725486215220) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 5534689831825006821388) (lf 1581121) (lf 1581121)) (lf 17248821471) (lf 864776894657298443))) (node (node (node (lf 1122313) (lf 1080990363466727526) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 1035947767908483144) (lf 11879637129) (lf 11879637129)) (node (lf 13893198019) (lf 828755800930730020) (lf 13893198019) (lf 13893198019)) (lf 16175194319)) (node (node (lf 14027202705) (lf 9150593950447406153752) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446957) (lf 9371981942711529554020) (lf 62126769446957) (lf 62126769446957)) (lf 132505178595533) (lf 69826908110942)) (node (node (lf 12416393367) (lf 9150503889449974857772) (lf 12416393367) (lf 12416393367)) (node (lf 1515673) (lf 1103496271069052996) (lf 1515673) (lf 1515673)) (lf 122610245001371) (lf 3309863)) (node (node (lf 12953297049) (lf 1026922976333332538) (lf 12953297049) (lf 12953297049)) (node (lf 5033746499) (lf 6125012663782550487052) (lf 5033746499) (lf 5033746499)) (lf 15504023779) (lf 1116987273641295883)))) (node (node (node (node (lf 286739) (lf 1008911876090232843) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 9150666026733141884986) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 936825695286984716) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892455)) (node (node (lf 112710479126669) (lf 7084360455804573614104) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550791339) (lf 8265123241897275113548) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301325) (lf 792726999885283370) (lf 121510062301325) (lf 121510062301325)) (lf 62129386946608)) (node (node (lf 46732801155093) (lf 954848888547246108) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466419) (lf 1103512759717183496) (lf 1466419) (lf 1466419)) (lf 1728659) (lf 17248952545)) (node (node (lf 120409073885339) (lf 8265006135112823734324) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816283967642) (lf 828744803935240200) (lf 102816283967642) (lf 102816283967642)) (lf 69825498701855) (lf 3293511))) (node (node (node (lf 1409359877) (lf 1035940071326973963) (lf 1409359877) (lf 1409359877)) (node (lf 15369281699) (lf 8265123235300205346880) (lf 15369281699) (lf 15369281699)) (node (lf 12027628456416746422278) (lf 936830093333495828) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 57731273498697)) (node (node (lf 81605370723245044590002182) (lf 9150422813661565763608) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768634470564) (lf 9150593983432754987092) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449731143) (lf 936859785516154954) (lf 7449731143) (lf 7449731143)) (lf 64877763379250)) (node (node (lf 117110136283269) (lf 8855419025868775440412) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140413874196) (lf 1103475378200330276) (lf 29140413874196) (lf 29140413874196)) (lf 1826967) (lf 3293449)) (node (node (lf 14832345243) (lf 9150539922645040398388) (lf 14832345243) (lf 14832345243)) (node (lf 12953575583) (lf 855758702970912776) (lf 12953575583) (lf 12953575583)) (lf 140202699612319) (lf 3342703))) (node (node (node (lf 11074183301) (lf 1144034160575987723) (lf 11074183301) (lf 11074183301)) (node (lf 1324083581831888902) (lf 1080976068271767624) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 44535120437257) (lf 7674611231267590848538) (lf 44535120437257) (lf 44535120437257)) (lf 15973761194)) (node (node (lf 3288473609) (lf 9150503878454858579992) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 9371972930014716657754) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192783) (lf 1071964470836527172) (lf 62128917192783) (lf 62128917192783)) (lf 8121139304)) (node (node (lf 10671546515) (lf 9150449846254446313516) (lf 10671546515) (lf 10671546515)) (node (lf 12819161239) (lf 134701986414640) (lf 12819161239) (lf 12819161239)) (lf 136354475966616) (lf 3277079)) (node (node (lf 1564831) (lf 8855473082258443518004) (lf 1564831) (lf 1564831)) (node (lf 532528) (lf 6272559594774731063308) (lf 532528) (lf 532528)) (lf 17248821471) (lf 981870486713761803))) (node (node (node (lf 9740205143286557491204) (lf 1117019159478976523) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 1026943867054456904) (lf 12416491657) (lf 12416491657)) (node (lf 1679437) (lf 101166076461092) (lf 1679437) (lf 1679437)) (lf 140203907735759)) (node (node (lf 1812127763) (lf 8855473066865280729112) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 9150666050922397696102) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 132505178579089) (lf 141304358887647)) (node (node (lf 10268876937) (lf 8265123224305089069100) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 134703462809670) (lf 12416622745) (lf 12416622745)) (lf 999920078253801626) (lf 3244331)) (node (node (lf 15101075613) (lf 1144016568389795898) (lf 15101075613) (lf 15101075613)) (node (lf 15235326147) (lf 7305604284502109274124) (lf 15235326147) (lf 15235326147)) (lf 1892579) (lf 98965106786356)))) (node (node (node (node (lf 1106053) (lf 1144019866924613643) (lf 1106053) (lf 1106053)) (node (lf 11476983971) (lf 1026926274868215872) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 747678908983590932) (lf 125907840311491) (lf 125907840311491)) (lf 61029808136231)) (node (node (lf 112711552835717) (lf 8264952076524132401176) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 9150611993433217990732) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989769868) (lf 7674737344151785357360) (lf 990906280989769868) (lf 990906280989769868)) (lf 141303419117745)) (node (node (lf 83418980732527781374738436) (lf 1035913683047874588) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482931) (lf 1103478675124649996) (lf 1482931) (lf 1482931)) (lf 5704925252) (lf 3187075)) (node (node (lf 981871590655615122) (lf 981883680853655604) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738356244511) (lf 7305604282303086018568) (lf 35738356244511) (lf 35738356244511)) (lf 12913288357382577569822) (lf 3244363))) (node (node (node (lf 2483134469) (lf 1026937269984591883) (lf 2483134469) (lf 2483134469)) (node (lf 12148121765) (lf 9150566950839874437184) (lf 12148121765) (lf 12148121765)) (node (lf 12027736546106338197510) (lf 882806692101259286) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66528037642341)) (node (node (lf 1695889) (lf 918817891968155672) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 9150611997831264501844) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 7674728344649111994430) (lf 14966989007) (lf 14966989007)) (lf 1859795)) (node (node (lf 7822230218758660702340) (lf 8855473069064303984668) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319140) (lf 134701181108260) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14966907031) (lf 3244301)) (node (node (lf 14832345237) (lf 8486484157588052852788) (lf 14832345237) (lf 14832345237)) (node (lf 12819325103) (lf 882780300735184904) (lf 12819325103) (lf 12819325103)) (lf 1843297) (lf 83571943604235))) (node (node (node (lf 73735) (lf 1035951066443415563) (lf 73735) (lf 73735)) (node (lf 1368227) (lf 1008922871206674504) (lf 1368227) (lf 1368227)) (node (lf 99739700883462732043010058) (lf 936849887898239002) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1957999)) (node (node (lf 1187981) (lf 9150539907251877609496) (lf 1187981) (lf 1187981)) (node (lf 12819226795) (lf 9150666044325327929434) (lf 12819226795) (lf 12819226795)) (node (lf 53331750395921) (lf 936859780147445834) (lf 53331750395921) (lf 53331750395921)) (lf 17249018041)) (node (node (lf 13745439023113) (lf 1026915279751938092) (lf 13745439023113) (lf 13745439023113)) (node (lf 104465954029718) (lf 134703731900490) (lf 104465954029718) (lf 104465954029718)) (lf 51683154083866) (lf 3277083)) (node (node (lf 14966579355) (lf 9372062981116543303732) (lf 14966579355) (lf 14966579355)) (node (lf 17248559295) (lf 7231790286609372577804) (lf 17248559295) (lf 17248559295)) (lf 17248821457) (lf 1080949679992307723))) (node (node (node (lf 106507) (lf 1144046255204073483) (lf 106507) (lf 106507)) (node (lf 96768164659336) (lf 1035953265466703944) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388872717) (lf 882806693175001126) (lf 44535388872717) (lf 44535388872717)) (lf 16040911023)) (node (node (lf 14161191059) (lf 9150359765465805717532) (lf 14161191059) (lf 14161191059)) (node (lf 12953460911) (lf 1103463281693196296) (lf 12953460911) (lf 12953460911)) (lf 1080978823360118928) (lf 140754603065566)) (node (node (lf 1515673) (lf 9150566939844758159404) (lf 1515673) (lf 1515673)) (node (lf 1531963) (lf 134705073422430) (lf 1531963) (lf 1531963)) (lf 14832853205) (lf 3309873)) (node (node (lf 15101075601) (lf 9150539925943575281722) (lf 15101075601) (lf 15101075601)) (node (lf 14161633475) (lf 738667311682322444) (lf 14161633475) (lf 14161633475)) (lf 1859747) (lf 1116991671687872519))))) (node (node (node (node (node (lf 155653) (lf 954865381221548043) (lf 155653) (lf 155653)) (node (lf 1008911880251703440) (lf 8412724206189379584058) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 55530505150531) (lf 828759097855049740) (lf 55530505150531) (lf 55530505150531)) (lf 55531914428452)) (node (node (lf 42334217805837) (lf 9150287705672744402968) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994466657705893576714) (lf 1117019159478976584) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082885) (lf 101166210678822) (lf 114912724082885) (lf 114912724082885)) (lf 62129856913489)) (node (node (lf 14161240211) (lf 9150395794262824747036) (lf 14161240211) (lf 14161240211)) (node (lf 106114751766673) (lf 134702523547656) (lf 106114751766673) (lf 106114751766673)) (lf 6107603027) (lf 17249067257)) (node (node (lf 85232590957988797898440714) (lf 9372062976718496792620) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 32438948806682) (lf 828743704423596040) (lf 32438948806682) (lf 32438948806682)) (lf 15101304989) (lf 3350935))) (node (node (node (lf 1597575) (lf 126452897726536) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 8043699256020504772672) (lf 55528894275619) (lf 55528894275619)) (node (lf 125908377182341) (lf 882786897804951572) (lf 125908377182341) (lf 125908377182341)) (lf 130857387704518)) (node (node (lf 918828892453732493) (lf 7084387477402337886232) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26391299309580) (lf 8486484175180238897236) (lf 26391299309580) (lf 26391299309580)) (node (lf 5436465223) (lf 909834889216999492) (lf 5436465223) (lf 5436465223)) (lf 140753663295664)) (node (node (lf 117108525670547) (lf 8043735265026314502172) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466531) (lf 1103478675661520916) (lf 1466531) (lf 1466531)) (lf 14295916693) (lf 3260675)) (node (node (lf 15944730714125) (lf 1116991671688036404) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732696719620923834398) (lf 891813890416492552) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 17114603743) (lf 3277151))) (node (node (node (lf 9463472261) (lf 1008926169741606923) (lf 9463472261) (lf 9463472261)) (node (lf 15369281669) (lf 9150666030031676768320) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453701) (lf 7674737329858134196246) (lf 44535120453701) (lf 44535120453701)) (lf 13282160193960349040712)) (node (node (lf 1695903) (lf 1035911484024619032) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 8412724223781565628506) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 7674737355146901635140) (lf 14966972615) (lf 14966972615)) (lf 2007269)) (node (node (lf 10256524826167014998022) (lf 7527082324569524437036) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416606375) (lf 1103496269055787046) (lf 12416606375) (lf 12416606375)) (lf 2040033) (lf 3293455)) (node (node (lf 4228112411) (lf 8486511179185817124916) (lf 4228112411) (lf 4228112411)) (node (lf 17114325167) (lf 8191291192222633558024) (lf 17114325167) (lf 17114325167)) (lf 15101321437) (lf 1116976278524854283))) (node (node (node (lf 1237127) (lf 1144037459110920203) (lf 1237127) (lf 1237127)) (node (lf 12416508069) (lf 1144030862041055304) (lf 12416508069) (lf 12416508069)) (node (lf 120410282221763) (lf 936833391868379162) (lf 120410282221763) (lf 120410282221763)) (lf 110621361578709332299202606)) (node (node (lf 14026940553) (lf 9150566928849641881624) (lf 14026940553) (lf 14026940553)) (node (lf 1450033) (lf 9150666047623862812768) (lf 1450033) (lf 1450033)) (lf 101553901283135817486237712) (lf 17181868252)) (node (node (lf 12416393367) (lf 8412634126500250615852) (lf 12416393367) (lf 12416393367)) (node (lf 16711622837) (lf 1103490773108179006) (lf 16711622837) (lf 16711622837)) (lf 121510733373595) (lf 3211559)) (node (node (lf 15100797085) (lf 954865381221662778) (lf 15100797085) (lf 15100797085)) (node (lf 1597507) (lf 666609717644263436) (lf 1597507) (lf 1597507)) (lf 6913040483) (lf 94562832187399)))) (node (node (node (node (lf 155659) (lf 1116994970222805003) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 8855473085556978401338) (lf 2885984291) (lf 2885984291)) (node (lf 55531042054213) (lf 909828289194442764) (lf 55531042054213) (lf 55531042054213)) (lf 134155788370084)) (node (node (lf 95117487743109) (lf 8043555118842196099096) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234467) (lf 1144050653250650184) (lf 11611234467) (lf 11611234467)) (node (lf 121509793849485) (lf 891803992664358950) (lf 121509793849485) (lf 121509793849485)) (lf 62129789796432)) (node (node (lf 46732801122323) (lf 864776895194464284) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174817457) (lf 1103492968507588616) (lf 16174817457) (lf 16174817457)) (lf 14295916691) (lf 17249018097)) (node (node (lf 120407194837147) (lf 9150422829054728552500) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155454634) (lf 7674512142180183867400) (lf 104466155454634) (lf 104466155454634)) (lf 8265136760400524181660) (lf 3211591))) (node (node (node (lf 873787397950718084) (lf 139647037456456) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348927598900822020) (lf 8855392024062220468288) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1026937276495052932) (lf 891794097059708948) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1071983720075411622)) (node (node (lf 647185) (lf 8412553050711841521688) (lf 647185) (lf 647185)) (node (lf 95119232770189) (lf 8412724220483030745172) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 999907981276201030) (lf 6375989323) (lf 6375989323)) (lf 811091)) (node (node (lf 99516339626117) (lf 9371900838335818137628) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 134702523662358) (lf 1482805) (lf 1482805)) (lf 9003002017000365523092) (lf 3211529)) (node (node (lf 1946320908) (lf 8265096207105371308084) (lf 1946320908) (lf 1946320908)) (node (lf 106115691405471) (lf 7231979435594699227144) (lf 106115691405471) (lf 106115691405471)) (lf 14967070927) (lf 3342697))) (node (node (node (lf 10000375941) (lf 1080983764853276683) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 1008918473160097864) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 828753601236353050) (lf 44535120453641) (lf 44535120453641)) (lf 16040681643)) (node (node (lf 1140957193) (lf 8043699234030272217112) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 9371954915616207143002) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412365) (lf 8191291225207982391364) (lf 53331750412365) (lf 53331750412365)) (lf 8121147495)) (node (node (lf 10268893331) (lf 9150422824656682041388) (lf 10268893331) (lf 10268893331)) (node (lf 12416508055) (lf 134701583761450) (lf 12416508055) (lf 12416508055)) (lf 15101239449) (lf 3162391)) (node (node (lf 6375858207) (lf 8486529193584326639668) (lf 6375858207) (lf 6375858207)) (node (lf 4362584112) (lf 5682263784414951669772) (lf 4362584112) (lf 4362584112)) (lf 1843423) (lf 85766739034123))) (node (node (node (lf 9739988966106397196292) (lf 1080990361923141643) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 1080983764853276744) (lf 12416508041) (lf 12416508041)) (node (lf 14698537163) (lf 765702103586127908) (lf 14698537163) (lf 14698537163)) (lf 16175194287)) (node (node (lf 1204243) (lf 8486529178191163850776) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 9150666049822886068324) (lf 62126769446929) (lf 62126769446929)) (lf 132506252353743) (lf 69826908110910)) (node (node (lf 10268876937) (lf 9371864818334892130348) (lf 10268876937) (lf 10268876937)) (node (lf 2039993) (lf 134703328591940) (lf 2039993) (lf 2039993)) (lf 120410684874907) (lf 3326247)) (node (node (lf 15100780697) (lf 1035930175722291258) (lf 15100780697) (lf 15100780697)) (node (lf 13356277955) (lf 6272586616372495335436) (lf 13356277955) (lf 13356277955)) (lf 1876195) (lf 1144008871808172043)))) (node (node (node (node (lf 548883) (lf 1035933474257109003) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 9372062984415078187066) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 7305586274501646270484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 61029942616135)) (node (node (lf 112711552868493) (lf 810731500642664472) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550758563) (lf 9150566957436944203852) (lf 12550758563) (lf 12550758563)) (node (lf 121509793800333) (lf 101166479114282) (lf 121509793800333) (lf 121509793800333)) (lf 141303419363537)) (node (node (lf 29139004465157) (lf 981870486714122268) (lf 29139004465157) (lf 29139004465157)) (node (lf 3959857203) (lf 1103463281961631756) (lf 3959857203) (lf 3959857203)) (lf 14698569923) (lf 17248952513)) (node (node (lf 120409073901723) (lf 9150449850652492824628) (lf 120409073901723) (lf 120409073901723)) (node (lf 855786745484361882) (lf 7305586267904576503816) (lf 855786745484361882) (lf 855786745484361882)) (lf 69825364451407) (lf 3342663))) (node (node (node (lf 2483101701) (lf 1117004865827602443) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499043) (lf 8412697187890150195264) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217785703672605851654) (lf 999880488116797460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66528037642343)) (node (node (lf 1187975) (lf 9371783742546483036184) (lf 1187975) (lf 1187975)) (node (lf 96768634470540) (lf 9371954912317672259668) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449862223) (lf 111063023288394) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 6641530511650192507012) (lf 9150566931048665137180) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3557064724) (lf 1103478676735262756) (lf 3557064724) (lf 3557064724)) (lf 1630359) (lf 3326217)) (node (node (lf 86322065875085) (lf 9371900851529957670964) (lf 86322065875085) (lf 86322065875085)) (node (lf 17114341567) (lf 7305793433487435923464) (lf 17114341567) (lf 17114341567)) (lf 17114587343) (lf 3252619))) (node (node (node (lf 13221666949) (lf 1026943869403299936) (lf 13221666949) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 1117004865827602504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57729259970569) (lf 7674638252865355120666) (lf 57729259970569) (lf 57729259970569)) (lf 15973564586)) (node (node (lf 5435957257) (lf 8043735262827291246616) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 8855473103149164445786) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395977) (lf 8191291226307494019142) (lf 53331750395977) (lf 53331750395977)) (lf 8121139304)) (node (node (lf 1237139) (lf 918828887084433452) (lf 1237139) (lf 1237139)) (node (lf 104465954128038) (lf 134702926594110) (lf 104465954128038) (lf 104465954128038)) (lf 1794139) (lf 3293463)) (node (node (lf 1826975) (lf 9150620987438333214772) (lf 1826975) (lf 1826975)) (node (lf 12953575609) (lf 6493920523659648335884) (lf 12953575609) (lf 12953575609)) (lf 15101305041) (lf 1008892084880637963))) (node (node (node (lf 9740205143287027277830) (lf 1144040757645852683) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12416589961) (lf 1035951066443415624) (lf 12416589961) (lf 12416589961)) (node (lf 44535388921925) (lf 828755801064947750) (lf 44535388921925) (lf 44535388921925)) (lf 140203907735727)) (node (node (lf 10134659219) (lf 9150620972045170425880) (lf 10134659219) (lf 10134659219)) (node (lf 11879702701) (lf 9372063008604333998182) (lf 11879702701) (lf 11879702701)) (lf 132506252353681) (lf 141304358887615)) (node (node (lf 12416393365) (lf 8412697176895033917484) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 1103512763877933126) (lf 16711622837) (lf 16711622837)) (lf 990912328639266970) (lf 3178801)) (node (node (lf 12953264273) (lf 9150503897146556252218) (lf 12953264273) (lf 12953264273)) (node (lf 13624729795) (lf 7453178237092054122508) (lf 13624729795) (lf 13624729795)) (lf 15504007363) (lf 954862082686615563)))) (node (node (node (node (lf 1204357) (lf 116557292929096) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1035933474257174592) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 7305703368091958116372) (lf 125908377182403) (lf 125908377182403)) (lf 4353927054535982596166)) (node (node (lf 112711552966797) (lf 8412526029114077249560) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 9150621000632472748108) (lf 26941055131661) (lf 26941055131661)) (node (lf 990904631520952460) (lf 891809490222497840) (lf 990904631520952460) (lf 990904631520952460)) (lf 140753663541456)) (node (node (lf 86321931657363) (lf 1080949679992668188) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550840499) (lf 134702523580428) (lf 12550840499) (lf 12550840499)) (lf 5704925204) (lf 3195139)) (node (node (lf 981886983952629915) (lf 1008905279020531764) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 69823350956091) (lf 828753600028393480) (lf 69823350956091) (lf 69823350956091)) (lf 15101321435) (lf 3260747))) (node (node (node (lf 4630618117) (lf 1035944469373550603) (lf 4630618117) (lf 4630618117)) (node (lf 11611185285) (lf 9371927879724791709760) (lf 11611185285) (lf 11611185285)) (node (lf 13893165251) (lf 891813891356016662) (lf 13893165251) (lf 13893165251)) (lf 62129454227529)) (node (node (lf 1302663) (lf 954846689523990552) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 8855473099850629562452) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 882809987549134910) (lf 16040730831) (lf 16040730831)) (lf 1859763)) (node (node (lf 7822230220957683957892) (lf 9150620974244193681436) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098979476296319124) (lf 1103512761596231716) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 122059885166742) (lf 3162383)) (node (node (lf 14832345229) (lf 8855419039062914973748) (lf 14832345229) (lf 14832345229)) (node (lf 12819325087) (lf 7453376393276635529224) (lf 12819325087) (lf 12819325087)) (lf 6510329936) (lf 83571943997464))) (node (node (node (lf 188423) (lf 1080987064931844192) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 1026937269984591944) (lf 15503515811) (lf 15503515811)) (node (lf 12175202411205714526218) (lf 101165405372442) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 69826572574823)) (node (node (lf 11879456909) (lf 9371900836136794882072) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 9372026973210245202010) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 999913473465630800) (lf 62128917192777) (lf 62128917192777)) (lf 140754200461496)) (node (node (lf 1677901844) (lf 1035922479140896812) (lf 1677901844) (lf 1677901844)) (node (lf 104465551376534) (lf 134704134553680) (lf 104465551376534) (lf 104465551376534)) (lf 51683154018330) (lf 3293467)) (node (node (lf 14966579351) (lf 864793387868880954) (lf 14966579351) (lf 14966579351)) (node (lf 12953526449) (lf 7305577262904345001996) (lf 12953526449) (lf 12953526449)) (lf 1843409) (lf 1116978477548142603))) (node (node (node (lf 221195) (lf 1144050653250650123) (lf 221195) (lf 221195)) (node (lf 101166211170440) (lf 1080989262411497544) (lf 101166211170440) (lf 101166211170440)) (node (lf 43985633099844) (lf 891813892429758502) (lf 43985633099844) (lf 43985633099844)) (lf 17114718415)) (node (node (lf 10403111059) (lf 810733699665920028) (lf 10403111059) (lf 10403111059)) (node (lf 16174686383) (lf 1103464381204840456) (lf 16174686383) (lf 16174686383)) (lf 8855446076609906966672) (lf 140754603065534)) (node (node (lf 1269787) (lf 9150593961442522431532) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 134706147213416) (lf 34638576050203) (lf 34638576050203)) (lf 14832853197) (lf 3244351)) (node (node (lf 864778000343957648) (lf 8412697184591615311930) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 15235375299) (lf 828753600296828940) (lf 15235375299) (lf 15235375299)) (lf 1876069) (lf 1116991671687872523))))) (node (node (node (node (node (lf 286725) (lf 981886979388424203) (lf 286725) (lf 286725)) (node (lf 1008911880117485712) (lf 8855446063959214129210) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 55531042021443) (lf 792710507210866700) (lf 55531042021443) (lf 55531042021443)) (lf 57181383196708)) (node (node (lf 80999653353768227677749252) (lf 9371648634557661675544) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994520702000933650442) (lf 1144040757645852744) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121510062301387) (lf 1071957877524906022) (lf 121510062301387) (lf 121510062301387)) (lf 62129856913457)) (node (node (lf 7748434236364146507923) (lf 9371756723147742019612) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132504104607917) (lf 1103486371437723656) (lf 132504104607917) (lf 132504104607917)) (lf 1745107) (lf 17249067249)) (node (node (lf 85232590957989897410068490) (lf 837768491569725492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 7231790284410349322248) (lf 105015911276699) (lf 105015911276699)) (lf 14832804045) (lf 3195205))) (node (node (node (lf 1335443) (lf 131950455947336) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 9150503900445091135552) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276964839618) (lf 7453376399873705295892) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 130857387704486)) (node (node (lf 918828892453707908) (lf 837753098406936600) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 24741830492172) (lf 8855419056655101018196) (lf 24741830492172) (lf 24741830492172)) (node (lf 6376005711) (lf 936856486981271620) (lf 6376005711) (lf 6376005711)) (lf 974947)) (node (node (lf 117110136283283) (lf 8412670146501176623132) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466515) (lf 134702523645972) (lf 1466515) (lf 1466515)) (lf 14832804037) (lf 3285391)) (node (node (lf 1946370068) (lf 1144013269854912564) (lf 1946370068) (lf 1946370068)) (node (lf 11732696719070832476190) (lf 936849886690279432) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 15101321375) (lf 3318163))) (node (node (node (lf 10000343173) (lf 1026940568519524363) (lf 10000343173) (lf 10000343173)) (node (lf 99517413499013) (lf 9372062987713613070400) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 891795196571336726) (lf 57729259987013) (lf 57729259987013)) (lf 13282196226605860044872)) (node (node (lf 1695919) (lf 1080947480969412632) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 8486511200076538052698) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 8191246189211708604484) (lf 16040714439) (lf 16040714439)) (lf 2007253)) (node (node (lf 1252013892092182534) (lf 8264952087519248678956) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 12416606359) (lf 134701315325990) (lf 12416606359) (lf 12416606359)) (lf 1843353) (lf 3326223)) (node (node (lf 6375596059) (lf 8855446060660679245876) (lf 6375596059) (lf 6375596059)) (node (lf 17114325151) (lf 936823496263729160) (lf 17114325151) (lf 17114325151)) (lf 123710025212113) (lf 774704900767711243))) (node (node (node (lf 1368199) (lf 1035953267681312868) (lf 1368199) (lf 1368199)) (node (lf 11208532105) (lf 1008926169741606984) (lf 11208532105) (lf 11208532105)) (node (lf 13758980291) (lf 8781587012478017601562) (lf 13758980291) (lf 13758980291)) (lf 16175194343)) (node (node (lf 1450129) (lf 9371927857734559154200) (lf 1450129) (lf 1450129)) (node (lf 62126769446959) (lf 8855473108646722584676) (lf 62126769446959) (lf 62126769446959)) (lf 101553901350691461298454544) (lf 2089087)) (node (node (lf 1253527) (lf 8486421102795223040044) (lf 1253527) (lf 1253527)) (node (lf 1581241) (lf 134702925938750) (lf 1581241) (lf 1581241)) (lf 122610245066955) (lf 3227943)) (node (node (lf 15101075615) (lf 981886979388538938) (lf 15101075615) (lf 15101075615)) (node (lf 4765294659) (lf 8781316788803793485836) (lf 4765294659) (lf 4765294659)) (lf 6778806339) (lf 918828891043889196)))) (node (node (node (node (lf 286731) (lf 1144016568389681163) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 9150620990736868098106) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 936849886958714892) (lf 55531042086981) (lf 55531042086981)) (lf 1099004218327990436)) (node (node (lf 112709673787525) (lf 9150359763266782461976) (lf 112709673787525) (lf 112709673787525)) (node (lf 12550774955) (lf 8855392030659290234956) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301381) (lf 936839988938145830) (lf 121510062301381) (lf 121510062301381)) (lf 62129789796400)) (node (node (lf 29139004497941) (lf 8043645193033766928412) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174686353) (lf 1103496267042521096) (lf 16174686353) (lf 16174686353)) (lf 1794259) (lf 17249018081)) (node (node (lf 102814874558611) (lf 864790089333997620) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454618) (lf 8191020976244990836744) (lf 104466155454618) (lf 104466155454618)) (lf 1826911) (lf 3227975))) (node (node (node (lf 1089541) (lf 981896874993221643) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 9150539929242110165056) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 7674755343157132083220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129454243941)) (node (node (lf 647199) (lf 8486340027006813945880) (lf 647199) (lf 647199)) (node (lf 97318390243469) (lf 8486511196778003169364) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 108864000032838) (lf 7449731147) (lf 7449731147)) (lf 811059)) (node (node (lf 117108525670533) (lf 8265123215508996046876) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557179428) (lf 134700241584150) (lf 3557179428) (lf 3557179428)) (lf 1728663) (lf 3227913)) (node (node (lf 10537361557) (lf 8412670159695316156468) (lf 10537361557) (lf 10537361557)) (node (lf 140200686117051) (lf 7305766411889671651336) (lf 140200686117051) (lf 140200686117051)) (lf 17114587355) (lf 3285391))) (node (node (node (lf 11074117765) (lf 1117012562409111563) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1026932871938015304) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 828755800259641370) (lf 57729259986953) (lf 57729259986953)) (lf 15235375275)) (node (node (lf 3288473613) (lf 8265060162915189489688) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 8855464095949909688410) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 936856481612562500) (lf 53331750412361) (lf 53331750412361)) (lf 8523800679)) (node (node (lf 10268893331) (lf 864785691287486508) (lf 10268893331) (lf 10268893331)) (node (lf 12819259543) (lf 134702523875376) (lf 12819259543) (lf 12819259543)) (lf 16711852185) (lf 3211543)) (node (node (lf 1302683) (lf 8855464075059188760628) (lf 1302683) (lf 1302683)) (node (lf 532542) (lf 6051198665889813790732) (lf 532542) (lf 532542)) (lf 141302345490641) (lf 918820090991050763))) (node (node (node (lf 79791760533807327459983364) (lf 1117019159478976519) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589989) (lf 1117012562409111624) (lf 12416589989) (lf 12416589989)) (node (lf 14698504387) (lf 828759099465662500) (lf 14698504387) (lf 14698504387)) (lf 140203907735783)) (node (node (lf 1543675923) (lf 8855464059666025971736) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 9372026978707803340900) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 132506252353741) (lf 69826907979838)) (node (node (lf 12416393365) (lf 8265096202707324796972) (lf 12416393365) (lf 12416393365)) (node (lf 16711622809) (lf 1103496271203270726) (lf 16711622809) (lf 16711622809)) (lf 999920078253867210) (lf 3162411)) (node (node (lf 12953297041) (lf 1080966172667084858) (lf 12953297041) (lf 12953297041)) (node (lf 13624713411) (lf 828747003226963980) (lf 13624713411) (lf 13624713411)) (lf 15369789635) (lf 837768490630152203)))) (node (node (node (node (lf 548899) (lf 1080969471201902603) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 954868679756546112) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 828753600833699860) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 61029942616103)) (node (node (lf 95118293049477) (lf 7527082313574408159256) (lf 95118293049477) (lf 95118293049477)) (node (lf 837765199746654370) (lf 9150593979034708475980) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 990906280989769924) (lf 101166881767472) (lf 990906280989769924) (lf 990906280989769924)) (lf 141303419363505)) (node (node (lf 46732801187861) (lf 1008892084880998428) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187619) (lf 1103472078054785036) (lf 3557187619) (lf 3557187619)) (lf 14698569875) (lf 17248821441)) (node (node (lf 120409073868947) (lf 918833285130944564) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 675614717875765256) (lf 1564735) (lf 1564735)) (lf 12913153249393756454942) (lf 3162443))) (node (node (node (lf 4630585349) (lf 1144026463994478603) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 8486484164185122619456) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736542807803314182) (lf 1071938082557460500) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 62129454243913)) (node (node (lf 1302673) (lf 864774696171208728) (lf 1302673) (lf 1302673)) (node (lf 95119165653132) (lf 8486529211176512684116) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448523) (lf 114361558171728) (lf 14027448523) (lf 14027448523)) (lf 2007251)) (node (node (lf 7822122132367603810436) (lf 9150593952646429409308) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 99517816152213) (lf 134702523777060) (lf 99517816152213) (lf 99517816152213)) (lf 14967005383) (lf 3178765)) (node (node (lf 121506572230797) (lf 8265123228703135580212) (lf 121506572230797) (lf 121506572230797)) (node (lf 140200686117039) (lf 7674728314962298044424) (lf 140200686117039) (lf 140200686117039)) (lf 17114587295) (lf 3187075))) (node (node (node (lf 13221798021) (lf 1026943867054456843) (lf 13221798021) (lf 13221798021)) (node (lf 1324114368157466630) (lf 1144026463994478664) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 57729796874249) (lf 891813891624452122) (lf 57729796874249) (lf 57729796874249)) (lf 15168258218)) (node (node (lf 5436219409) (lf 8412670144302153367576) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 9150621008329054142554) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 936857581124190278) (lf 62127843418185) (lf 62127843418185)) (lf 991350)) (node (node (lf 1302679) (lf 954857684640268332) (lf 1302679) (lf 1302679)) (node (lf 104465954128022) (lf 134703329247300) (lf 104465954128022) (lf 104465954128022)) (lf 52232909840411) (lf 3326231)) (node (node (lf 10671579287) (lf 9371981916323250487348) (lf 10671579287) (lf 10671579287)) (node (lf 12953575601) (lf 828743704692031500) (lf 12953575601) (lf 12953575601)) (lf 1843421) (lf 1026906483658555403))) (node (node (node (lf 10268778629) (lf 1117024657037197319) (lf 10268778629) (lf 10268778629)) (node (lf 828759099600830600) (lf 1080987063388209224) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 44535388921869) (lf 828759099599880230) (lf 44535388921869) (lf 44535388921869)) (lf 17114718439)) (node (node (lf 10403094675) (lf 9150666008041444212760) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 9372063014101892137072) (lf 106114751783085) (lf 106114751783085)) (lf 1080987069898670284) (lf 141304358756543)) (node (node (lf 12416393353) (lf 8486484153190006341676) (lf 12416393353) (lf 12416393353)) (node (lf 12953526425) (lf 134703731245130) (lf 12953526425) (lf 12953526425)) (lf 999919527894007962) (lf 3211569)) (node (node (lf 15100747921) (lf 8043735281518988918842) (lf 15100747921) (lf 15100747921)) (node (lf 14161600707) (lf 8781343810401557757964) (lf 14161600707) (lf 14161600707)) (lf 15504007331) (lf 981883680853491723)))) (node (node (node (node (lf 1335429) (lf 119855827861576) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 1080969471201968192) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 891813891221798932) (lf 125908377247941) (lf 125908377247941)) (lf 4353927054535982596134)) (node (node (lf 774704907479523460) (lf 8855247886883911794712) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 24741897609229) (lf 9150666036628746534988) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989720716) (lf 936845486496284720) (lf 990906280989720716) (lf 990906280989720716)) (lf 140753663541424)) (node (node (lf 99516071190675) (lf 1116978477548503068) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170915) (lf 1103490769752735756) (lf 12148170915) (lf 12148170915)) (lf 46734747664404) (lf 3219847)) (node (node (lf 981886983818403986) (lf 1026919677798449204) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 69823350956079) (lf 7305658325498614562824) (lf 69823350956079) (lf 69823350956079)) (lf 123710025195727) (lf 3178833))) (node (node (node (lf 2483200005) (lf 1117009263874179079) (lf 2483200005) (lf 2483200005)) (node (lf 15369347237) (lf 9150593972437638709312) (lf 15369347237) (lf 15369347237)) (node (lf 15503777987) (lf 936849887629803542) (lf 15503777987) (lf 15503777987)) (lf 66527500738633)) (node (node (lf 1433735) (lf 981868287690866712) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 9150621005030519259220) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 7674737351848366751806) (lf 13893198023) (lf 13893198023)) (lf 1728691)) (node (node (lf 7822230220957885309060) (lf 9150666010240467468316) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 134702523793446) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1843413) (lf 3211535)) (node (node (lf 990878240020267148) (lf 9150566944242804670516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325179) (lf 7674737322161552801800) (lf 17114325179) (lf 17114325179)) (lf 794718) (lf 1035911486239457304))) (node (node (node (lf 319495) (lf 1080987063388209163) (lf 319495) (lf 319495)) (node (lf 1433767) (lf 1035944469373550664) (lf 1433767) (lf 1433767)) (node (lf 12175256455500754599946) (lf 7674701303260138422298) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 62129856897071)) (node (node (lf 14026940557) (lf 8265123213309972791320) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 9372063002007264231514) (lf 12819226791) (lf 12819226791)) (lf 53331750363153) (lf 2105589)) (node (node (lf 1677885448) (lf 1116987273641525292) (lf 1677885448) (lf 1677885448)) (node (lf 12953526453) (lf 134705074077790) (lf 12953526453) (lf 12953526453)) (lf 50033282596890) (lf 3195173)) (node (node (lf 14966841503) (lf 8043645209526441345082) (lf 14966841503) (lf 14966841503)) (node (lf 17248559289) (lf 7453151215494289850380) (lf 17248559289) (lf 17248559289)) (lf 2105569) (lf 1144000075715018763))) (node (node (node (lf 352267) (lf 6862891440528599253016) (lf 352267) (lf 352267)) (node (lf 101166882275464) (lf 1117018059967332424) (lf 101166882275464) (lf 101166882275464)) (node (lf 43985633099788) (lf 909828290939273254) (lf 43985633099788) (lf 43985633099788)) (lf 17114718383)) (node (node (lf 12013723795) (lf 8043591149838238384156) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 1103472077786349576) (lf 12953460909) (lf 12953460909)) (lf 1080987069898670224) (lf 140754602934462)) (node (node (lf 50031738724379) (lf 9150611975841031946284) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820293674) (lf 5460866824533992112136) (lf 34088820293674) (lf 34088820293674)) (lf 14832853149) (lf 3277119)) (node (node (lf 1008893188419813520) (lf 8486484160886587736122) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 8338874188302428700867) (lf 828755799320117260) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 57731139018789) (lf 864793387331960843))))) (node (node (node (node (node (lf 548869) (lf 1035930175722176523) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 9150593969139103825978) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 882806691430170636) (lf 46734412161093) (lf 46734412161093)) (lf 125909316706469)) (node (node (lf 81000833945388945089052676) (lf 774702703623634968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745468587) (lf 1117024657037197384) (lf 11745468587) (lf 11745468587)) (node (lf 114912724082829) (lf 882796793409601574) (lf 114912724082829) (lf 114912724082829)) (lf 62129856716849)) (node (node (lf 1220629) (lf 7822257242551085383708) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 1103489669972656136) (lf 132503030833297) (lf 132503030833297)) (lf 14698586323) (lf 17249067233)) (node (node (lf 87421711769747) (lf 7822257255745224917044) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 7305577260705321746440) (lf 105015911211163) (lf 105015911211163)) (lf 14832803997) (lf 3227973))) (node (node (node (lf 1597587) (lf 136347495497735) (lf 1597587) (lf 1597587)) (node (lf 55528894275589) (lf 8043735284817523802176) (lf 55528894275589) (lf 55528894275589)) (node (lf 954875284410613892) (lf 7674737328758622568468) (lf 954875284410613892) (lf 954875284410613892)) (lf 127008761233574)) (node (node (lf 253969) (lf 7822257240352062128152) (lf 253969) (lf 253969)) (node (lf 97318390292645) (lf 9150566961834990714964) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 107764488405060) (lf 7449747535) (lf 7449747535)) (lf 974931)) (node (node (lf 99516071190661) (lf 8855392004271011168284) (lf 99516071190661) (lf 99516071190661)) (node (lf 12550824099) (lf 1103489670777962516) (lf 12550824099) (lf 12550824099)) (lf 14832803989) (lf 3318163)) (node (node (lf 1946370060) (lf 9150503893848021368884) (lf 1946370060) (lf 1946370060)) (node (lf 12953575611) (lf 999900281473581064) (lf 12953575611) (lf 12953575611)) (lf 140202833862863) (lf 3342687))) (node (node (node (lf 11074084997) (lf 1035947770123173978) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 954875276826345544) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 936831192845123606) (lf 40136939708425) (lf 40136939708425)) (lf 16040878283)) (node (node (lf 927837191354318982) (lf 1116976278525247512) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468971) (lf 8855446081551400173658) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 891820485338775620) (lf 16040845519) (lf 16040845519)) (lf 2007221)) (node (node (lf 1252017190694215686) (lf 9150395803058917769260) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 12819308711) (lf 1103512761730449446) (lf 12819308711) (lf 12819308711)) (lf 2039961) (lf 3195157)) (node (node (lf 4228112407) (lf 9150593965840568942644) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588751483038) (lf 999873891047030792) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 15101321425) (lf 837755296490422283))) (node (node (node (lf 1630343) (lf 1117018059967332363) (lf 1630343) (lf 1630343)) (node (lf 12416589991) (lf 1026940568519524424) (lf 12416589991) (lf 12416589991)) (node (lf 14698520779) (lf 828753601907441700) (lf 14698520779) (lf 14698520779)) (lf 17114734831)) (node (node (lf 1712273) (lf 8855446045267516456984) (lf 1712273) (lf 1712273)) (node (lf 35737416605713) (lf 9150621013826612281444) (lf 35737416605713) (lf 35737416605713)) (lf 123709085573325) (lf 69826438225983)) (node (node (lf 10268893321) (lf 8855355984270085161004) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 1103490773510832196) (lf 12953526425) (lf 12953526425)) (lf 122610245066907) (lf 3260711)) (node (node (lf 10537345169) (lf 1008908577555415098) (lf 10537345169) (lf 10537345169)) (node (lf 5033730115) (lf 6051225687487578062860) (lf 5033730115) (lf 5033730115)) (lf 6778806307) (lf 1035922479140667403)))) (node (node (node (node (lf 548875) (lf 981890277923356683) (lf 548875) (lf 548875)) (node (lf 3422871587) (lf 9371981919621785370682) (lf 3422871587) (lf 3422871587)) (node (lf 55531042021381) (lf 101164465848332) (lf 55531042021381) (lf 55531042021381)) (lf 134155788124324)) (node (node (lf 95118293082253) (lf 6862999526919656341528) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816082649251) (lf 9150539935839179931724) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 828759099868315690) (lf 114912724033677) (lf 114912724033677)) (lf 62129789599792)) (node (node (lf 46731190542357) (lf 9150449837458353291292) (lf 46731190542357) (lf 46731190542357)) (node (lf 8855301943827497320592) (lf 134699302060040) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1728707) (lf 17249018049)) (node (node (lf 120407060603027) (lf 8043645206227906461748) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155389082) (lf 666607518621007880) (lf 104466155389082) (lf 104466155389082)) (lf 69825498701915) (lf 3260743))) (node (node (node (lf 872488965) (lf 1008918473160097803) (lf 872488965) (lf 872488965)) (node (lf 12148056227) (lf 9371900858127027437632) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276964839556) (lf 909808495569223700) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 66527500755045)) (node (node (lf 647215) (lf 8855274908481676066840) (lf 647215) (lf 647215)) (node (lf 792728653582860428) (lf 8855446078252865290324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 1071965575314260038) (lf 6375989319) (lf 6375989319)) (lf 679987)) (node (node (lf 117110136348821) (lf 8486484144393913319452) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557179412) (lf 1103473179177041956) (lf 3557179412) (lf 3557179412)) (lf 1827015) (lf 3260681)) (node (node (lf 10537361549) (lf 8855392017465150701620) (lf 10537361549) (lf 10537361549)) (node (lf 12953575599) (lf 7674701293364533772296) (lf 12953575599) (lf 12953575599)) (lf 14967070879) (lf 3309935))) (node (node (node (lf 13221601413) (lf 1144034160575987719) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1035940071326974024) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 7453250302382673575962) (lf 57729796874309) (lf 57729796874309)) (lf 15973761226)) (node (node (lf 5435957261) (lf 8855355973274968883224) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 9150612001129799385178) (lf 11879702699) (lf 11879702699)) (node (lf 62127843434569) (lf 999906876395864132) (lf 62127843434569) (lf 62127843434569)) (lf 2039929)) (node (node (lf 1253527) (lf 8043645201829859950636) (lf 1253527) (lf 1253527)) (node (lf 12013854871) (lf 1103490772168654896) (lf 12013854871) (lf 12013854871)) (lf 16711950489) (lf 3227927)) (node (node (lf 1302679) (lf 9150611980239078457396) (lf 1302679) (lf 1302679)) (node (lf 4362584112) (lf 6124985642184786214924) (lf 4362584112) (lf 4362584112)) (lf 15101321425) (lf 954848888546885643))) (node (node (node (lf 9740205138888510980100) (lf 1117019160485757030) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 1144034160575987784) (lf 11879620745) (lf 11879620745)) (node (lf 981897982156300482) (lf 792723701350400036) (lf 981897982156300482) (lf 981897982156300482)) (lf 132507192058031)) (node (node (lf 1812111379) (lf 9150611964845915668504) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 9372063007504822370404) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 123709085556881) (lf 69826371108926)) (node (node (lf 1253525) (lf 9150539918246993887276) (lf 1253525) (lf 1253525)) (node (lf 12953526453) (lf 1103503967784779846) (lf 12953526453) (lf 12953526453)) (lf 999920078253867162) (lf 3195179)) (node (node (lf 15100780689) (lf 1116994970222919738) (lf 15100780689) (lf 15100780689)) (node (lf 14161584323) (lf 7010456379322219577356) (lf 14161584323) (lf 14161584323)) (lf 15369789603) (lf 864790088797028363)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116998268757737483) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 981890277923422272) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 7305658332095684329492) (lf 117111747289283) (lf 117111747289283)) (lf 57731273252903)) (node (node (lf 112710479093893) (lf 8043591147639215128600) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 8855464088253328293964) (lf 1417261) (lf 1417261)) (node (lf 936861435992506508) (lf 882802290967740464) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507191877809)) (node (node (lf 46732801122309) (lf 1026906483658915868) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187603) (lf 1103475376589717516) (lf 3557187603) (lf 3557187603)) (lf 1744981) (lf 9482770504547611443392)) (node (node (lf 837756402579759250) (lf 954862082686779444) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738356244527) (lf 828747002958528520) (lf 35738356244527) (lf 35738356244527)) (lf 12913288357932668928030) (lf 3195211))) (node (node (node (lf 1409392645) (lf 981901273039798283) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 8855419045659984740416) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736546106405347334) (lf 828753600967917590) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 66527500755017)) (node (node (lf 1433745) (lf 9150449835259330035736) (lf 1433745) (lf 1433745)) (node (lf 96768634421388) (lf 8855464092651374805076) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448519) (lf 130854232637544) (lf 14027448519) (lf 14027448519)) (lf 2007219)) (node (node (lf 7822230220957885309074) (lf 9150611967044938924060) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716973625493) (lf 1103490771363348516) (lf 101716973625493) (lf 101716973625493)) (lf 14161600663) (lf 3195149)) (node (node (lf 10537312397) (lf 8412697181293080428596) (lf 10537312397) (lf 10537312397)) (node (lf 140200686117023) (lf 8191237149027105013768) (lf 140200686117023) (lf 140200686117023)) (lf 9371954918371161129118) (lf 3219847))) (node (node (node (lf 1105927) (lf 1035951068658057312) (lf 1105927) (lf 1105927)) (node (lf 1324114368627269638) (lf 981901273039798344) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1663051) (lf 909828290133966874) (lf 1663051) (lf 1663051)) (lf 130857051963562)) (node (node (lf 9731940489) (lf 8855392002071987912728) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 9371981937213971415130) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192781) (lf 999907975907491910) (lf 62128917192781) (lf 62128917192781)) (lf 991336)) (node (node (lf 1253401) (lf 981879282807144492) (lf 1253401) (lf 1253401)) (node (lf 101167016493206) (lf 134703463465030) (lf 101167016493206) (lf 101167016493206)) (lf 51683154083914) (lf 3195163)) (node (node (lf 12819095707) (lf 9150666023434607001652) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744817) (lf 7010429357724455305228) (lf 141300197744817) (lf 141300197744817)) (lf 15101305041) (lf 1035913683047514123))) (node (node (node (lf 684626317392527492) (lf 1117024657037197323) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 101166882275492) (lf 1117015860944044104) (lf 101166882275492) (lf 101166882275492)) (node (lf 42336231399437) (lf 855785095410728998) (lf 42336231399437) (lf 42336231399437)) (lf 16040911055)) (node (node (lf 12013707411) (lf 9372062965723380514840) (lf 12013707411) (lf 12013707411)) (node (lf 132503030849709) (lf 1103458883646619656) (lf 132503030849709) (lf 132503030849709)) (lf 1008921229322190992) (lf 140203773386943)) (node (node (lf 1253513) (lf 8855419034664868462636) (lf 1253513) (lf 1253513)) (node (lf 16711688377) (lf 134704133898320) (lf 16711688377) (lf 16711688377)) (lf 15101305051) (lf 3244337)) (node (node (lf 15101075609) (lf 8265096210403906191418) (lf 15101075609) (lf 15101075609)) (node (lf 15235342531) (lf 828752500785184780) (lf 15235342531) (lf 15235342531)) (lf 1859779) (lf 1035926877187244043)))) (node (node (node (node (lf 1597573) (lf 123151745351687) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1116998268757803072) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 101165002719252) (lf 117111747289221) (lf 117111747289221)) (lf 127008828350631)) (node (node (lf 918820095555379332) (lf 9150395792063801491480) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 26941055082509) (lf 9372062994310682837068) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 104465953521726) (lf 1695823) (lf 1695823)) (lf 132507124760752)) (node (node (lf 117108257235091) (lf 1144000075715379228) (lf 117108257235091) (lf 117108257235091)) (node (lf 12148170899) (lf 134699570495500) (lf 12148170899) (lf 12148170899)) (lf 5704810516) (lf 3227907)) (node (node (lf 981886983952621714) (lf 1035926877187407924) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 69823350956063) (lf 7305703361494888349704) (lf 69823350956063) (lf 69823350956063)) (lf 140202833862875) (lf 3244369))) (node (node (node (lf 4630683653) (lf 1117009263874179083) (lf 4630683653) (lf 4630683653)) (node (lf 12148056197) (lf 9150611986836148224064) (lf 12148056197) (lf 12148056197)) (node (lf 15503843527) (lf 101165136936982) (lf 15503843527) (lf 15503843527)) (lf 66528037642313)) (node (node (lf 1695879) (lf 1008889885857742872) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 9150666041026793046100) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 891817186803892286) (lf 14966972619) (lf 14966972619)) (lf 134155586912434)) (node (node (lf 1237015) (lf 9372062967922403770396) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 1103490771497566246) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 2040021) (lf 3244303)) (node (node (lf 1302559) (lf 9371927873127721943092) (lf 1302559) (lf 1302559)) (node (lf 140200551866543) (lf 8191246156226359771144) (lf 140200551866543) (lf 140200551866543)) (lf 6510329936) (lf 1116976278524854279))) (node (node (node (lf 581639) (lf 1117015861950873696) (lf 581639) (lf 581639)) (node (lf 1892519) (lf 1080980466318344264) (lf 1892519) (lf 1892519)) (node (lf 120410416455883) (lf 882790196339834906) (lf 120410416455883) (lf 120410416455883)) (lf 13503521126143398363182)) (node (node (lf 1187977) (lf 8412697165899917639704) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 9150612004428334268512) (lf 16040452263) (lf 16040452263)) (lf 62127843385361) (lf 2105565)) (node (node (lf 10268893333) (lf 1144008871808401452) (lf 10268893333) (lf 10268893333)) (node (lf 1515701) (lf 16443179112) (lf 1515701) (lf 1515701)) (lf 122610379350219) (lf 3227941)) (node (node (lf 10671595673) (lf 9150449853951027707962) (lf 10671595673) (lf 10671595673)) (node (lf 17248559281) (lf 7674512144379207122956) (lf 17248559281) (lf 17248559281)) (lf 17248821457) (lf 810742494416699403))) (node (node (node (lf 614411) (lf 8412417942723020161048) (lf 614411) (lf 614411)) (node (lf 101166882259080) (lf 1144039658134208584) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336164282380) (lf 936849888703545382) (lf 42336164282380) (lf 42336164282380)) (lf 9372026984762097385646)) (node (node (lf 14161207443) (lf 8412526031313100505116) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1103473177297993736) (lf 11879686289) (lf 11879686289)) (lf 1080987069898653840) (lf 1153061708313116862)) (node (node (lf 85231410240267290920763402) (lf 9150620983040286703660) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34088820293658) (lf 7305541231908302716936) (lf 34088820293658) (lf 34088820293658)) (lf 15101305045) (lf 3309887)) (node (node (lf 1008911880251736216) (lf 8855419042361449857082) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1613893) (lf 7453250294686092181516) (lf 1613893) (lf 1613893)) (lf 57181383442500) (lf 102263641669690))))))
set_option maxRecDepth 524288 in
private def p30074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116603f8458810f01e404347ad89ae11ea142c07d0509117603f845c830701ec0c1471f8f661c7a3afc7b30ebd1eae3da8d808f2b1ed43ca47838f061ec23d4c7830f551e9e3c187a68f431e0c3d047a58f4a1eba3d1c7a50f511e163d687a28e371edc38d475d8f6e1e12391c7b70eb9005e39180168e3f1c7c00b471b8e36005a6efc05d1bbd35de078805b1aed34e63608d3899f3038c67c4e0d81ce342a305c6c30c150cf6363833c867f1b1c19f444180ce110203bc06100ed182636186088c1f1b0c307460d8d861832295c6c50a550cee363833a86831b1c1a043398d8e0ce236dc6c10db5348e3638d229c17012468a4e098e0e1b8a176c2ed0505381e2fb802a9c0b1c5c3714d9d81a23672701c5db09f938062ea8dff8bba1b8a6fec1d30b9607f26fdc5b71acf14342b9477f8cce1c1437f477b8f4a1dfa3b2c6df07c10e9616481c306f6359c1d287650f661dea6fcc1d91bdd37de0e780c68297052c082476f8ede0a1267ac04919e9094e02e825283b7076c1ad4df580c237d23a0c0431a2502c63a080b09beb151403b4d9980ba36626f9c0e91be312dc0634def81d2364e25c80c68113364c0444ded898a031a17cc2f9018d37ae17d80c68e931eb43a44de98d0e138a6f3c07d0e4137963c487289bc70da41a9409d81ba027239ec0b10f2e1cf26f0c3e908b9377e1618d669bbb1e2c3cbc7b70f2d376e16780c68e770164058873b0f6a1ca403780051ad10c1e18380c69ba703940fe478d809e027a39fc0b10e761cfc3da87b30e521e346e984309bb3019416880c69baf11442704dd589da1a8a6d2c1c300f636926e9c00700dd374602680a49b9f00bc0444d8d81a212a46c64dcd894201641f4844b0865372e06884af0c2e36323cec79d09c5372606d86a29b8f13c40634dc581ba0ada3a2c7450161370e37385989b831b9c1d24dbf81621cec3da872900dd36f6027809c9b771cb43cf4d8d889a01646c64d818e7602c26b4cd6904a535be396877680e701640394d5f80b2357a3b4c059006a114c036473180b21cc43d2876904a200440028d6e8e63016439887531b011df63d6877c8e3b005c058871d0e350e860e1807b07411e1e3d987868f27084c159475b8f061e4a1d0c3a102fe1dfc3d2875a9b27364c0584db98e7a02c2392c37b01621c940bf4db785aa1a6a042c059019602140368db58e5a1ce26d9c2d3078d36c61cd83ca9b37036c1568d9a9b5f140c28d47438e8602c2696c313065d1db6262853a85db1db469682ec9b5b0c4c1c14dab84ce0d6a6d4c36506a9369e131835a9abb03646ae4da581e21c826d1c4bb018d1d8606b87608edf02c438e876e9b4307740634d9f8f661d92396c7b30e59367602e8d9c8e43016c390474f86260cb2390c0b10e7e1c843a781488eeb1dbc3ba82ee82d701140b54d9d806201aa39bc7b70e6d35866b082ee9b37013404e4d9981621cfc390876504ad365e3b18d958f6e1dba6c3c05d1b0d364e39d87b50e69364606e848f1af3013c050476180860272393c043008a06f238cc7610ed21c6439387290f2235e26c7c73f01613636058873b0e7e1c6439087290f1a35e66bc806e9b171ecc3c64d898ed21e943c84d87841a094a6c2c3e90871360e07385db040536060358003028135fe04282ed0e6e1dd63db87749afb12d40634d7b8f661d3a3bcc7270ef135e600384329abb06dc6ae474b8f6a1d2a6b8c05b1ae1357e03580b11abe1ca23acc7ad0eb135b602e8d6d016135de0e081409aeb0b741ab4d738f6a1d823abc7b70ead1e263da87888f3702c4392c7570e3b1edc39e400983021d5c3ac871d0e4a1cf43cd80b1001211626b6cd6d0e8535c6078814381621cfc390874f02851d463a887ad0ecd35be0a0806b0e961ed439447478f6e1d1a6b6c2511ad71c9c3b44d698ed202c439387429acf08341284d6581f6067a6b1c2ed1ac302c43b98d5f8f6a1cea6aec04b0139356e12f86249ab31b343754d578d921b4a6aac7050cda1bea6a9c4db0b75354635785589a9f053c1ab4d4d812212726a5c6cb0c6e1b426a4c17d0349351e36486ec9a871b1c6a14d4585c60f2a6a1c31906753506360870b0db534fe10a802a9a7b140c2ac4d3b85b20a5227fc57b08ce125227ac4f5017213fa69cc7030db534de00d8027084d34d629c8535020934c636f857f1a6134ce36f85811a6307fc0fe81d107c134061f98d0082bf057c07981329a5f1d84696c7b50ee534ae38486e29a5302e406181fc82d7018406f816b00ed349e3c78d258f5a1d42691c31b0671348605f802a842b085410b86be9a2701840738d129a3f1a6c35182d51a3b131c0634d1b8b02126268cc58f0b7d345e06f81cf02c207f268ac0df00c2344e0bb80769a2305bc2a84d0f82be03cc09a4d0d8b021272102c0b3017608020ffc205016a07fa685c5cf1a1312e427e4d0781820802682c4e10f121ed43ce4d0385aa19fa680c4bd08dd17362ef85d70dc517162e685c50dc533fe36382410c1d33ce1f68cf299fb12dc67dc06707d6110267cc4b709f933de0e985cf097216da67ac06101c601da679c483049712d42374237849608dc0154cf18b121b8a677c219052933b62c086e299d7097c1ab4ce982060662673c5090a1600aa672c6d519c71aa41964ce185d21a4266fc2e90541337626a84db1529) (ReplayFast.packedGroup 6 0x12f479a4873870e34ea438c39505020e2a435c53d084d21661d3884986420e2a418c4730b75204e2f18600900f08e419c47f78e1e1b8a3f3c57f0dc504f607a8196826f04f400d81368faf01e43f387d700f6069a3f3c7e710923bec4388f050a8621623f3cefb10e215f436086e30e1e204c762886b00f201f47708efb10e215f436086e30e1e204c3fb887300f601f440381911df621c42be86c10dc61c3442c87e700f601e403e8831051a2faa762c57d1e6d1f9e2be8efb10e21b043f38f3310d51f9e2be8efb10e21b043fb887300f601f4371870f0fce204c0de8191100f3c9440347e79df621c438688591e721f9c04d8ec49e733bec438870f1e46204a418c57d036620c279bcefb10e2313e3608f3290633bec43886c11e661fdc03d807f00fa20c423385730ae2313c35c864f05b6131c33f44fb81ba13ea79ac3f308813cce38586e29e630894152442f8d5a180a212c425003e10ba797c04f09123cb61f684269e57163c2de4f29881a11fa793c5070a553c961cd83809e4701e403e8ede9e4306440de4f1f8cb21ba278ec41d0a553c6e0a7853a9e331c4c185869c906320c475f886a9e2f1c443714f15883a1832789c14f06a93c4614683909e1f17ac3274f0d83223c2e190838c9db315ec76c4f098436087435f4f078bde00aa782c7f710e63c0e03d807f1e03163c2ad4eff80f601fc75b4efd8d5e0e0a77dc7f710e63be636486d49def0b641e34ef58d861b8a779c7130dc53bbe28d86a70da93b0e1ff85fe9be704b4295483b8bde37ca3fbc7f7107616b4424483b8fee163476147f79dde212477987f70e0621c436e883b0d7e3bd440383bd0e0219241c54ef580f601f41c186a90da920ee03d807d06220c8441d4ef380f601fc280855c9de313242e04eef8a1a1fdc382886b0e0e216436f807f00f215b42338ebb10613bb6283856c9dd70644774c50d0add3b9e32c86f8860f0bdc1834ee58ce6031a771c1ef03c6031a770c7e71dbf0ba41514edd822a06a276dc24106713b66233856c9daf0b8437e4ed58d6a1b8a769c39507993b46359864e9d830a34328483b8706201a3fbcec1107621243fb88070dc61ad475c87d7032216b42b74ecf8bd6182a3fbc6e300f601f43638dad0fed3b362d686fc90773b0403d807f1d6e20ec765c6c50dc53b26146838a9d8301ec03f8eb91d821f5a763c6670d353b1675f88309d8701ec03f855a9d83161c2be883b1d6e212275fc07f00f23aea75ec2fd07c13aee26b847c9d7301ec03c81a689e713cc0634eb78a06157275ac05d0f22362c6b58d8f001a094a759c0d9018d3ac62bd85729d5f1cdc3c54ead87d21134755c4331d5337940374ea783a6039c6c94ea580b61edc69381489d471d2c39a4ea1806a0344229806e9d3f17c43274e9d819a11dc01d80889d3715dc2c081990036027a74cc043013d3a5e2d5850d0ad93a560ea80fb032d3a4e2b38ce89d2302e42f88e328cbf1a0c309865e9d1f14342bb859b0ad91dd60cb819b020615b2105c29904161dd2746c1cf07aa080a156ce891aba06dc02582ad03fe395436285cc9d1717643714e459c8a19fa703c5f91c0d3a261ed80e51aba06dc02582ad013e39542c286c507bd3a1e2c386e29d0b0fdc1fa86be9d071d6c218472580fa0b14392476f80fa0b141bd876e9d03386421343df87be1b8a73fc4b7088139f633886f89cf7140c2ab4e7986320ce273bc729094a1eaa73ac5cf040539ce38385a30df939c6017845108f201b4737cdb5010d058e0b181fa9cdb19ec37c4e6b8bd61822734c6670ca535b6161820d00fa35b2733c2fd0ec137de0318df69ccb1a643714e638bc6180a730c0cb005e01aa72fc7090df539762c286e29cb70f1c72cc32107210eae1d580c69caf0b4c0ee8dee9a3b077468e4d7f84160a0c6bf82289cab04d409e80f70671394e33f85f10ca939461f284309c9f19a40634e4d9c3210aa721c4c71c85392e1a686be9c930af430a86850cbd34761708d1c9c8f17ac32a4e458be2189a721c6f71c653906189837c9c7f11e40434e3d896e13da71dc3eb084d38e601484289c6f001c2184e358d821b8a3cec7ab0f3938ce170867e9c630484117802a8deb1bd43714e2f8caa17ac2fc824c9c5b35ac1284e2b842a0932714c72d00dd33ee2628cfa9c4f1ca4712cd7304a1372e30b8dcb1b0d388e1708dec8eeb0aec3ba82829c43009407e833b0499387e396806a9c3b0fac2154e1b80fa0a6410582ec9c330fc41f786be9c2f1c1c2d186f89c2b1ca4709c74b028135fe3af87708073033401c829f1afd384607384f69c1f135423d4df38bda00aa6f0c5031baf101c28c4dcf8ece34940a44dcb9b1210ca6e1c0f10291002603f800885db0aec1764d7f80f235fa044c079011135a602e8d689b1b01fc6c64da5857a372a38cc05f0e310e9602e83a49b0b034c6eb4d8180fe3782699c4b31b8534c61648da48f6f12ac6c2408580f202123dac5891a651ece2c38d308f63019c6f947af80f2373a037c05900dd01ae02c806a80e30164038406d80b201b20bfc07b02fd094602e8250850701f4141418180f606020c2c07b030910d602f84348867017c219445b80fe116a218c05f086110e602f8438886f017c21b425580ba095212bc05d04ad052602d8148828b016c0a2414780b6051a0a0c05b0281)) (q (ReplayFast.packedGroup 6 0x30d622c885310ae17242e1853d004200647b6813890bf05cc81848578046006442b844b0bba217c0b78c2f8a5230a6818842690bf176c665485780ce008c00c8cc5195614a421381730bba40c2429d00d1fe2217c4298d4b10ad214e614900d08b230bc7f8885f017e02cc033806500c218a461a901f02e6154429388531772110c5e2903709f9407e5d48445174130d642f80612016214c5d44c2f80ce008c00c844b204e40742948fe7085530a622c8c291fe23442614cc2908b2019c6178c3508aa409c80e4c35985e116429386c51852150480f80bf0166019c81284fd186611446634c3380ce3352617d00d1fe2217c033806110a62f02614cff108b23444294845890cb1aa4197445980ce018422c8b8710ca309c60cc4551855219622c900d10c92e362c2886f8a0a14aa432c067185230ac2e38ff110be214e31b885288b3403405f80b300ca21942258447089a40846188c23183230cc2e384fd09ee11c4241848d185e116442b8619204630d2432cff100c201945c08b8d201a21942a2885f171e185c429c63d10ae3f9c429486580c221942e3886e90cb0184432886f9ffa2e2a432c0bf016613dc23884fd00c215442c28f1d0a0a14ac2418b8900c201945c08067170e2e3c22c861710ca21ba806c5b9201940e62228bb4a06f1b14811500da01a16ea81ac5e90c1540ce29386e290cb18dc31e8864a063008400c8139026a40be3638cf0a04f409c7f880bf0166402c0b985510d8a149c8178447205a3332817cff10aa21b1403380bf01663354816d02509f9409e229844d204d40ae1019029891a3bca813cff1017e02cc033900b02e62d9c661855109fa149c812cef31bb911661f484a9017e02ec3088fed0b6e154c22c8438a0471a4c3714ddd817602cc6ee50218046006436286c308562c9a80fcff100ce1544294901da03a114c2238caca03b32842268ca6a037111c65250139cca09f2806c06700c240348098ba3203311546565013a032055c8098ecb9fe202ec05981fd040606e41ee8ecb0aa1404e80c901308aa4034033806320360564622501ba01a404c22a806718554066809817908aa3fc43e04f1d8a0a161478e50178d921ba280ac4670c9d1f0636b87c0a02705e4033900d00c201945ce80631726133426e80bb016607f410183d3175a071c1648d31173206bc0d68b7f170e01e40768720a023026c24e500d88961124030900d1751403e58786e2a01b112422580611fe22c3c05d80b302f207f42a882030b0e0f74371500b82e614a42a84ddd82f2080a22ccddd08b140261f484589ae307046b850078a061462802c6bd0a75400e1128604a0033fec5d14fff80ce01845d1844917513ff60338061171e11245c34eab802a00147554ffb889611446504ff98e521e242184eaf9d5e021a7fbc1110a3d35be6b782ee9feb1b347f9c65b0dd1373e6e78252987b056461e4ff19fde0dac05e80bb00ca018c1ac83571f060c841e34fef86d634e27f6c06700ca19b43144feb8afa1b8a7f4c32106b53f9e03380651fcb17a43134fe38e5e1e3c2258431000e01b27f0c64b0c9a188a38cc71904a53f7e1048fdd8596094a714c4e11c521e7a7edc04301ae01da7ecc7870f313f5e26284409cfb1c1473e4fd589123f4e1f6846e9fa303bc0d181808acf159c0cf4fcf8aaa06126e0c1cb059a37026e1c1c11b853f3602d81c90e85282e28783fb0d7d24e60e3814888bf15ec22f8e9691ab108c028860c90d31b2c7398e1710d22352492c6470d7d23561de8675141521a67398e1705c21b2c4d688690cf62354771893891ab39cc36589ad11aa2b4c1ca8924935b19d470b49258d523daa47fc10f0a35235673983950b461aa42bb8ee902f60dfa44dc5a31f7121fe44d88d510fe044449248d5821a045446a489b913623fc08789ac9f97020c0d54fc98cda1be27e3c6cb0da13f1628286be9f8718e46ab4fc18e2a1b8a7dfc6ad06613ef60a78fb69f771a9c28d4fb987663dca7dbc50d0ada3b1429d4fb58c023ece35286d29f63074479e4faf86ee3e0a7d6c46709353eae2f486089f5318c47d3c5e30bfd3cb6305860900aa3cb27d2c5eb050e19427d1c08309013e8636f846109313e7e2c785569f3b026c1594f9b809e02927ccc2e30d193e5e5cd8c79088e31ea7cac2210c013e4e2c685be9f23324c607829b19293e3e14f8bfc9f1b041c28d4f8b89aa1a2a358c5e30d613e2635c853a9f0f136c3454f8589ae16ea7c1c70f0db53e0638a87e69eff10342ff4f7d8b1212627bdc6590dd53de61ca8e729eef140c7bac1110a353dce38486fc9ee300bc756c4a91d593dbe23b851c9edb1b1c3714f6b82fa0dfa7b4c58f0ab13d9e33386a0857701f415d874288bb12a41f484391bba1172256c4ad07d2186421c4f658c3210da7b1c07f09561eaa7b0c2c90396363a7afc1d7070e065a7aec0e51e6d3d6e0728f5983a6031a7abc2cf054e3d5610982949ea7011c03b4f518c7a18e45404f4f8c6618dc3178a7a9e9b11d42398bd89e970ba41e54f49898a1be27a3c0e701b22f7a7a2c4a308963aa421b4f43805e11d40434f418aaa116279fc0510271387e70f87389e7b0b640634f3b81da03c45e54f398202067a79bc1d1018d050e02d81429e6b01540154f338e0e1be2782c5f30d7d3bee258861308653b8634382f09d8b) (ReplayFast.packedGroup 6 0x1ee40f88af890b70f746ee48538ad206623dec6b50a75148638286f8891b05e405f43a38e0a1b8a05fc16d0746055c030805700c612345c88b2b088e112c61c80bf187912360b683a302b21ef403083a302da05640ab8b030a4202fe05f80bb0166176c27b902b09f90e8e03083a3091a14867ff8ba4891b01841d18057203e01841d18065160602fc0598521091a2f0a290c0bf0166008c00c88528747015c05f80b300ce112c22683a30196407465a8c0f091e176c27b43a382da00c40358057089a112c05f80b300ce1ca43ca901d196a176c27b8471090632cc25483e908b50816076814080af019c1d18057203a0e8c0b6806300ce015c61d815916ae00c405f80b3195a115465485db09ee13f4238848d091e3024065806b0e561cdc04381a11de6081202bc5210b8605b41d18b8500ad1ee605d80b303f607f42ea8fc08e6307240a0405782f22dfc033806510b6056407687b90e620f4c6ee85cb00ae11546448c9919a636740e48e1480af0564033806500ae322c66a8c9b19ae0af40698d9d039239da398c85b00ce01945c48c8b19aa326c65f82bd01a61cc25c4c06700ca11546448c99197a0af4068873090b7019c031885a8a430e8c0338521170a1f02437c58710dd2e1e17483d0970b02fc05d80b302f2176c0fe84f709fa16248124b7f8a422dfa3e0c7c108a2114c66a4b8384da182a5bfc3db1bba17541ed8dff1bb92be67008ddc8a43019c2e1852090bf114c5b3485b98861154622477b8af61262290cb6708a62dc21d1c06700c205b45d1806700c2018c5c980ed161202fc059852115f237741ee83a3177a33c427b43a39bba0f24030806700c62e4c1e98bad038e01945ce83db173e0af40a487530ef60e8c372852101aa216c3908d3100f22e640d78b7e90b701840338b09017e02ec25284cd0942133c5df8bbb10b616dc2af885e95f31774290858300c2019c58486e28a4305e4032806700c22e740318b93017602cc0108dfd03f607f45df83db07a6176c5cf8bad177a03542528d3117323fa40cb4459806e068c08c41738d7214aa0b6c0bf0166019c030852108b22be45c184fd171205cc5c2816d170d2e160b980bf016613f40308b8f02da2e125c7c173017e02cc27e8061088a05b45c74b8b971a15425c4c4590a421ef603380610f792e0e29084591703019c0308b8317022eca5c1c5d91772110c5e24af988b21484033806115f22ecc2ed8b81977a113c5e04af980c22be42ed85d917712be62ed8445088601845e247bda03e2e8a3dbc06700ca189a2ecc4492071148e2218bb882e7018401080190d8e1b1457c8173027111663de84530f6e2e0422c85d90ba6019c5b886e288b32e043de84530f6e148422c8067203a019c61580bf016613dc2c681730a461b6429f90308a4705cc03380630aa2148c29d4b818f7a114c22887b71865217e78b90248f7b1edc29080670f7a1f066618455198d1ef603385210f6e32846108b67017e02cc2ed87c08f6f113422584470a4233342ed87b702ae113422385210f7a3b2c61147c189fa05b60b690248f7b019c80e47b78a42019c80e8521088e11343db817318451ede22c8521088e112c22687b7039212bc3e08ccd0f72019c0328057190e2edc64b86970c521ef466847c18a42111c225844d017e02cc3e084fd19991f062a187c08b2b16543d387548f6f018c6204521817e02cc01180190a421edc213852910be112c22688531861217e03080230032109c29480bf01663ff45c5885390d613da3dbc85310be116429085c31706304c2c087b7089a3a2c61847b788e212bc032806100ae2e2c5c08b8f0906185c5c487b707d2306a609cb830a42214c60b844d1825307600887209827170c05f80b3182630c260dc78b18331e5c22d4c1780c2170c05f80b31716304e246902c97071484030844b08922e3a290c06700c214845c18c2718322e1a5e3c20904a12e0e429885f88b216340118021003214a40b9842b02720cdc305869980ce018c7c445218a42174c2e18e8a8a43019c4298459017e02cc03184f70906217c6098c25039212ac34c852100ce018c2c6853a8d33019c05f80b309ee217c2478bdb00f212342e186e300ce018c6098065182e01845c380bf016613f402b86d90d32154460d8157176d217e0b9900b0db2217a429c5c3017e02cc032806110a62e0c5e1ce8b202613f25c1c06117062f0c6628ba497872e0c2258ffe970701840338ba3203232a2429c0670dbe14945c18bc310a630725c1c0610a4a1b7c5c1885382de214a5e1c02300321494213848d089633120b6c0bb016606e40b681fc976f034415e87ab02861ca4001806a976b08346b44ba7844a0cca42bc2c31b0d1cc60e3873090a7008c00c8c288f7b18643de45c38046006436286c308551166429845900ce0184011801910ae170c2e385d9174e2efc0b98bc7088a30bc5db485f8a5240c22e1c85710a611640308c3510be2f1c22c885310ae30d442f85c30b920184807485f80c2008c00c8449088a2ed45e18ba50a52109c2e4885e986b215c429845900ce01840118019177a2e8c5df81730b9230d42278c2f176530d642b806100ce2f0242bc85310ae111c229845100ce30d42e38cd6986b019c2e58cd290af214c22c806710ae171c61a8173195632a4662c44d196932ae033844b2031))) (q (q (ReplayFast.packedGroup 6 0x452e00e8029084d45260248278a28f1b543538518a28b140c7b451438486183a8a0c5ad195544fe20c860c9f5b162404b8faca27b10fc315513ba25a0e2a89cc0e71a9944de25f84c1220144d631f863513a544ce894913183a20e32897c38d225b0c9c194802aa257136c6705129837a0364101512785b61bea892c38b0c921afa891c6c30745448612f85e90c49432e865832ca23f1b0c678511d82f6157288dc6ad0659446635286eaa22f05ec88ac321077a0e32889ccdf0502444619083bd0715443e32c868ca21b0e54785510b89ae020c23e510985d21a3a198c1150661441e26b85c0a20b0a7c19951038b1e3fd2880c7030df143fe2c786eca1fb107430450c5a18a03d41c850fb8b0a025c20f849ca1f31b142c28ef2a1ef1aec1c550f58642352a879c3ff0a5543c62f782310c15219643286d4a1df043487350ed8106069a875cef9139143a619083b90715426684c83caa1cf150447750e58c8e18a2871c5790a0e0154028852aa1c30ddc1858276a1bf3be451650dd85c60f4286dc4090bfd35362c48d4ca1b3115c80e442f885e0cb286bc50321ab103428c50d388161462868c0550855433e12f8c32a19b089467250cb86220e2a864c1111ddd431e1808f9ca18b0c8483950c3821e2282860c6b30c4542fe35d8622a17b1e8c3c850bb881a3a4a783c60f0c16108478350b9872a351285bc30b07c136de6db86a2a12b0c841ab451f8442182a198c51b0a3e1abc1ff9095066142d62b586bea16703040fd50b1844a3d92857c70b184d42b681e83309bd70c346f54fdd9fba180a855c6cb0da942a608a8e98a14f15f40c886e30d6a15ba852c321074e0e32851c08305494286041847ea13f013404f509d84be18aa849d0930661426e18082b0a1330b8c158509784be189a84ac2210c1d41f6180907c879f0e441c5817b072a069c1e7808105c60aca849c6af0a39421608a9084a1230ac415986a30476037404f508f84420cb2846c27f17260ada845c4b509821a82844c515032a15ba843c081056d3a4e749851ca10b103428f5083822a3bba840c4d30b8141fe35e838ca0fb08f41584f6187da3d8272cc1991cb141ee190907987760e2a83bc6c90d9a2b9a83ad019033141ce1c890718716075c0cc506f8102069a836c099056541ae03d80791db941a625a84fca0cf18f436b4df38b0a107c6f9506586ca0d62831c7030df9418600c8828a0bf075c1e3505d804e007c09c505b89921a4282cc6c10e1a1b8a82bc50f0055415618082b6a0a7077c063505182f606f2827c7090df141361ca8700a09705f46d65039822a34b21fdc3fb2071412610e82130c15411e3198d56a08b18cc7e35043872a1baa820c355207f075407d8198a07b1abc28d503b81ce13f281cc3ed0c113dce1d68f72a06f0ef43805031877a1bf2816c39502f60e32815c5e30c5a17fa813c5030a3940962818ffc9dd70bf4775502386421b0435f4885822a0444442502180560ca480fc5110d7d40762818f9ea03314440a9853aa02303543ce500f86060ada3fbc6c10fed40361cd8a08a0170bf415b4fff80aa12727fec1150a353fa62108fe3849218327eec6ab0a313f3e49e8115157d3f2632d8d589f8b07340634fad884212727d4c22106653e2608a832e9ecb04541994f61847a18327aec39b07991fc600c87f09ea308f43074f45847a182a775c23d056d3b8608a851e9037006440d4ecb89b61702755c1cd04013a9618086a29d3712cc0444e998a363a4e357832e9c53034c7144e31847e38c2392c1c30e491dbe0e1876e9c4303cc71042ed80fa0bb2746c62f1f8d3a2e0698fe29cef10247d44e7181aa3b8271fc05d1ec138560698f449c030724752465f8962197a5dbc4c9176d36760728e8c88b303bc22c45d9889a17626c3c1c51f9d36062bd8fac9a971b147e24d3389623d92677c62f1ea1335e0678e3e99a70b4c7ae4cd18b063a6a665c0cf1ce1331e2548d80998b072c6994085805e0212643c57d190d2e260ec8b8890a707644294cc38b124042659c62d102532ae2be8eea8f5f032c3d74c258e123092650c31b0715159e0ec856699371c147e44c9983b23a4a64bc7030df5322e16b8cee987301341264bf198722fc2644c6190e31321e0c88570988b15bc35e8390988701ec03e8dac987b131c61dc2db018d30e630c862b0fad30d6083833298670c841a94c2f8c721b5a615c5ad0df130a61bb8d38984f0dac36d4c2587661bea611ceab04a9308635d862698370cb43578518982f034438c4c138d7a0d5a38cceab0e31302626381dd0dee16da5e1c5ad1dd12efe38386fc9777014409d4bb98c7618d431f8ae6976f112c3e04b9f8c5a2e7631d863915052e6653e8f4f14f1159e0818566828f1d440a34b9381ae3a625c8c5070add04f60ec813c971f17d401540418082113c2fe8412971312fc2b485b6970b17dc232864e891b160c78b416d851a0ac205fc1fd1f8207ea02bc6191fb9006602b816d088e112c2268019199a123405f8b851703176c36286c10aa12be62c2852a82db0064246816d15f2176c00c8b8096ff06bc04f4af995f23fc42a84af9820e02ec05985050a56161c0fe485b8d861ee62c08e088b87140428c4019891a02fc3dc85c3017602cc011801903fa216c57c84270a4a1b8a57cc5c319e11ee605f85c3091a) (ReplayFast.packedGroup 6 0xdfa932c4471999498e28685ad0a75498635d8356a4bf1c1437d525d85020ac292dc6671e1d496638983050d39495e760828d21ed495634a82b69d17128c7454e71858239c2893c705224d477604d91dca3af15f48eb4ed78e063b5a37bc57d0ded36266c48256a4a7114401a806c80d71d9c397806b000a094a6b8c07b1ae144160238d3e860744141e842f586060bd40634d3780a634dc09a4ed79dae1be2925c23d2069490e0228076a01f46846aa442780a6109a7adc0e71b4513be37d82db09de0e3c08081989dcb07e41da4da78ce23b9240dc50311fd1ffe16a8f5a876b0edc1da80c68f77023c807414b8ca2322c31540bb817602f6120835f23fd02ee3ff80bb013608f482a40bb8d8612343ff881d0b1243c40a587bb10361074915860f0c121ae435d852b024600ac03180bb017a0f1c6d3481b903615428a1c15306ad369e6d38354a01312ac2aa9008a2671af41aa4c45a3ea407a40ec4212285206e3ff814b0f7617ac304860b243a120c23087f120a60da462247f185f619ac34f47bb8b121b0c779414b8ffe16240a584670322359a0a5c7ff0bd6182420c8421083a1b0c8d38589029644cc3f8881b00321eec0888daf103944ce2f590f10d8644b4015818d23c644ca0a5c7ff0bd61824210841921e2052c03283692479052e896802b02360634288814a8fff47643ff40d781ae0282915c5ed08361822911c57d2495453e1cd89848fff490c91585870bd61824305841b0846088411892230ffe00ac294914ea4a30d64130860b249f1aec1aa47ff8fe200643a787fea457490c915524d83ba0f1a925d1db0ae63a5c0ec80c69e373c6c8f052438bd643d49215213a25a484a740c3211d01490e36185eb0c12182c1219243084d49260e88ef6a427161c67392130055491e0e6819ea48b014c09c5243864245ca920c02b031a44ba91fc50f07f948f61908d4ea44f106c284852aa44b19943285223a43a48949118213244d3e3e6458624991f0744901820298d3323c7c78c68a47716dc5c4923983ba0e3291bc18d024206f291ac39b06fd48ce8fa915e8def063c37b5231859e0b54328522ba4563b3a8bdc0b522f548be02a860899af00ec66b522d86360cea915c5eb1e5a4872914c3ed0055489e06282948f0319843c18780a44b17ac32886550cd2488e1fd846ea4430c1415b43f987f211ba1d0c2c50741487e0aa835687430dec1d04187830e073c082521d8bd63c3c32a821323f9486e18c86bea43339fc7eb869ea42f14440825215831615ba909c123031a04140b29132a4231a8c8fb869ca41f00cc70a520d93f21d3c4d8520ba3ea1afa904c03100d9481e516839b13f148161ab80ff0d7d480e05b80b5078d480622484551745453e0c7914ea3ff182c35d8338a3fb19543358294863f0484015431d863a0c7c01551f5864647d2622c065017a31128fdc52d0d7d47e628691daa3ef12ec27b51f5864a00aa8f9c4b909ed47c60e99128a3df063c2b951ed8a220c9435f41db9812076c2db51eb81363df28f4c14f06b1479e1cd837ca3cb160c82c51e381ee03e435f51e18172030c101505383ce414a8efc1d1078d47762c4849aa3b715f42b651d98bd63d123b7c20d0edd3d861cd8fc8988b018c05d83c706b11bde28a856e8757055429d40238bd60a343288023075606442be8c45071e0b8437b81dd1cb50eae1d5828d013608f415a40238bd60a3432886c323b2008c0c8857d188a0e3c7798d1d1fce390a011c3ab0d860a342f586550ca213048ec80230b123fa47ce8465234e34ac8968fe71a050eae14685eb0caa19442608f6108dd0ea61d483aa87af160c7e0402387220e2c0c481910752031c011846f223e0f5c7ce51d9811e0c0c15949d18c5e18e44e851d7832215ca279c97f044a274a275c4eb09e5475613e8f5304ed474e3188af092d73be44b551d1a35e0ce2434c8690da9470e20691c2a39f0eb473951cd8b3632aa8e5c981044a275a8e4c5a32061471e1108602a38b0f040c4838ca387102c5294b8f881a2e3a893c3bf0ce61bea5c7c40b149113be1df91270715139e27784e7018d0e8607783a08be71afc2f98b8ea2b717d48ad51c183220e328dfc4170a5546f60bd8d50a3770d9485bc713216d46e628291b4a36f14142c391b5844a46c2773c58d1dcd46ce2c685bca3630ccc19681070d5a461c29551af845e08fc01551ad88ae155a8d5c191214946a62c788e2a34f1c4c67851a5867e041c6d751a399ca401c2fe86d6a227089488951a18e0a19b464d869d1cae1a6a3cac7950e69467e2d986f8a33b163432c8700a337035434382c11ac146663828cf0a32f3d2c55f51958ce607b40635193881a102c52851918b12313a8b8c70b22e1463e35385589d0b3a14505850f1c3217cc1fe518d82223a628c5c3951e9546260888332a30f0ffc301518589b618ec3454ded80ce37b28c1c225065946062059006a2ff0644899517d86e634e28bdc0c309ed45e632c858d220145de12f835f186545d61b98edaa2e7143c35f517186e61b6a8b7c39520c545b602781bca2d7135c347516985d21a328b3c311211d459632d868ca2c7044419751618a3e337a8afc50d0d7d45761ff9006a2b7096c313515986d2353a8abc3671e2545562c686fca2a7163464d51518222231a8a7c1bd01b202828a6c3a71865)) (q (ReplayFast.packedGroup 6 0x5049c1c01104a54e0622585c717bd4a0603e82c51b1d3cd670c8f349b972f541a58bc88c87018406f81771c16074c2e58dfd17b214bc9408bdb17be0f94251844317c6190c26380c705720b6c16f8bd11b962f3a940d2811a1246445c5537f8c2e2f8a9bec3db17a94dee069806e8c87382c5ec83e517ca19143418bd304de190a9bccbd326ef09cc5ea53758c8a2f8a9b9c44b08862df47058bd885df0a6417750bd86962f52321c61317b24ce42228efb217a190a9b8c34717a92ed603e8bb49ce339c49b7c0d50596112c6444e7196fa351e1388bd48f472f2429c8be08eef0d245ea465f80fe128439d46458eee39c430984490582128c32284330f221e9432f46458d0e0b0406a86130892128c02f800f086e1e446c587a30f4a1e7c6c786450cc613941cf85911a8d1dde309844909461ddc6c58436a6db2f4c16080d5089632245e7920fa41e4dae1318bd4a41f2f8c309920f1799015e02b8bdaa6d318641f284b108714d9e2e5853aa6cb0ce46a18051026940368068a3ea6c728b448781151325236e44288daa6c347d41aa52158afa48529afc70525b54d762c48494985b4d74616847717bd4d7623c847317b94d6e2998159165510b602a842ca633013c36186c5263104ee029813aa6330fb498c496188e625825a3cb470c2a185c5b94b47968e184c59f5359809e4c22861c3ed0855241633292a28baf175c708456183b215840cd4885910a430c4825357860208840b653558202065a9a9c0e324854d46335869c8a47112c291534f9e5a10929a6c02908554d2e12f827ca3d3097c8f4534986be350a9a3c10d10c94d162c18e08a68716347dc534186021a7299fce530ca51f0622687c0a67b1734351533b85322f4a99ccbcd0bfa2f6299bc52908554cd635d8352a5c717c497145758a1a15d28c3c5010d56461c969533384be0c0413b827906d23f6c15b41738b0a10740b98f14a567009c2898eb1256615b2998c02b032a44ba194c5eb004e0a341948ec11c8e0e44260819508dd3f8e2118fe281b70a340b682b501b6027a997c3890d7d4cb611c82b0a65718ec7c55329862e042419749cb961e272c5bb532785c21942719c4c11c6536d66da87aea64b4c944d8531b81be3d4a4e6c44b08a227324e8c6dd0d45273698d8b709397112c5b8463393a2272c31989cca64b10344d3532383423aba6eccdd90c4905160768144841f0824107832ca64301c46f2cde5250d4c7e24380dd096a13e298ec28d10b110062f284010bfd4c6e5b58055261134162518d05250d4c66244842ca62f123c3c64eaf819e4a1c23a8eaea62b071c102531381ca0ada929c0d324a54c461099296a61f045448e4da79b4e385a73ec5b31cf94c3649a811515614c2e0248e1ca6131b0c3628e1c9a3f030c36e84b91a3d4c1e36186c10d8a2aea982c63311d94c0e44f822511dd4c06494811112052aee55c8abf0c5a2af2339c6730d392ad636186c5157618cc31c8ab495771b0c3628ab70c5e2aea97fc93b0c5a24f297ec8f30222274a97dc5f10ca14be60e68dd2a24b0e2464c9124a5ef0ddc75e52f58be219d432852f38be2097c96c52f18a5e18a2977c6c51d0d4bb638483b31d794bae1d683e0a5d30ef4867413d9d6204f42b64fb5844a3ed2973c6590d154b9618c833ea5c719d43114e39803a38e2970c67518494b7e06f81fc988b311401547ff898e1ffa96ec6752201321e2338c86a5b716d437e523983b248e296cc6750c494b5e28683f8a5ab1b142bc86e29fb315dc2c1819888270f9c22d8fd90825035e02180d6a16b42d41c84853851a0e3c1c586bb0202214c32a52258be24892969c5870a5539e61af8e78a5a3199474f52cf85b63d6a966c2c904ad32262588c88a597032c037518f8b1e463c37452c98e120ed437e52c38bd64b0a963d1e302654b160788180a58748c46f752c19e120a5295fc1d7070e1dd295ec55303314aee7848d3aa5730fa42548432a56f00bc03652b581062232956c01b25594ace0ec8196a56301f403d8beaa55f181c4a152ad804e10a2807c0df039e080a09cc04502713b6e06f82029adf18547ef876b0f52190a6b4ceb5086625ae0078967802a35a24b2cfdb04e9258e2338eb092a715e45e1488981a235bc03747e5911225a44a9863f12ce1f9431b8965201e25aa4b0c4a109c5250e02a824c91130dac36d8edb12861c2c4b389530c7618d44b189651f560ffc29f854712c23fdc444517586e609048ff5171863a00ac08e833a9db73b6c4b4917112ce0c648ba89630c76254a76dc35f06323b6c4b1863d12a54aae2be8c4ea55312fc23752a784be09da952c25f254717c431252a185023902845d08b0cd2193a6d0c4f11b414a7e1209298a53b11b42b6529b86ba350a94cc35d1cf1358e06a84a51ac54a5e02a922889f7121c27d516f8b7a16348b783cca52b018c89780fb0055305e15e8c16a52707340738d7ca52307340cb528f83761b8a946c0d51bd14a2e0d981989b7f01646df528983920812943c4a907d210c210ec295043a193a942c3d90dc54a0e0e48148a503038c93fc5c723e549f62f58650a4f742e435052798cce1a7293bc6670ca12e462bc8b90a4eb0e548aa527381a201ba1cbc397079549c6110827aa4df17c4760526d81aa0f428bfc57d22fd49ae22b864ea4d3089465952678626) (ReplayFast.packedGroup 6 0x187c310810117ca2f2c2598d708ea34e346b4802708821844288805717924ddc0758b1303921294390807b1a5e2f2c5e781010c3d1c96939800504a10a1602b8bc901d6009c14282d105a60b3c5e78bd717a21104308893907271d4442b4285804208a407280c682c7351c5e740fd898612f45f0855517b9015e9bb80eb162603ec07e80ff179601ec3b78e2300ae2f9416a82e105b60b7c5e98bd717a22f3c99c837b00ba058c5ed853917c224945ee8d8709561e6a0b1c76f00ae2f9416f8bcf05b62f44106937702c64dfc12941638ede015c5f282df179e03ec5e582e117ae0b6c5e8837b041a4ddc6ca40578ede058c5e982cf05a22f445e782850ec6015c308885680af0a143b1876f02c62f4c1688bcf059e2f4410680570ede058c5e982d1179e03ec5e582d317ae0b3c5e8837b01fa0e4c32c8d350e022f845f186e70c2a283a142c0fb17961dbc0b18bd305a62f5c1678bd106f60b445e7820d26ee0a120b1c7a512ce2f3c3218b7d00b203ec5e5876f05ba2f5c16b8bd12672388c05b807b26ee03ac11484b10e861c943bc81a11a2a0f240b18bd49a2b4ce468a8be292cf4ce42988be10966388c02e80fb179601ec9bb89669c4703ec5e581c50eef14c45f04599a6e632245be40b181621e142cc476f8ede1ddc5eb4d958ec60a166ca82848edf388c9c880fb179642f45e780fd01fe4e5402e8b130d7e19243b78bd0a72b2c4c9ca8be109564e4a9cacb130a722f6c2549393924a2f729c8c021045203246b480c709762f7a711c0fb179642f45e7802104522f949c880c91ad2031c5ef84b7097212d45ed8be117ba15542568e2319894e465f280fb1796070c85e8bcf00ba01ec9bb939112cf363c6c5853317b618644b38438a72303f407d84b309622f8469a8bdaa707184c5f1461f8c3e1afa9bbd3771a8e2f4c15f8fde9a4f05246939286a6ef2f3c1618bd105962f94589864923d94dd60e5834917ad139630a82cb04a61dac3d0878309c9368e16a8da2a67705946c14147828e4b3212bcd6b10ad08a698d822904ae2f7c724c45517c508a612b8bdf045212949ba473b8a5e2f6a331c01f00ed08a612b8bdf1ad2198c7248bcf037e08a40e681d116fa2f2c5eb807b05921cea6b4c0d32635198e98d86110cc62f6c0df80c32676110476283eb17ba2f6403f8d68a677392499d8bce9adf01f403f8bd10c962f726b4c0351b7d198e3318d6e983b110c728466384ae2f7c2518e49179e08a40e681d116fa2f2c5eb80d31a61095e98d8be304ae03445e980c3016a198c5f285db0d2e13f212bc2571c922f3c0df8c1d17b6185c2268d6926770b249bb4c1d9c922f3c0e98be104ae06fc99d8bdd00fe07445eb8e3f1b3e30749bcc533179130761648c1d04a14dde0e88bd6a67739245e78ec50c224cec5ec803508a601bc3948d7310ae2f442f8864b0c494cee762848322f614f42f8934e84af030c05a938f17ca074c5f084af09562f6c5ee825708a63b145ec84830cca13e212bc0ab03a62f842578bdb04ae1ca42558bdd07e601bc016803517b2120c435917a84af35cc0578e49179e4cec3088256a6774cec9bac1d317c14cee2558ec517b939260df8643039a074c0e88b7d17962f845eb866300f62f945ea826704c62f8c5e98bcd01a20afc0198e4917be4cec6df84af09562f6c5ee86211d894cee229844d17b22f6c3108cfc9c931154724533981a24c6e3218b7c9a2b0b0468a4fdfa6e22f5a79dc45501a639262528dbe9c471e143c7466397c6198c5e782cb0c2a073c5e481cd03a63cec5f082570ece349494146638cc635be0e78bc88f4b14cc5ed466383a2198a320c64116f9198e320866300f607345e5466396fa2f5c16681bf17aa099c13181d317a62f8c5e68be101a21a1401984b30dce3f346df87a5089a114c22a866317b62f645ef861119f9351e1338bd49a2b1a141784c2380ce031c79e82b905ba0b4c5e88bcf17a6083471182530ed61e0c72444e58596127c26184b7097a198c5f08bdf17ba1154069865f0b2213924b0c0d31b7d1ea622686171845116e25083e708b51c8e134937517a5190e114864184d62f52114cbe301be2f3c32081771c16190c5ed8d471a2a3d4c5e8801f005a2f3499c820d0451190e3218be11c162f643208bcf17c6037c0308617088a0f9425784330f22362c6b5879f10ae2f4416d87231792073c6fb8f5b09822f7c5ee937717a6035434489608e472f3c5f186171c162f6422283e50c862f8425784330f2235ac3c78d2504aa004494142299fae184442b87630e462f541148273267519067058be526f22f645f18bcf0c2a037c0bb931b179a4ce46b78fdf088a113c3b58bdb17be1ea425b85db0c8213dc3678b8aa63705dc98d537997c61a149bc4d6f979a4ce46b74e7188a6370e22083eb17b1351e26280df00c23ec416d8bd7018e37dc16481cd17922f2c6e187531ad62f1c6a34e238c2e18545ed8e2317c90aee5f28687094e035430882b90a662f2402d81c71b9e2f3c16b8bd105761e9433186e72719373e0e3805b1a5e363c3908d9f270534be005800d1b9d0bbe34380d505720b7416c8bcf17a239c45e688571a5e0bba808c68720214e3e25884b317b64e362978be0a7172f241a88bd6a71318545f14d479a8e2f329c3c013002a05043a88252a70b1e3c3c88d251ad6)))) (q (q (q (ReplayFast.packedGroup 6 0x82c223938102c5082e038802d179e0af43218b7d267232245f28be305b6185c5e888570ed635cc3ad8729086a001c939400382922f7c038802d179e0af43218b7d26722f245ea820b0c22094c5f28be3089a0b3c2578be10b9e000c5eb8d1d07a63772001d2cd0ece35cc69287291272000c939425380e200b45e782bd2672094a105c071005a2f3c15e933904162f94129c4b10ea1082e0a48bdf00e200b45e782bd0c862df45f184bb0c2e1f5c6c68da517ba2f842e7864b17a2215c6b987291d42058e5ec848309ed0526038802d179e0af43218b7d2672112c251937f0e31051e02c873e805b00b416b8bd105be2f94038933917c61a149b5820b179900b60328229005a2f7c6be8bdd0292051c5ed4149805a2f7c03282291be1051e0168bdf00ca08a40a38d9317c1051e0168bdf00ca2f8c038864316fa08a406384bb17ca184c1608d8d0157051c5ea402d80ca01c4171864316fa08a45f18455018e00b45ed864517ca131c2608be117ba02ac6e58d27250e000c3ad8733015d051e9ba81c9179101c60388bd2815f112c9bd407197c6058c03882290c2a185c5f28bdb05aa37b2038c64316fa051c031806500ce01c45e78bdb089a2f541368bcd041200cc03787290f1235cc12980af086d051e12b8be50c8608a416582dd179e18a40a48ddb018e2f440a382d300fa215c5eb8d9f0a5e4e3c71f8be085bb097c165c16304ae2f943218b7d04520b2c0a48ddb018e2f440a388571ae61ca416e8bdb09620b3a16ec64316fa39c43218b7d00de00d46e141498596190c5be8229018a127c0a482cf17b61ec426184bd17be2f845ee868308aa197c27281c5039608345e58bd717a20e1c7ab820917990b3e22687188293190c5be8d890291095e3218b7d045203ac16a8bdf018e35a424f84c509822f6c5ee8dcd0f2235ac7568033179a09845e786430f522df210cc4a5271900b65e98689267200b41088219179a082c5e8402d897a2f742618be1098a2f9499c80570156190422a802c815707240e5938a805b016403f82c1093e40446df8f4d005a0fac69040a980fe2f72038c25717924ce45e98d6917be08a403481470f622f6c22680ab014e02a40388be11bde01945e78617270e4e14219407184ae2f2499c8bd31ad22f7c1148069028e1ec45ed844d015601c40a4843700ca185c5e74071889a1e3c3ad8d250e661cc4001807084af4ce45e98d6917be08a40ab937d1b05051e5be933917a60b5416882cf17ca2f3c5e8861510ae1dac3ad814717b611346994147a6722f4c1688bcf05aa2f9430a82cf17a2215c3b387850efa0b4c5eb814700ae08a429c8be10dce370466283a506f2154c12b4147a6722f4c6b48bdf04522f245ea83db028e055c6c14147a6722f4c1688bcf05a62f5c16a8be50c2a029c0a34149845203246b48bdf26722f4c6d18be50f62031c5ed84b502920fa45ee4257833e2f2a0a4c44d1df503ae0748da280d74dc45e74057962601ac5ed861f179604040818057096212a49c98be480af0084114839317c2015c0758be5098e031c7a3806b17b60b745e79373004203ac5f2839317c21ffc5e9864316fa4dfc60b40eb80ae0e4c5f080210c3e2f2c0758bd31bf22f7c0358bdb05ba2f3c31093770c861662075c06b17b60b745e7839317c2015c01086431d4e2df49b78bde80af0b745e7806b17b6015c5e4937708ba03ac3908be50c32373c5eb82d305b22f4c5e882ef10ae2f7c3b5875b095a4da45ee8cf317b103ae16e8bcf00d62f6c02b8bc901d6029c99c8bd305aa0b3c0a48be517a21d4c30c82568e43015c5e4937701d60b8416d8bd717a2071c6f3445d87262f8430f8bcb00ae2f249bb80eb0ad22f7403f872308ba2f941708bd7038e1c8222ec61f17960e4c5f0856917ba154c16e8bcf00d62f6c30c845c8e470e4c5f08057179203ac05381490e9a1e5c30f8bcb00d62f6c2a98569198e2f7216ec64316fa1c8c1688bd32672015c5e482dd17ae071c16b8bd100fa0b7c5f280b707262f8430f8bcb00d62f6c9bb80eb0452050c0ab8dfd0b964db40c7820317be397c67b472387262f8402b8bc926ee03ac310872317ca35bc39081c71fbd1c8e3aa872316fa01ac9078bda8e4701ac3918bda8ef316e4270475587262f840108ea717bd18860108229019235a406384b917bd0e4e1c98bcf0eaa0b7402b8bc90392187c5e5810302024ddc0758b130c421c8403e807f17a22f7432686be8c4301ac5ed939117ca4e0c31047558eaa015c30f8bcb02020d523aac06b17b603ac02b8bc925061d543ad8393179e07249bb82670ef22f4c2189339001e1c823bcc26b17c611345be43938f362f4c0358bdb124a2f9430c877900ae2f2407582cf17a20e4c94147798c421de2492c79b17a6015c5e481c926ee03ac16a93911ade1c823a8c6190ea11e6e99c877980ae2f240e4806b17b64ddc3b7d37f0ea33ad44b584388c4301ac5ed8057179203ac0108229019235a40638bdf097212d45f08e0117b9187e0bd8057064a485a142cd250e5e01c2035c05717924ddc075806b093e130c25e84b717c22f745ef81c900fe35a4390406ba6360a145e9875117be009c288844100ae2f240758229162614bc5f081c902923494035815717aa3d1c2ed8d8309ee07f41ee8cf080d74ce4308805717924ddc589806b179e) (ReplayFast.packedGroup 6 0x42ca3b9c0250052452c783842a8edf014c72640a381b2028a3b5c04f1c991d9e3338c248eab12ac7a040af815e128c7fc475380a201340de47519d524a1a3a2c2591a9d1cfe07c90568e770a34194802320e51c961b988068e470364390c04b013d0d8e1b18d428e33199c92f46378caa0ad42608fd480c7018c5dc87190c7a18dc572471997722bac2fd8bb923a51bd6014829505b62e12364c4671cd11a5e2fc81628ce705c49a9466f870e159a330c28d0569197e26b868a8c8b1c4467646438e221f9a006c12b0019190611d90548c434b449128d011fc1187e38282fb0ce516a6332926e8b331c4c18286a28b2f19ac72744e5883e2be225cc6df09390d8694c80512535049e18c8361024e0cf2258c31906c23c4a1edc4ad07b61b2c56291211586419c53244ad895a0f6c70b44ad87b61b242568ad120ce29ba256c6c90d96448456b443586320d846a743db8d961b241ed8ad70cca10d222ecc9f19260dec62d44358d922b6c36b86c90c7e29ba11cc2391cf10036122800c886716a41e28bbe87b71b2c35486750cce19f433d8ad3158a168c383853d1ce63ee48188aa3072a28d44fe837d05020f2c36588470d520b8c17489751dc64cb44978f8913710f4e2da83aa874b009c00f813287270e4c087811112010e4e493810d135d0bc61788923021a26a2178c10f022223f2177c98112f6135c4b442df897e3d62037c06f180a2fe414c8c0085bb24f408689d680730b3401c42d7a26614ea167c1cd25bd0b2e0e6825306a90aee0ec819e84a70c8479c42518396358a114c30507c108662fb9172841707340fe42098c5a1a2a038c06500e10616146865482c7119c32a41498056339c20b92d2816702cc89c80e7252e126204ec6df092a027424d41478b0e025c20f849a81fb12940e587aa81570b8479b40a981ea4a2a037c06f19220a74637406f853e0a6c635406b85aa1a5c1874063973233bc5cf8a8680af013c914402d8cfe130432a400b812e4902002c4611d3d000e00180e517a6001415f8bd7057a01aa002c00500063d1c005821917b5002e00184a31e8d00160028bcf26e2002a006c31b067d00160028bcd0412389c0028bcd0c862df40198003019201bc7248f46800b000c059864316fa015c7a3800d0e52095c5ec80050ed635ac3ad802d00fa01fc5e8931117b900b63218b7d000600b45e48f4701923f345f0852f17b6112c71b80ae800b000c3218b7d1e8e0034394825717b20154128864316fa095c5ec80030166015c1038005005602bc1f58bda801b002c3218b7d005a2f245ea83d30006032402c8057162635cc00687ab038207246ef8bcb17c22f447af838703621bd4901400d801a0942005cbd70006018c5e780a91e8e002c000802d179202ac394874b127102ae3218b7d00060324724806e815300b45e481c7000603243218b7d00b21eac39480ab0152095c5ec40ab9e8e000a054c02d1792071c3218b7d00060324059805716262f541a18071179a00cc7248dbe80e3084479a4063800600b45e4824f17ae071c0648057045234c46e7835b1796184435e8321032e067c2be80630a5e3eda031c64316fa000c7a3802d01922f6c29d844b028e15a4054402d800603943d280630e5242f45e7937f0a6200b45f0406397a642f45e78777057a190c5be8003095e3d1c9b980af0e4a001c741876a805b12bc3c480030c862df421b844b1e8d004630884368007000c5ed8011005a130c0558be0805b00b45eb80110292000c5ed80670452018c5e481c917c234740b18be4805b0044001825317b500461058bdf029201c40168bcf057a190c5be933900222f6401a845104ae36fc394800d1c4900461658bd104162f7c0a4800317b6019c038802d179e0af43218b7d2672016411483eb0022363c03f8bdd097a3cf40638bd705b62f9415d802d179e4e243eb401185962f441058bdf00062f6c0338071045200442208f3d018e2f5c16d82ba8023367c3218b7d00b201c499c8149005a2f3c15e800317b612f45ee807f1b721d5c2618be11ec61dcc1058bdf098a2f9434382f107920b2c5e88229059e2f5c16b86e51dee0de41c382511796004407e818485af01c40168bcf057a4ce43218b7d00b205240018bdb097a2f7403f87450f06082c5ef84c517ca1a1c33042cf80e200b45e782bd2672190c5be80590292000c5ed84bd17ba01fc3a287a709862f847b1877304162f7c2628be50d0e0bc41e486e70b2e2f542dc817923c10b2e0a48071005a2f3c99c8d6c84af00d4228937a841705240018bdb00ce01c40168bcf057a190c5be933900b208a425b820b17c6031c16d8bd100fa095c6c78bb50e5a18447508cfd17b1095e105800317b6019c25b8229018e0b8412b420b97c6082c5ee807f17ca000c5ed84b7029201c40168bcf057a4ce411486151846366412bcbd704a7071c0e587a28417000c5ed8ec50c2200b40018bdb00e22f941058bd702922f3c15e93391b9e4de2105c00317b612dc0a4822902c7308c5f14149893e000c5ed806704524e3c5f2814917c212942558bdf17ba35f4762866f1c050526001873a80c71e94001c063015a000a031c64316fa01c499c802d179e0af49bf82cf17c5000e001806302c612a42578bdd02922f820b1c071005a2f3c15e93390edd05260a48bdf0972190c5be82291afa)) (q (ReplayFast.packedGroup 6 0x44ce281917d0a8e26747ba88c0a24f40ac4f546578be219d432b511b8bc217fa664d073199144167d38a8099932b5c0318cc921ef294c7e38a4e99932b5c6648b8f94ce295c5358a69171e40aa664cad700c6109485b8ad7199242f65308fc714b933262068b6b19921b8c378864f0bc23dfa85bc06314fa42ce7e38a78999f10348154cc9999e33242aa8c5ea0e71b0438186e2a0db00644b1819308ce13fc2788dc70b2e0a4432950658032258c0ca8ed908ce0e1c3d286531a3a13c4046877aa0c30a3487b81849f37108c46a852a814b02947cd804d0c1d390e721838712c5416e2638dfa9c87119c0b186530be2390a82bced9190e1ae42bd846702c64afc2b8505594c2470c53e4d878e0a361a80bc0191dd24a7401550118d7e381e00c8e069fe34c3c5304fed823a3eda7f3c67524dd3cce2cf8f329f6f00648e84f278af61b8a776c019045e46bc2fb8eec9c1317dc9544ac3811e3a82415c6750df120a664d89ea904b0a04151431f803204ac18f43e587ca1042123c24723fd208e2c08ac29043163432c904e89b3136438e47b78d8a15fc70446998af23c9a032c55308dd0066032801910463fc400c90ab1051019e2cd8fb680cb404400c806700ca18a432c88211fda1edc34c858d202e20aa410c0191fce208400c8c2f104940467f89060a01f026c15b40a7814e01b2315c5f10cea18aa800c29307213f86029916c99ab0c847884bc5876a24ba291c523178a499466a4bc18c9e195416d92c0976f0e544974523976e148c5e04dc789d2371a7efc3c526bd37be893870524be1a6c34e86f9078237ba718c3bd0e3100860138021269238c473c4fd58dba1a6a7e6cb930b0212527b7ca110c7627ba7b1cacf0b1e2b7a7acc4bd25ad3d3604180029e930a645fb4f47957e401c56c4bf380f201fc5f945658aca12fc1fc4f4184a60e2c0cf4f378daa1a9c2ac85bd07b53c1e673852a9df710342404c45a2e63112776c6bf1dd31454289802a87ab03941ea830e9dcf135c3478659220216347c24d758bd635d45684bbb977604ec3064eb5830a130476042c39422290c7ae8af4841b083416182829d5317e414586509d430a3415943858a2a04120ebc1d7070a4d52741c0b5018613f272ec6c51cb939d6112874e9ce326044c18fc912fd39362358e4c9c37033470d48818726220408a889c9c9f129c8084e4d8aee16742b84e4981d213f21aecfb907660d743c24e3f8e0a49e271bc28d24f936f624c8dbd0929389e2608fd29c4b167c5df4e2388ce3a7a710c5f9043d380e36690fe9c0304346a4419d833a066c81f8103004e030c220853a9bfb07640cd4d7187d635c42204df19d6e3dbc0d44ded829e0da41aa4de788ae2b5a6eed1f5005617e46a54dcf879a49d42de42afa0de0aba6e6c3950e3126ce260846e92571a141e548db88ae194a442c88511b624ac08689b29b970a1c3294dc382a604126dfc17d16f935d633c8e9e911f47d44474987845a08ec015488f9aea4d82178c2f111a6045444b487d930e21f44474987821a043c4c34da5913e1b946d24db9872a499a6d2cef91141368e6d19301021e04344d84da391b2220c08a889e9b3f1aa491a42dd85ba23d26ccc6bb0c4936563a789ee920f0c4c8b1487d9b2a241c088887c9b2b045408688a69b2708843a74d8d9f6e36262988e951dd1361e3338c2a9ae70e6c9334d718b663d223c1c7830ae5047e08f812900552ed60738bb48a471124291446388c64aca039c0d100e535be0e98e749adb129c9464c6f98de355260ec4a3183912b62dc84ac9ad305c4921406b81d201aa6b2c1cf2675351e2c291be9a7f0d949764d358be24b6210bc217255d2ad655a93069a67032c95b4d31860a0ac2697c02f2595349e0b0900e89f712d427d4d218af23bb2391c1b70e45345603c92b099ef07546b24cef81ba4c5a277c3bf09dd01860309104998f12fc91d4cc58a1a488a648c3252409076e26381da9913129c8cd4c6f9fda4682635c0d11d5930ee00d8e2098471b1c90d43f587d60fd42954c17896e2a322cac595040930163278655098a30ea600c0d90f192dfe06c8b7e97f3014469f4be5a00232a2418c503200e20c42ab4be38d5e0dfa5f0c5bb0aae2f7e264845726b91976172865d0d192f7626b8d1897b70b8c82d4bd98c6a2ee25ebc4db0d163b9c2dd4bd586ca24be384892e97a7135c9a185ba97a30e24836912c95a749645698598979f1c4c96a4bcda22a0c841de9040979705f42ac4bc984be41925dcc65b0d152ed625d80aa8c871b1432142298e2608a25ccc055269a09325bec11503492c4e212842b009e346a57cc22510252b9684f846703352b6e911846b018e16bc90a4ad78cea3a7a569c4bb216e039c055413d88ce04f428a813500a6012c6c04ad18caa193c562c2db0cfd2b0e38a8f6c8413196c1044a8d8bb63842507c053266d26be072820292d70a4c10f496784c21a7249cc5e31efd24be3c286fc924f1964615492589ae1a42491c70925d5215e32c868710ad24062d688fd8a1a3b6242bcf930e01211e88d86008fcf17843528f7b0ca11eae0b186b912c51ea699a86248f4f141c8d847a59c0e19523d1c63b0c722a2a3cdd19314be102454646958d2a1b8a3c8c70b26811e1638483e10ffe1bea3c1c197033a07642b6477d81020a6c6344777816e) (ReplayFast.packedGroup 6 0x6404d8cc323ba4a4c0de438381d224041c148138cb241321c1c38310262edc52f48138706204c434c869150e1e6c8a34869985e20a6529910714ed204e4098869150d204e1c18c2f01d21c1c2cf9055205620ac541438387062404074451b94fa29ec82292f314f10e0e53d8a5b0a3603a45268383143214845e98a708707293453e8813133a0c4c81c90c9122e23042be85ad178605ec1c1828125ea3ef2409ca7b1026441c538481394f6167c38388131056018a409cf330cb245a4336c23912b118e67c291790cbd146e28d89e322fa26148c686388a3727a4074851b149114862cf8fb88a3727bc41486671e650dde2d68fb881d30ddc85780e886ef2f541bb80e90e0a146c52b89e314b6298429089551cea265c8178911117605f464d8d550b1a0e545f185588a430ddc074851b13c636844888a5702fa29848558f3722a6297228dc0e906ee204c4f2851b0a4224645334521922614846d78ff10cda268a290c5031d1a255c33391b30a41255e48a8a7322a62f2a489c705122e05f469e858d0cce1be228dc51b06ee03a4382902f1226299c5368999219a255a489c37701d2204c28d89e512261c148178e09134639d44ae4e098a06401c1ff8e8d23461c14817899b133e454c5f0491394fa42ac6378a788a37279440980e906ee38247728da10a3629b44cc90831225368600c870519e20c047ce86b30cce1c6484582870d42368437c451b8a06146c2c48e568a37140c803851b07fe041c72b8eef813647740de845722393b96704866d123329b453285bd0b1a3a3464d8a688cdb140c382902f0cda247453b817d0b82401c26483ff1dc919b6382902f0cda242c0be8d3d0b1a326c7468a1a8cdb140c382902f200e0ffc746866d099224645e585c10b1a326c5394919922a24648a985ba8cdb1c14817866d02fa3b962ae845720de125a336c705123219b493d8d549c1329f411c899d21063bbc48b81070b12026c18081bd0566369e0bd82811b59279640980e906ee27947a78f751dca382400c850309da14641ff8d4d03c6369a7baca7d133a43242a288c09e9f1b1c322414b8be2052a79cc6670a4127961bb89e501d13b967728a6d095b12b436a4ee58a06395e72b9025123a339436b85fd0a31395e28189a311f62f2c2c68e8d1936267a4f2c4ed0e0a0c047b3481381d227a44f7882913ca140c4f280e906ee199c409482993ce16f42c68e8d105138264cc8e7512ad3326298835481d33fbc0744785844a211a31cc547114903a6074878514be296c530835d132e18e469f8fb512a91e16074878525c2018a5eac01907662f523c2c0e919921e14543835d134634fc4ae8c25044a32cc33a8a828f0b00640748cc906ba30bc53589a107663ee43c283671eee2312664c0e914fa309433a90b281d303a462fca5f14b62ede6178a60971f026c15a4b138b1a2f2a527c6d714f9292652789e881d30ddc52480e914d630bc53640e981d20df6979806281d3140c1bb8a49149e03a436b8a830be22b5c33a865108ae0a042ab858d0e020e541be86ad1f2a2eda409c019170a1c1c2c086fb0df20f0c1e2858d09ce155c22b8b13092903a652785031f4e204c1ff82211d1a2a1c50f8b8f1c2e146c110810725ca268c1128ff112ba330c8ee900f01d241a25dbc311062646944d14b8f8cb245a4346895d05c6403c15b891d010208e40be8edd1345293e4f68c2f13dd292653389e9149229e400c8ad708c2115c33a85f10ca2140c7bf8557200e05f42c683ff122e1c041e291391e79292653e8f4f1f8d291e16c821d18be4aea4f0ce691c1249da45dce8d14b90dde1bb86d18cce1c1471f869b00321bec72b86f88acf4d0c69e435d80320d721bbc6d1171e0ddc52385671492140c5274377971e1b442b389e11dca22ec50a8a5b14ba297c0bd8377003232cc1108cc9176e0dfa45dcee50da22e3c2b389e10e0622ec71a4ee58da22e3c2b38ee5081a45b486b8ee59dca2e3a4f0c6d1171e159c7ba89e08acf1b0496e85f10ace076479c86be971f3b9c5c74f7f8cea17c49358eb6971f018c87b8063171e42f2664c31106260ce44cb4b8f80c642dc6648b8e978b3ecc7bf4b8f881a4412368c6d1171e1c0c62f8ad70da22e3c2808bc5149e291a5e2c6d1171e1c0c62f86b91eea41cc327867b1f1a22ec5e28a149177297452d88bb14bd41ce8398b8e9f1b3e346648f8d21ae29aa664c40d21ae33227c6cee5171d3dd64f490bf13c52e3e3688b8f0cea2b5c35c8d0121393b9e9718e6d9a022b5a62fc3f90aca39b2527ca4d149e2944659822118be26542a38f751171317e1b98f8d068122ee00c862d14ae32cc11088bb0b16296426b865f1dce338432c82e312aa325c88082b7072a07740478c5f056212fc79e4c5f8ca6193c14086bb1c821c944cb48bb8b06153c48888bb02fa0694083810d06c6265a368cc5f0da21b7c61350bf881a449c4f64ee5a266299a5e2c01906ee24bc5e28ee503da162a62fc6d10dc22e3c2f8867515ae1afc68090be971f018c87b80630da242f40318425216e103462f8b8f22db33245354b8fa32610348b6817d20562e3a8c9ca871f8e2a02664d02b14d12e3e48c858309ea29cc26b8ccc8da33fbc6648d01171e294c5288a4d0c721b4436592e3149d2e3e6648d0125c62e3c03190bd21ae42da8b6c40d224d))) (q (q (ReplayFast.packedGroup 6 0x7742db50c393120e6c4c849d58d521b2c19689d48cd319a47e950bfa13e0aca85ec41d1cd52ba605c80c304011e8e3d186d115d142de180816ca1573b4c786509d8bee3112574d0ab15d13ece0a9936495d342747d98ae8a1670c041468f9ca13b3ecc317863d1df22a12845c5770dc5420e1d391ba843b087432950738a1a16bc1d5506f816a02e42db50698d8a141c35f50538d8a03a467350518786031a826c04b056d41161dc83bb018d410635e834f0a753dfe0988f7e8ed712543b58498a05f14cc61045d38e22174c34d50218dbe1a727f8c6b90a6e189a7e2cbf90a553ece3d18aed84be24122d2c0552291076e2d285af03b51e8e3678aed0c7a1e8a7d8cfb9098e30927cac4c705aa031a7c6c321074e410485241f583ea02aa7bfc12500553dde16982d50f513dd609180189ed30e9c1b290ce979b3bb45e64a5182a62942093c23f024d2bb6367806315da18fc3d1cef90f453d6e52d8c4495db4bcc5764f4f9c0e308a574cef915d12bb677c8aec9e7b0ba46d84d359a6a19d42f88c8b0ca13cde276900f23d6330c02a90c28be7143c2f94f3581ea04d2783c46501393bbe23681849dcb0ea45f148bb8b1222ea759c5f11a953a9e3328f189c13140c0be8f689bdf11b43274dcd85fa25948054d558b123bba3d1c00d14fe1e8c54443678cee19e4063435d8e0a199c1b38718801b003429f835c875b0eb438c4a47875a3ee4612912510b12786283857923690d76460876706b9245e1ba8ad2918323041ae8a1f1b9a0f32460c35d118228647468dee91833b9448b835d11820f3474683951aaa230a181c3030355245e48b81a102ae3a9c0ff491786ba3a9c48b890b122a246e3828dce922f00341ae851b8b0e1b141d1437d84be4bc21b3ca4713c10d76006853f1d660d9c1be851b150e246c1ae8f071341146e28d8eb3122e0d7461788c7134604341998d3f1c110d9e1d98367125d0d761ae8eb29bf314142f9491786fa37e448b4f07a68e23126c6c5ad1b190bce17982ff018d341e05b8d069d670df40068ea70a8207fa658c6750e01328e05c80c303f530362d980c6980f3034651847508e6301a651cca308f2302a606cc0d196211dc6524e57a48e06f21becbd506f92f6e2f890f490532f6c661437d86fa14fc006437d86fa3b944144a4fa1ba403a414ceb31d4e00342c38505149e20a472b85291e0e1b5c4d191b512b93c1e6618ee99d06360a72bc5051be6351c52d85871cad20a675386d710513b962a0800c9c1338244d14ee384f609dc07080769d67003409793489d4f14f40064e578d8a14ac35f83ff22353826112895c801b2f5400642f986120be26fcc91d185e246a6f7cc6f1435006600c8f06987b006461e4deb80323f126e3c0191b8d379e00c8ee8988b00646224ddd803237725fcc01917f1261e00c8986823f006408f488f8032223a602c01918092b6e00c8ada976b00645da492f803224ba5e8c01917a12b4e00c8ad29bb700646f547a580321e9216fc01905bd1dce00c87728e7f006439f45f3803217ca2cbc0190b2d002e00c800a9afb00646be40578032015a68fc0191e69347600c929681d7006407540ab803202aa0a4c0190291339e00c920a99a70064998483b803220ea664c0192041331600c8d1e85f3006417c4ca180324b2264dc0192585317e00c92ce97c7006489d42f580320bd21dac01907692f8600c8f5a97a700649494bc5803245c23ffc0190ffd2ede00c9240950300648294a7b8032331253cc019242529c600c922894cf006491943a980320ea218ec0190639139e00c84e689d700642754a5b803247d252cc0192329294600c91ae949b00648964a49803244ba4f2c0191f61267600c8dda932f006479e49858032334a183c019060d255e00c8eb292330064771491380323a9a434c0191a3908de00c8df8821f006411b40c78032031a015c019005503a600c8ce6801b0064074800d0cce37ba006c00d142a043c4898c5e821f043c0068c5e821f043c074400d801a1c0c0748321077a40c41b58cc88cdb0a34888410f8e064722006c66d12ae21a400680e9021e2a1c48e891913463fc45be8daf02f629b44aac57b1785246618d8b8712ba0f3e14683ce821f003407489191236420c4d083bd222a12c40bd88c5021e069248ccc2f0cdb286453e800d122e420c4ce8a7b170e19b2434c95510d22462414c829150d003600685890b06265c4c28a8714a6415453b902b0f5a379c5414985801a16242c1899701d24504617879b200e29aa006c985001a255e50e8c2f143d00364c2895513ca255c543800d14ed244619083bd1bd90036074914114da140c488800d1345255e4c2895513ca30bc53a80e9228229ac281900707fe2f84746858d12ae2a024c2c95501d227948a08a7d14f6299c2818a7101d2401c1ff8be1208a26124f2c95501d245044cb89e5150e294c82a8a7714da135c281902b1df62a0c040851d020e41447bf49e581d245046178a5114d62f148d1806313420ef48bb499781d2450453e8a7b14e2293453380e9208a20c44c2ca790b1a255e33a903692ab1c1c8e480e8923329ec53891071499244628c83ff1222444c4ae400da05e00341c1cb8712b9003604d800d051a48dc6508e070de63b02074c0e91b0e3fbc1c147758eea15c2489d16f14b124467788cc29177) (ReplayFast.packedGroup 6 0xdba91bd23714853a5e9398e96a4eb092c34d5265a4ca2542939c5c1170e0bba91bca3f246e28b2932c90f1f96289292cc67b0c9d239e06d804b0cc1233646688e69eff13043ba44b194a2098490c823f045e350c09a919f0961294611f822f06321b1c62283570bee29422e4cf7f1a8512c63638319188a40641b885c926790a262cb8650820b0c6412284b1086a053c92c825d004e047428881050512417a37ace070dea00aa92cc12706321b1c21a82592139491e82f924d0add1e96015846d0f4937be7038def00553d3e09281311e9d0f0e1e1825d06a549062f1861c8aeb1b7c2ba4d87898e2b425e6cd2306321b1c5e649538cb645a2209c4db0825075e4a985ad03ae32c21aec7050cce361c1ae86f89e0f04c47838f7ea47708847ee523988be119c56852379482333c5124cc192321c5a507c529141d32ee29e842497632ec465d84511981206e4778ab9159e206c49b5235813200aa919c8f51e9622da8cfcec5043a00a48cf5229941600aa911cae92075486e762821d07ee10ec5684cb988a6115465c479b91e6196c47b4513832215f4289846d0ae51dbe3cd876ea4330d0490bc5f70deb1bd47db5215816e02e433f519f8bee467a909c2d5061d48163028aea997f2ec4660844b197d47d68fa8ab9080e102c54c51f58812102c5474c4199ba3102476c62d11e918f68fa863f0c7a23b28fecd410aa108762208fd71d8a031410e4f8fa44a17c43328f8e9e0f105c7838e5ca33f47f43274783804e15e42368782985719ec8cf45758d8e16b46158de70aea11b4323831d0d7d43f614a802ca13b381c6224fb788ca19527c1c4bf0ca53a5e74b8ae29e9f14147a74f47836e126a74bcab1152a2b7c6678ae086a30d446598acf1b5e2ae254bc46b1d2d208e54b8822994f24ec4798abd10362b5255bcaf115b22bd47018ae2952f3f2454d90a31275208e49f8fcb153d0dbe54e8f4715d60d862068abe86a32b546d78abc867324f455f8ad9103623d2122c36f048a1b1c94c8361063209941ab8153045e42747db424586de0d4418c86c704320d02119c3390466091487e476f952e2ada1a8cf8306de48140fb8351063214f472f8fb3004e14441ab936704be48621a8d29f06de0c647c1920506a20d5c94d889b0a861b1c12f853d0ede208c2ed8ba1194d0d4638a83e103f207dc1a891d4a40b3e0c1b7853d0a8a0c6494c8fb304c20d5a7c1c36f1f064812907c4651c8d481690283190d8e0d8494c822f188a0dc62fb83710aa1481618c83612536352c0928e06a17f1c4c85f4ca780c6329c7e39204a417420457148bd917a23242c788be9a6f14a469b52059aae2a125cac4890c9a0aca467c8cf172948062f885f3a03e17cc01551ff9d8a3f5c7874c47804e10aa620ca8714a6135c53b4bb5976a0f82473c8c51172135c45f48cf988e114462048cd919e239c26a88cca3a347445cd51f591ea18ec477433b863a0cea467c4d309b6233a8e9c585093532be8e986150c2e32ba8e9cc7b0c2632128e8cc7b089631fa016c02d0ca147267038650a35f014c2155153804e007c09a501b816e03040fe4ca7950e29845418a7d199e294a2ecc031005e000a291c5d90a452e868d78ca708aa113c5d04ca7975211446534ffba2a647225f2cbe51ff6406c5d251c9975232d42258cac86773dfc19d51c389a62a727fdcffb08862e828dfc2211965283e0298a0f004e04d28d7ccb5174a114c6524821a30a20846a951a58816468e28c86ab0bfd468641d8a5b1a95215e1ca885689b3100c26c4d559b5e401c0838d54a337034c03651959bb61a828c9c3ff171945560968123107520a6414900e91af0afc6b148818e0a45521c9c8810726235a861d0c3139130362da8c0c8eef1ddc4ab5113801a298a4b2c965056d3dde20e860e82e73c54889817285130c6c14442d185a23dda686c4ed1a193c862be8f2087ab0b4c1ea44638af6118a662c0b9198945e638792f69adf039c6b74a7f801a29fa899c5ed22652fce03d8bf29a8f14246a34fed82de06e429381368c6f18dc32840b3812202ca09ec57b0279397e18c93649c9f0b0472744ef818213ba56dc50d15b502be22580ae8efb0b8c3be4773803a1dca4e6c4551399204e2c68812978b14bc37c43c182a63eda1dfc3c1077e031a1b8c371063a2f121dac7a30dad096e72f85b30769087e12d821e9aab0ffc6aa4bc5978a00947db428986e23fb4916421f8512087a8bbc1070d3145c60c9916d0ae21af491c516d832615ca2d0c5a11bb50d0619c823f045e43f219cc339068204ac18e433f863e0cfa87ec31f063a0cea85fd0210eca2ed43514f1d883a3c726fcd0bf05612ef689180ba976717a487e47c18d8a37e22ecc7c10bb22ecc2278bbca2a748045d2844d195141a628285790ada15cc83485af26a9452637b911c925f0e544975147826e000a6eac7111ba92a5e2038a96a27709941388356a2671064304512fa3c604d2896c093093103fe07f8354a1ef00ac41d9172868f09fc1a382788f47449c3d14fc5883643da78ec5871e3a183c0918fc4a24f1b0c2f58ecf1cd643347a290f1223a347468f83ef06422f02892d035223b43c4121802aa22717b42f78f7e93ab1b5477c89d4a20b10647ad50f78bd2108c8294fc5a4561b0c30486b91f89435e3618644a19b1b0c2f591eca193)) (q (ReplayFast.packedGroup 6 0x3ede90a921299b713d4620806319b531066208ae323862a1a6c3ced908ce361a7d9c05104991d1619187449f03196474f43c386420f0a7b3c3670ca1370e1458e2a8a2314446e14f4f812a0d7a444c02f11113cd62c2881b082e1194155849a84a30b241284f278d7a3112783c64b0d3d3bb60728dea9dab43ec5e68ec7882e11949ae4eb18bf2194273cc7051d8d39c62c480971ffd39861458b8e9c5f09341098e2e9cbf381c0c789629b0f361c3274e4388ca00aa643c22d04763dd44c3411d823a321a6bac18d2391321e6ba86b9190d04762c4811d1daa35d208ec191023938e68ee8465046538ae2be86f7202d383e7df86009bbf118425d935c9b9703a48084db583da078404d82fd20163e7414380c708c247748f58be1170a43426cbcb850ca20a4c0154d7588ce475a643c58908ce4054643819122e2416a691cd81033d346e71c92ad00ad2f365e68bb699ff089415043bf851a198404c8093103629345f19079077e04c4230865299bb0a0497a4cd386222f461108a0e8d2b0a3440d92571d920e3c34a8bd088bf119c2bd850d08be359c76c81d919a6126404980c70b2e372a669c6931b96371a653c09908552f361498be2956f15ec2338f270d6a1acc2b68eb1202a076433585971b8e44b239fc467030a418435c873e94b31c147b34a5188ae0a0432a485790ae1a2a523c7070b4f10cc09886f90df6169c8284a0f9d92279685c816c92d717c467348e78aa63402447c28123cd21f61ca90fe90a70d9456948238bc6196c30e44918bf612422fac6c122e5087e2fa821e903717dc7db4807804238aa059c589016519c63388a58843f0c9c10f479b948e42920edc5b503b51cfe8328e4320ad1c960628d748cd3068443e42f183420bc231bc8530df917ce14680db0632239c00d801f0d32174c35d90711e21174e0c28eb508dd16561148d2901b227922c5c6c51f0115d61468ec120f20d9c01644b18e264bba248c40d0812444a21ac50719cd108e7c58e0f0837196493543c384b225aa1e0c5eb0caa19a493e40678aee362403343a38c9e15943804373864237b21b7c6b922aa4b4a1b1c423083646821afc587003604b472b435da3c62eea1a8c5f300561af421e853a80cf15dc03343418e124bba19fc29314f1038607082b6867b0a3431b431b9b6a398218cc0db009e19820b4c1690a750bde35d85ed0bde0cfa152c5770add0906547808312dd08fe0e48594847349f47878295018a3f4a117c39524bd08366ef8d97041908667628fd70ca504c633e867b018d049e14084571c8d049605b82f705b237e415984910d410476233857b12c615c435c86f12029041635c864e81f3020c54940bd9562103454a402180420c64363835f04be0d5c74283c0813b18ec8d240218d8e00841b9809d068202f418d8218817b00841b98125013b00842a38021017a1b1c18d83731a4608bc916823f0e7e1afc08e872522ea03e479a8391184e1934507809c817b00842a38e79017a0c64082811d00420dcc098825d04723504122823f026a1444093411d8a7e0082082c363004102f68be80218d8e047418d8e79045e08fc62280bd0042381a05ec11d048239e411f822f0d8e0c6c622835f1a861cfc1108107017a08e407c83b51e0e381c2fb8a51020a3cd40a9888f04c20e441c6896305021934324839507760a946e3869e854b39c4152808106720d4455b433989ce346a120ce79047e0d7c18d83bd222a2f3407d835482e70a34862413d8122126a08ec11d06be049611c921901f1047608e8125027a0d7c11c80f9020a12c473c413d823a0d7c07c83b5020a05cc9a48f4f027a0902093c13501e60d541e381dd24360eaa08ec0f9023a0d7c18c83c31fbe39f438286671b8e465208ec23906be03e419c8435024e09646a1811d0de90ce607c8901067202f41da82419cf208841204339876a02f418c853d1cf2352c0068063044217843008aeb1d962b7a18ed2290139090619c881b1966329a0b9c24102e61b1c67f85eb08321084897833d0d760c74210860c86770b8c843412b85c2491a090c523001903e607c86c706324d2473c812b024208bc84e40f981f20c6c1af836f1a4608fc363822f188a0cec9168107100e08841da8a511dda17dc130819519a60e441ca82810c9219346b386df2042309c738882306b90dc63cd88f486df0d7c07c8d23067616b411f822f06361b1c77681950ae90d7649e8a9d1f96260219dc24506de041419d854303fd0cee07c835f0636348c1178807245a08fc3638c450bee0cec12090c50c920a040838221076a09141b8835d0ba63c5a1b7c35f01f2348c117922d047e1cfc18d8807218a041c12083b5048a1b1c10c86bf0676192470b858b07461b8c381836f24c91476132835886bb30ac03192370a3a481466f897c82630c647d9835681f34d24092835f06ba0c6411c8245020a454c73c823f14a204d47d9825d01f20d54926821d0a75049618c93491a9604940988e06985747d482a46aba01a2bba2e4c25904ba43f21aec2390d8e0d741af86ab017a34e400686c7063208641af83b51856352c2fc85c89857109427a806323ea333466e920b15391aae1af853d0d8e0c6410c87071856168c22085452032397a1b0c3611539147630186ab0bc6147455e4e978d7217dc214852a8aeb15d4844436f9d2e) (ReplayFast.packedGroup 6 0x345c2c6891314ce301c10b827e94d70b2c1b28bd51ed2420c42c8291263a29ac32784b31f1a244c3bd80d91b7929ae43f92151b79299e54d8a9d1fea2a7a52fc321214a0e9c8ab92f88f03450c4a344b38d7215b47c642cb859612ca166c29f05dd0b2e852885906420b3432691ab0dba0e9c1b291fb059512ce1908365074e0d5416686dd10b2193419090a522be40fa166c8590c960d9414890a5074e0f845e9830905be12cc1b283a7214a0de40d886e316c22d745ad8b5316be1a0c16644b3874e0d9485283e1039a0be423584bd10b20a4418482df20e90b3616684b31b821b9c3c04a4983da031a50ec1e30c150c760158e19063927b68d488f693ab1c4c34e43398ef60ce483749a18d861c24678483b877a4454888818d240a0a4c41d49678d8643da41dc83b227e2eda19ec33d076a2a1a462c5eb1fd21b0c39f828d1d8206149078be3149a38cc788907919d225aa19ec9670a8e231218cc5eb00460a34307833d02c60c624b3c9671f5e2874769854314ea26844f681571f5e0c847f78a891e5629ac8e081fe93430c4c29f916314bd259e01089a08fe30884767469f86d6433a323c6c31f8a3a0230fc871054116c66ca89a288df2a2c50f839b13dd0fee1468e5882a31fc41fd815108de39ac76784c100aa0f0434f90491eae4a544ea41518fe2054434f86470c16182402a83fb0c3d0a968a7898c82a33b3c0a882a50b622e241fd91491d9e05444b38e9513ab09841ac85a18b422e0a4b3cecf02a2158c15285b117120fec4b345d98bb201b24b3d0892239168635d8dab249d05462f5860b0b420fec260911d1bb609b40a892508b430fec2f58e6b0ca201545248f56854b1fc438886a30d3636dc26086470c12182c7e980551dda168415282311bcd08567ab869c82031afc10a81011a391fc625a8e6b1fa63b3c02a83ed0bd6187e3618a668b631c143bf8667097e39ac34d869d1fa616c464d452380be01fc2548d8e852b0af45e3421384be189c1f58ddb0b4a339a0f1c2130b061c447568ef51cc6007c02a8051009a3c8468681ef03c61c4478b912d0b2e3b42109d0af0426008429182951d5a02dc06080c50fe2187c36f84f70176398c4a18c390036348c3a94523a15e148c439c6d10175148e1488e79004242bc10982211cc6250c7d98c39003e011c79088730dbe161c89692d10da215444ea8de30a4645ec5f086df2042259c136923c9bc73f5c73f869a93ab00844ea8a6118563f7453e48738426008461c8fb31e42398c023801f215e250c1488e7904421d4c0e6887307121c6478d8de30cca3f5c29189d514da2a2c7958a769bc7084c43981cd0d3e3c641308de3135d3c6e1258e1117c2244c32784b71e321ae478d4e79a15e162473c8dc7177a06243a98e629cf339c473c80bb1cc544b632592749d5b084c14a8f5726a1398e10980210499223e78886bb03091f9e356888f0fcd1c9672387251ea939260c88feb0d6e0e422fac2251cc5147e28f82a087fb0adc7328e48866b24041fe410fa3c63cfc08783350be9361625084731b0932e60188eac8f3b03546b0879d052e11c406b4485890a1b8a5d8c28705692eae5d88cb9175e113c5d54bad8b964a441524a5588aa11245d64491801a29fc2488a549fcb3f940de4c478036311a7e1ca0b08dd221636f81bd039a3b6a43fc4bb0cfd0e4e43f88851f860e4a62dd30311190e8664f8c93183e0e8462d5105804a006c12650fd98f612bc6404eeb9dee36cc159450f8a1e48fc29d84bf0b6d09667758075847a0bf412c8dcd20ae09d43a2807484b3096436185eb1ea23fa48824fe5839a26ba7c5c4bb15a123fe36088fe9dd73bac0fc878d1ea103fe07f86be91ff1c0c6784511864a1442120c5eb21fa183a03ac075243103e67868a0c80cf3c7c36181f10a86226c896853d0a8a368c09b919500ce0c847f28f8c80cf090403380f88483247449d893d127e248431a865b1f1503e607c80a5000503e612088ff0a0603e44bc48ffa436020c47f88d0a43723fc44651958b021b0c7e04f1fa1e21b0c2f591951e3d2076878881d243344cc0154f1fa1e23b3c866921d1a3a39aa5efc503200e16ec2ab83ff17bd3c3e78f8f0ea4173b1c6ee52058842183a896c5e92242097c31384c5238644b417c51c384be17a43618c910c4e4a9c88e83eb1cd53f962f5915e97b3136c5ec4fab9f5640d42f486c104be3f9464891a187d644728cac32122fb18243058055188943f68a590fca2eb371c24e51558832108452d4eef94e212620b9c5f71dde05ca8a9c4570ca9454655e8115127536e60bd8db8a28725bc08a88f8a27b374c1f0512f844a4622896c3b1222705541ac428986420c047508ec91e220a3404783bb21720a22561c3211d9219b478883b9217215d417f8ac2a17317dc0c68e07130e0254330509d91f204344465087861641960f2871503f2165c2ed86a0a0b705f44de500da2a2268a09cc25f0042403479f813904f5415e1929142a0ab0fa405742d782aa074c16b5051992200aa7f0c3a51a8d3c262c3812d1fc24b4a72fc367227938861918259042a3c2471043578be210f4232835687fb397c91c4357882e0ff2095d09506ae0d64609812b1b31405e6f98a78a01b0c940798cea9fff275c31689d29fbf18c48d24ab788be2ada7e5c3211d913efe54f840d1581))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3c62544a782ae29aa115c4a7094a32143ff8c80802b0054088822a94eb0124771826f23a929ae506807694cf008409b4241848231f252fc159182929066c58c1c941b037c072827c93a71cb4697497f98fe31ec49dc4491905244e63c88f388a6320a462c44d1905223e2988c3685ef0bdc305486d96521b8a42cd19101751eb631691688f4b0e5434f42378136360428a8467202a3aa432986b90d761acc1438963046e347c15b47959b4e06f237dc19119a91a3e6f391ef005514560c7851512c519ee15b82b1012a370a338c0970842126a2c9c159063508de2c491eb046e15b228fc023118913ce7698f0a86770f4419d81aa866b0e54173c17b1e150abe19a82e714820abc50684b3879a0ebe1ca8fca874f1b9c2df43938a16261a173c0f912760b9c55e802113a6454481e8f8885cf0cd4520897f0042274c07c893b060603e41c9893a81f30abc50680f9066a29041738af112fe0ba41d38ae70042274c2798cff07960c5e1408395219503e607c809b062e0cd41578a0d14820a3440d82b30cc20b8c02a83cb072a2f8a18bc31701f30ebc07c8a9b05ce2bc457082af141a12cc0c290b9111d12ce22b87ac862f00844e984b3062e2af2259c33501f20b9c1578a0d25de1c5c2c483bf1e6a321a1d7c3a715ce19c454d43a785ce2bc419a80f915c20abc5068a41004625fc17483a724fa19641d7916b15350ebe1d3927d0cb20abc506802312fe0b9c57880f9066a290488f881b0e2e1bcc8848be309923eb21d3c281055e283419a8a4105ce2bc4011897f05d217ac28f42f99812331c32942e785f20ebc4bf82e701762b9c1d391b715790ebe157828914190e9e17380bb15ce2a0c1578a0d081600841d3923b216d0e9e2798fdc862f0cd41578a0d14820f348c6839506e623ca173c2af1c62283207cc2f9055e28342598395066a290433d8af306420e2c1c6817b073e0e7407c8ad506560c5c2ac855d0b260b9c5738373075e1fc419943178a060e9a173c33514820a0419582af141a21b43eb828d12fe13cc67f8f31065a0ccc17380370d5a0c5418b871d07ce180a33dcf79096503e61ca82af01f119c62048a828b4f0e547c986fc8743023c989437b8e9e08841e58e4105c64972157c2af072a00844e9874f04424a843d242af866a29041d0885905020f341bd82ae874319c457985a70df61c1c57087010b1a0cd4520871915e20e8401089d30e9e08845278f851535169e3388af30e322bc42d38859074219c4579867d0cf6196419a8a410042274c3a78221149e246454d8ae109ae197c3ca868f0c920b8c30582b715ce02042fe848090b300844e98313127636b40bd817d15aa3e241978abd020e068c2bc85070d3215cc4b183ff08ae11fc54d45a78502169c01089d31b261e961d08335213229022d3c2810ce22bcc32c871915e20e8401089d306f60abc3a7879504422b8415a8707011e169a3cac3a10042274c3a78221171e0ac454d82e322d50abe19a8a41074200844e9893b0e9e0f4411082e3055d0e8601083a08ecb1fc43a7467185f21d3c19a8a4107363904110867105c60a0414c82b112fd19c619a8db1148119a66d882e31b26403a259c335079a290222ed1190bfd107e764828d0d7600b220dc1950f490f862c38bbc87a704340d543b38d860f5a1d8c58f203a106c37443a193a61d3c27983b0866b0e840f483348763449c573433585f20cd401c8d2d14190cd61d88ae10742041c94d92fd157a161c282852b15060cd45798709184a3ee46b883d30ce216346a98af0866b041c94d92fd157a2a0c1d88ae1066a2b542c785bb09a6136c54d90f915e10cd61d8833515362b848408a82866b041c94d92fd157a1a6428383a1179e107c19a43b1820e4a6c1d7d2fd074f14f455e43a18042274c01c8a0d062624ec1979151072704342a088f285f300844e942cd93e61d3c4d342cb894a12ac66c42598ad24aa2120c3e708ee1d543ca808683f314a4922414b9ffe273a033c3650042052c1d983b10a8a150c0fc830b06120be40f883930a7a04dc165802103f20d9417e83b500cd07e60a583af07660d9401c81f10a7a41940fc85eb2386096401691951eaa09020fcc14b07620ebc0fc80c7059a0e4e2f8825f1cbd0b361b2814b0766151401081f10a7a41942a181370597085c1c98da2836317c484b414b83ca0d9438a8ebd210e06c401c83e105f212f4260814b076a00840fb836503e214f409b85430e2a3af40338da3042f018c60f41b183ee0d9438a8ebd007206c435e86b70d762f020d8c02106ca07c429e81370e2a3af48438e8f00720f241aa835319ee322c723825f0a8600840318c1f08ba19a41d0403986ca0b2c01c81f11d1e3e3201ccf6921063ebc166821703621624852818d03420b2c1b2832117aa3da4841885905220a4c1d383c909660f8436e81af0932126c43f8d1f007112ce10b81b10b120d942594265988232d20d8d0a5042e0634165836506423da4841931d074e3ebc0d781b1229a0ed413282cda24e018a132c4f509660f8436e82cd00e209945d08c0714a50b3665a8c0f192a0b3463844b396be0f7a01ccc9f196e303c64a803918e1085e1da83a7214a07341908bd521063da410b921522ae07f210bcfaf263a2f541b283a714be1d9453580a3210600841658f6910b20a44327924f0966) (ReplayFast.packedGroup 6 0x1d5c96285530aaa33cc63e40f181e207040048e1318fe2e6c01780cb0e6a3d0c0438c7d08e20fb443540f782e231e450680f682e3001c0d08009141a35a45cd8ccb037d043e69980cb1cdd00d626380c680233a8c6bb4007801228340038c791ad22e6c0b7801118fe494c39487890e96307463d8533186e35dc62581ad04150046087801102de001c63c8a0d1ad22e6c01a8b3d02e231ec0f287290f123944943849f21fa31f427b81b909090796004822882e312dc8fe84fc821f28346b4810e82771da4641410f9736244c003c16f0022283407b8007084e0fc42129057167a34dc9228551021e0bda09ac8cd18fd03de0b88a74800f03dc63d80091736001c63f848f09062fec63e811b918a0792003c00901ee31ec7458d2501a6112c251905700a600440b78007026a1d6c0db87331a662fea003c47120ae03dc63d8053002200245069287086231f41f180071e5e29c48d7806d17f617bc39582410e6e312c0438d770342343c61b40f780a6004459e8e1d023604ec07b82470bd2407a123c3eb23fd04ee010813a823700440298e1d167a091c08d860723c5046e506811b248609ea123c01100a638741f5802b23421dca120c0f5035a3aac1228bba828335dc61b412f825e4c14477412f8c5e23b2008c01118fe0504238853f0a8204ba0a0c541002231fc2948c790482145c0048a0d117e490c5cd803524a61ca4395874b0eba0f94208841518f6004c2fd800d0a5e23242998c810b22050461b4241941a11446b48b9a825f14a463c81070012283423c8bfb1fb61c845cd812f08a2224c43288c68023002450680110a52090471e84f509ee47cc6408d210ce63e5c2a08e7d117909060088a0d096a13da114cd3300da2fec06882ad18e900460b7801083cb0fa42548ff91a6500462c28529002106e66b787131c1900469a98b3d0022404c81d4011896a3d1c694400983ca2e6c5068157002231fc2ed800903fa073c61b8159182a07fc59e8e83048a3fb477940098342004463f85db03ca055c59e8229035a06e4625824718f2404c0048bfb03ca2e6c01780cb002231fc5068d0909fa320425a8240848f176c2948d1123fa1fdc7744229802231fc2ed81e517362cf460a8159186e359411482471c2240a481d424783ca2e6c0048bfb005e032c0088c7f096e12d463d8c7d118a1d42114c01118fe055c59e80418bb601020f2c01118fe055c5068b3d19ea19cc2ed8f53002a010602081c390de1542020c5db1a823ba427a870f19e100562ed81fd03fe45ec74190e1171500260088c7f0082005404b80091a262e6a004c01118fe00542438c7d08e201040d78c4b036e305407781bb03422cf40ac8c371aca0f54298928507be320463b8c750956155415f80d1001100560e18041036e30540dd801118fe283459e8015173600c460b8c7b09ee13d425a84bb1cca31f46428c8318ea184c63541c3802206fe2ed8c7e8083004463f8157141a01042ed81fc808300545cd8059002231fc6778c7902ae06fc0e681d303a2073c6258c8118ee30dc03d8159182a0ab43918c7508e2121c06882bf18fa0f9c255873d0ea900560ab8fda802300440e18157141a00542ea81fc8023055c50681c3002a00440fd401583a2444a008cb3d141a055c0e1801103ca02fa008c1c3008231ec02f801502ae28340fe81ff037e07340e981d10792312c6408c7700f600443b08e67052e235c63a4011808231ec5068157038607f40e78c37039a312c03d81d118ee06fc69481ff2036128c02f801509922cf45cd91d101a6056460a87231aba3a242388d2b045231d472782bf190a363c33f8d8b0021070e0208c7b094600542648157141a06dc0d781bb182a312c0e18b9b23a205640188c37039e091c101825707ab07142988c8084af2e6c03d8b3d250a0f7c63b8c75057e2582123c01503762cf46ff41c382ae3f6c00a40f9990631ec251805f18ea06bc625807b03761a2407c83d918ee070c15f879c81f32cf43714041802a055c7ed80150992055c5068b3d1736010407c8c150e4606dc02582471d8a122c37185dd03fe17c412292c6848f012c0db8723092a149c3da8d9b1ca903e607c8b9a83f3261413e4041802a010460a80f982b203ce2998c3680830fac0ab81b71aba14a48d78247026d0056020801518f230dc0ab8a0d167a49840108c9114ea07e452f8b9a8083010400a8c7917f6055c82b80f3182a00dc12b81a119061e8c1f789851b3a150c2998c7b07aa11248ad8eaf01f231f42608cae87df2fec00a8c79008203cc12b81a1182a00dc82b8353064614cc1eacc83141a31ec2248eaf18fa29c40248b9b1c2a32bc16a84c11bed095e60a81cf02ae28346e981fb0a8614f494d8da30f46320a0afcb9b005e014c26483ef07e20fb41f58c2318fa31ec8e8932302bd03ce00a8c7902ae008407981f88083005463c8e0b04f9005600a803b889e320a00acbfb002a01041718b9b00b211e401d80cf02ae08ac12b8e290e561ccc39685b90e6e1e8466b87af09c6068414b86811ba60f540df8c77250249c41504041802a2e6c63a8bfb13a611e439c87990f3e1ebc6b6829b190a31cc325845b18f900565fd84a7008e01146338c15190617f423c803b02ae28348ea822b0ffe1d7c3c38041002a10523ffc479019e055c39c879f19ae13840d081a30b72)) (q (ReplayFast.packedGroup 6 0x31e4479803b1902001c60a8015173600c40098009050a021201dc52f0025004600a8b9b0026004463e8007182a283459e803b18fe12dc01f8c3700822fec065852f190212ac0e4808502861d34625875701ed0106247804f015500fe0098cfd096e001c60a8015173600c40088c7d00fe002450681cf0a7237dc64082b9095600fc63b81cb0f5203ac63a80d11abd00fe00984b7002a07e201dc01301e6002400a8b9b190611540038c150062034c03687290e961cb42648013141a08146bb81c91896320426180871bd5005600a8c7f002200240bb8e0b1fb631e46038497007622e200ac013000e176c0bb8e0b182e005467c4013800e2cf401f805f002602840b08cf50081028663d8b9b118a001c60a8031002231f463d80092641004e63d801118fa001c60a800918fe25fc943875b0e66004c5cd80312335004e02f81a101fa2fec4bf8013035e06ec3938a0d1be9004e02f81a101fa2fec0dd8c7f007e2cf400980d301aa2e6c63a83df1a4d004e0088c7d18f64a1c3ad873300be068407e8bfb037606bc63f803f000e30540048a0d24122e6c3938d27002611c405082fd01f1004e01f801118fa31ec943805f034203f45fd8d8b0f3e1e2c3cb81af189631fc0e784a92012138c64080131905017e01f8c7b002231f40038c150012029c63f805f1a2e2e6c8e8803101a6040202fc0a718fe00fc0e78c7b002231f45068b3d0b72017c0b080ad17f6033c23a893b1a0902b65c980bf09263f3202fc0a718fe004463e8c7b09522e6c8e8805e814f176c01f81cf141a05940fe405f802231f40038c15001200c406980f100da31e439987a109c211c423a8c0117f500fe01f801118fa31ec1f484a900be30643a6405f802231f463d8c3700be0fa42548439000e30540768009141a1cc498a8c8118ee21a40a6405f800e3054004878f1a4a051201fc007182a30dc0088c7d18f612a400480ad18fe017c63c847717f61d045cd8f97007e39443c7875b1a4a1ccc053820480bf31ec0878bfb00be004463e80090235043e61b80ad18fe11c459e8cef0376382c2ed901309e902b6238801118fa283423a847317f631e40278c011af22dfc0d08c4b015a034c02f40ad8382001c60a80ed18f6004463e80ad0e9a35ec3ab852303020ae42aa8c8103a6255c2638c8505820b1c63a82a918e502b60e08007182a002410240ab896e38f427c848d013d004e50686890d0631d47ca8c848023004c5fd8011096a121c5464011802231fa043c0c118fe2e6c0698059141a07e463b81c704fa08ac4ce928118e500460088c79001202ac3949253173605dc04340ab802231e43c4874b183a31ec29780851901021e0098fdb17f5004e0088c79000e30540438177002631ec0558c7f01fa033c23c8c1d0946110c0d081a31b16312c3cf8779059d02ae0bb84b50bb640ec5468015971a47f2009c013019e043c63f4013810e28340bb8f530a6630dc2978c81097a00440038c15002606840d180151896046463f40878102004463c80091736032c043852f19020214692872f0275021e5cd801118f2001c60a800918f63e5c2ec87290f121d2c72880ad21fa0814447401381fa001c60a801118f200fc60b852f08e2320405580868023004c0088bfa826b29341c84119894a050a087c4bd1d8a176c482903a8203379403640fd98fe033c0038c15006e00240808b9b01fa31f470f8f4281fb004407e41019c1603f663f8c790012332c5cd810101fa31ea080ccd714821ce207ec0cf000e305401b80090a5e14cc6408c37010a03b43a687370e8e335c043811918f211c428b80491c7502ae39c8d7b010b001c60a80090a66043a009ca0d0912013c3c683ed001221ac7978d1b0a8214fc2928bbd263e04d2008c007182a002400980110a5e14cc6408c3703920814692872f1a66017a009c01318fe12d42418a8c8027004c02fce0b1735004e067810118f6128c0038c15006e0fb40048e8b00da1d243ac87290e561ccc3c487370f4210c40098141186e14c4640805f189607140d184591fa2021c042817f0a2e154c238829706f2452c2128e270471017e1f68c7b0202033c0048007182a00dc03687330f42128c39487890862004c0a08c3703aa14c4640805f00f228340af84c1018e02ac15c80fd18ed057e63d84a30012001c60a8037019e01b43948789086e05366578c82828300247458d250946001c60a8a0d1aee4c543988c4b18ee320416f825910d20b4c2388c851bd231d2080c4c91c164742008c52f1d8a0fb40038c150012283464081011896057c0088471090612240248c7f17f601dc01b81a3019e1504043842b0e7244946bd814d0281040625e8ec5141a2cf40b88d011eb2154c2f88101036e31fc27b9035197506de0038c15001228342528533186e08fc26e814317f606bc3c64171897a120c2448c7f17f6033c25280f3028701e40038c150012283407681c902860ae46f54011973614bc0038c1500620024625815f08e2120c2448c7f03722fec0678c3703460044043415f9d8a17c46808b91269d043e9448c3681ef15547e840f1a4a636ec6c24007800e03c42a2853d14cd03c607881b717f503c607b8b9b005e05c463c80530342001c00481ad189603c461b85db18fe057c0dc810f08e221aa0dcc53323a103c600481c101e2173c6408d770e9a) (ReplayFast.packedGroup 6 0x52c0d78ca286730ce4455832906ae42bc4574357865214fc16b809d114d0cee4568357067622ba1abc37d03020d5c4598bd905ad0d5e1ab818106fb150c194435786520d5c8b788a286af30a4194433ba15e0ca219cc329184e42bc38181f886530ed4458431d8c76102430242d7842a0c7446382d7058d0c763d185fb06390c7e336851e863b00346ab88c885af0b5c46387a305ae1b5c46342d79f5e0b5c4438021010e0c744528321042a0dac1128cb3118617c40d88ceb0a6e408a18ec88705ef1d3c112821485af3fbc45a8021119212cc452839b05a70dec04342cf8b1e1bba163d0af0679052e0e6814a8583162433842b983a20b5a156c5f907850a3e2838782850b039c93f422d86d21d1210fc22d043d096e1da89d6800b19dc0024259899613620b4c1690aa10496170812484af17ac74b4249a3b23cda0cecdfd0339091e36284348483044485d423f821a069211cd27d046b0a0466f422b87361f9a114c2210675085689381e484171b0c8be4205943e0ba44ae41fd86421b0c87881fb8bd645f20fcd0f106d61b0c2f591d91d9e39ac08c8fab0b921c941f6905083cb079485781fa83cb07e450c81e51f5e29f20fdc1e514f907e60fc833d1da60c845c38ec912b107e64f48f5d14fd079677c8a7e81ff03fc76741c3a1b610242f08422837306e40ea89c6837306e40e141d59f5e070a0e7d0451f95070e0f281c3138a07544e181cf2496270431d899a83cb079436b8fef138d07960f283cd132107560ea87a3138e42bc4e28635133507960e783951f96430a0eac1e503aa07e44e091d9039d07e64cd902b081600c429f81e483eb46fc1df41e59f8e271a0e7c99b039e070c4e281e5138618d44c88945076a271c29f803103ea270473583ff03f2254c4e441f9876a271c38181c3138a26444a29007136a249c8b441f583ca3f7c4e141e583ca0ed44e386750e060df441541e5a54a073c33289c513220ed44e3894506d63d2c1ca90cf2185075685789c4839f0ed47d789c6838b0dac7d541c3876a42bc4e341c1a146294485041bf8d8a14141ab896a83732f5487541b786ca097c6e641b399324cba053c0a70631068e0e181fe8327176c77441818302064c503802119ca26220c9c021131206040c980310a8e4624454418184423b3c0c041938a7e0ed4503418194060604503906713cd06064f38a03215e281431d853f234a00c20bfcb0f029b2dc42238b6a8027004c7128f330b3e1c1c81884330aee07ac7bf81f480273ccc0a6801309823a3a0b0c7a30076057c0b082ae82e322344a3811112dd0586088812e82bf1e8c55d414d80423894799859f0e0e40c421985210aee07ec3ba80e501be036432582b30dc61ad43618bad004a006c1268346829706bc3bb41458f460aba0a1c66713ae11c415789cf02864c9481541438cce00ec4eb81450b16050a0a2c9cf265623020a1c9d70cbe271a0a0c10d1269021e04383b51fde227a043c1411f5e150c04341419b4a2282050cd810a0e1a64050896282771c1c613411d928e25bc3c08e92823700844d14119a45e182a087c5ed0c1903c686b80f08203234495a888281e31b0c07885eb064245cc8af85d31e3d03c62f586090bd6182c2f581010b3614f428680f082031c442f583c11e8a3ab207fc21524f903f64a5898307362542046c08d0a1a41b2079c28f21d1023639f80f30e22047436e808d052603f40278de712c606541c4831c81fb15ec233808d22e2126407cc2911b8d03ce079808c81ef1b8c35b838a811b15ec23387ab0d2e1b2432a86530836064c35c866b0b2e371c2b6808d067103ce233857b0dc615ec35a916d0ada03cc07b877a81e71ad42bd856d22da03cc07bc4e909e2267461e869c81e71ad48eb873f0af637246de40f18aee15b476c8f2c81db368c8a340cf997e295465e844d175d02fe2b58ce8815b49b42e040ab847a0c62053c5eb030a08d4124832908da00aa050c04b01ea06cc09940879122226404388952102224a043c0870142226405388971e5645bc45040a78af6313a050c89d11323b2c4494087913e1e8c36b889e810b0884020406da3ba119471c83371cc20c7a02fc5031aa901062c4809b0f2a2e3a01fc029003e093201dc633029500c601d804100be00844d5803b007e25b4857836b155e00c4925825f1556211c110827705c6443c9514031807642bc557802113560f2401f896d155a00c48ec8aaa80bf017c559803b0e06309c01d405f807e25b40368a2900be0e541cd8fcb13ed01b67d7803a80bf00844d5803b00be0dac1e586eb05c61aa4366832d155a0884953405f807600fc4b686590f2224ac557403f807e28a402f8ab10f461b4c6ab86cb15664b84556405f807e01067d78a28807f0f2401f89f706420104360805f155e0ba4010836b13560f2c1ca869f06a62ab40188aab0bd603fc76780711cd5017e857804195621e8c6ab8ab3004226ac7da8aab007e27dc1de8719155e1b4c8b486cb0cb24484556403f807e1d3c11082251d9e2aaa01fc021135500ee1da8ab0806328a43168847044208944b68e8d156200c44fb8321141d00c67b08fef156500565568ab3155e00c44b68015208e2ac2018c02124d226aa00acaad0cb61b348219178802724642cf8f3305c22efa008c25b209d002605b82d51bb1001e00a8b9b0022))) (q (q (ReplayFast.packedGroup 6 0xb5a028c0350a52150400f80db06460c9435d8655005648fc21d843d0a7a193c0108035008a041c188813325de14fc297853300a2014c56286f31ea2003402b80e117420d0c13c82a9076a033a02bc00d052e0a9c155806302462e845d588cf0686016c0e386d71882336c6668c8d1822336464e82cb057a3a72029c02101b61aec1918325006a007c022864f0a7a1954015813325de014491f85330a7e161c21e828706421b141f0851b1de6014c11091df00ae047c091c2710a39047e5d5811f076a1aaa08fc3b5055e39dc1664057876a27bc4d18a1f08de0dea029c72324a9014634984f4808b390c0158541074a105c8ee401f806a1b140298051009614f400f858523a6127423083fc803f14fc01a804b0c82008406d8321006a014c02886bb11aa012c094812d00ae0ed429e8045003e0c4417c811f1a02061a08fc1070d8a193c81980cf8cb205241978ad70286269a02bc53d0af24b5429f86410292075c6c6403581b60c9419183210d7614f4067811f006a048c834853f0d324b5487180570a5e0ad45c88f5f0c961c043208149a0161c5a091c03501b61aec28280cf09ca340432784c50cb214f4190811f1fc6007c01085410a7e11043108ee709ea048c1da8c41047605240db82c30b8218ec56f41498d160b74618412385f20794617833c806b033c11d80db0d76033c00f850509ca048c0ac82870a7e1504190811f0a7a00841da814901162e4c02782f9030e193c8fb8be5068a00d429d4187a552092c802834517c9056632889b30ca9052606780db0642047c2a0853d201607fa091c0db0a7e0c84067811f0a7a0c9419186bb0af241a4839869925aa2a5c6c490e300ae498c15b82f5060e1c5a08fc09506be438c1d08bb115b5033e29e80db064a0c8c19086bb0a0a033c015811f14e20fac32786550a820a1c07081230b0e4bbc1d08a7b1cae0aa40a48159006a0f74820827482b347c41d5912882930c9419082bb0756067a091c5410a7a07fc06d8323064a033c015811f0a821aec53886550c9e351c29e812281c33f6c0708076824706dc8058bd506ca1e342ca9214823f036c1918325019e00ac6a3853d0a0a1a649698541023e0c8c192802b0d7605241f9843d0876048c5688301056e036404f41498d7648fc1d59005208211a4179834512c9047e192832300561aec2978531023e34fc0ff411f83a6143a067c0db0d760c8c19280cf029214f4190802b023e0a3c0ac85410a7e1aec1918325005614bc91f84bf0346074c5ea85b682b3149406d86bb06460c94538811f0a7a033c32784c70d8a1b8c378815383a637ea0a4c5050b0e4b4c0a481bc823f033c06d832506460c8435d85051722047c2c392d31cae052653882ab0ca9047e06d8323064a00ac79a853d0a821aec3628149069e0d1429f811f06c629c41f5864f0caa0a1c29286e302a61c4c0ff415382a634ac6948e4482a713d438b867500c61b5c132411f81b605241a2834d023e14f42a085050a561b7c89e81fe8293036c191832500563cd435d85050d8a14ec1a883f307ea10ec32a82a702922b4436f85d70d4505262a0853d02473ee40ff411f81b60c8c192802b1e6a14f435d85050d8a05541d5835107e60fd432a86df054e047c1e292da823f45ec06186a315a1033e06d832506460c8435d85050d8a00ac06781d902aa0eac1a883eb0d324b4c0ce40cf81b60c8c192802b1e6a088429e83210d76008428286c5032e067c2c392ef25a61504715853f152e37bc2b4922707ea16b432a8c3d03da0a1476d8c8f0e2e084c06787a3055e0f0c2d840cf823e033c36b82af059a39dc355411f8dae16c206dc5051a963acc2fc85f7023e14f409180db02923c44336828d1f9641e410c81590056054c170901882b3006c02a90e325a606620a4c0db023e352c75981490b0e15e40ce85110476381a0a4c0db0a7e1504091811f0a7a352c2fb85f91d661414362852b0dc6015412b833b02920674288802a82931414295853d013605240c38d83135e2e5424c40db8a7e1504091811f0a7a352c2fb85eb1d66141436281592022144406d852508521b8c10b833b033a403c0c389ae8677240422f8716842f19b485b871681b7141434c8b8d25a6036c0ce41598a7e1504091811f0a7a352c0d1853d009e19845d882b50c9a07fc1d08a7b06bd048e2a080211d66352c2f5811f007214fc091815902a60d9417e900b06aa3f6c1a3415982a6088489d836515a6018c10b8c3f1752056419d41239a9617dc4c3811f0a0a1b14808836505fa402c045804f0f6614aa08fcd4b0bee17e40108123023e150429e82fd0bee17e4015812d03fd047e28286c5023e4044096842685f329b416b89a313de380448e41238d8a149c17c812308450be60a992851b510b8628286c505c23c4414682f90322065439f8699202201542f942e183ba0f1c77b8eeb240636cc06282e1056243243298987070a063c5724427874a2fe482681328847150429e81fe86770cec20dc74f010d05be0b7852914cd105631e82d688230ed462043f18e9e27e21f7d1fb06a90fa67d88ca1002219f460643e7964a1b8a1f2d09d128d00d60e9803487c7021c696833887bf18b4318833c87b3008412d43d59a5a06021e1c6310d56033a1c4d2ff126d04be09788f1173a23aa1bec70b1d490d5e3a781808297) (ReplayFast.packedGroup 6 0x223437d8883210a2364057c5790a0e4d5c8d840a991de3d741948021010e0f24112832d06660c4408380a9032247048bf8f2101b2393482240a98042021c1128da30af21e9a03fcc5b0e9d01f61cd802105a501ee1e688b680f3269c4818083128d008e2308ddf0c9d003e35e8311065e041c6a384e5149900061da8eb9000204cc3e480230f8a003c8578f230fb1008e007853f1d72008c000807b00fe1f4475b87ce80473ae409980010f92008c3ee80130fa645bc00740239d72008a021c28d1e223b242b183951ef6194a011c043000201fc03c80230e7e1f3403e8ebb0fb101f6000873f0f9a029c3ea85a90fae39dc3e54043801e1b04099804310221c348454043801e0004021873f014e01f441788550fa601ec03f807908fe06a41ff840d020e1a64018407d8aee4162021c00f0002068c3e381810e1a15dc7b687ed00f601e476e85491005008e000813300f601f43e38f250f91003e0008eb90fb5000600080230fd2003c099881700f201f476f887701e2219c79881428047008c37d800100862132011c0010046202a021c0010151003e0008043109a003c3f480a980f601fc75b801f107d010e0008023101604cc8558816804700040ac400f8002050c0008133102e3c8c43b800110c2003c4268c43101601ec03f8e31030d003e00080210ff604fc00080210ff604cc40b829700f201f40c883211e1a0e441ca8f4b10ee3cc40f18ecf10cd000609985430d82008c190800f033e1934000838706d60fba007c07f00f206640d7800180f601fc0a480a900460c840c586c100f601e400081bd17da16241b691e11f8500060da86c100460c84505818b033e0a4c0158043012e3404125836b001e000403d8b9718aa02bc62c41b58152008c0c685108153008c0c581b506d601ec03f807918ae302c0c480a8836b008c0cf829306421b0403d8079141619348f1802b00960dac5f6838707dd067e011836b06420e4403c807d035e2ff20cbc2ad0055062e011836b064201ec03f8079238206441dd83b918ae2fb4235895682930dac62b4023804600840c581490fc2310c3ef418b8ffa310c3f74149829242bc0d18b8710110526011814910321fac03c807d215e3b7c43c4149831644dc0a4819720c6440476b864b078a255c68a41978292008c0c5819700fa01ec1b58c4c832f44dc360807b00f2322c326864b192e077495d89970aca02445f48bf50a6a2fc20a4c18b00461b040a4864b2202325c33792ba8293052403c807d06d62ff20c5c19f0e061b0494741498e06065a011c18b004614fc0108148833f01e403f819986d6302a011c02303320a3475a90b91a290666750828d1a2a0624179418b8df60664011819f031601fc03c807d08ce08dc7be8c5f17fd067e2338bf283331b040cc87031fd506662be8c4f004601ec03c807d042606d40cc8beb24922fbc0cf8ebf04ad067e43c839b101106660cf8198836b01ec03e81d710c5067e2b480230afa1b04371807f00f21b646054199831e007c2be802323f211b40cf8adb050e151c0cc419fa3f211b40c789870741066615a82b31fca3cfc19b823280a3014468e40238d82008c3818feb042e008c38180210d823a1c0a4c07b00fa052477f88051b5a1fd20a4c07b00fa05244014023813601ec03f81990e164bbc955819f036a008c0ec882f1e0220b20ecc1d900f601fc0f988431d6e00c20f9c07f00f23c0c794883683b301ec42a8845228a20e20dac07b00fe214475b8840833f066495581b5033e218a0dac1992556067c0ec4199813601ec03e819903e606d410b819f03ae20420dac1b510c5085e0d78cd483e701ec03f885d10f23c044254199835e07cc2be8217043221e440a807b00fa1bec0cc4219813601ec03e86fb042608641328c5118ba0aac15482d9249a19ea132c07b00fa135c41a8f251001086604d821909ae095e41a839b1001086603d807f00fa318462882a90c96314c632868518c5085e27d8d66842701ec03e87fd1b5a00843f741f38df6218c0ecc81100f601f40ebcf25030106d675f8834834701ec03e8f24833f01ec03e819f101e21447928804833f01ec03f807d1e02157477e880c833b381c0c241999e4a20220cbc1b51c6904ce033813282b3310c0a1413380fe01ec0998faf109a056475b883e82b33ebc0ac85410f85061e780887a82b304cc7d7884d1dfe20fc010815902663ebc42687fb0d8a3c0c43d83410fb638043cd880a82b304cc43088430a7e3bfc01841339f5e04ca0a4cdad0fe504ce01087fb027e04cc8d587da826704cc0a1c0210ff504ce03d807902861fa476e883f035204cc8bb4143a0d620fc430807f00f22f3c43b8ebb106601ec03e873f1b5a202a09fcc43101504ce1ff807f00f201f479888672142107441940458d72142c2838509008a174c7a7802a82531a2c8ce85ba824716249ae849d012e390a08fc3330e9e22c408889f881c3420c06dc06701b63a9c185871302ae406c56986a313aa467c15c8be081b707b40f0830b0b2e2752067c6c50aa1016e1da82ae80af1c247b985ad09de07cc6064053a0b6262a028c793056d011601485f90516056201ac3d50371007e282802101b61aec1918325006a041c00f804500a229c4015853d08da0fcc234854102d63844029853b03a6143c735812080a704fc1a28be502b6)) (q (ReplayFast.packedGroup 6 0x23940008021137e213c7d7854314762b2c29f8aa90222056c1e883cd015a17042de81c9057e1334058411f8a8e2b72080c3b515b903fe07f829d053e2d2207fcb3105362cca074cc690efa0a746364087876a003a03fce7f01c6198a03ecaef00262b7a03dc3ff204d003e00788ef0042021c03e87650671003e03d88f7001e2f5445b407b800201ec47a85fb0042021c3df80e9110601fc07f8333025e044c08486e90dd6072c16b841508021a2c300868d09be133c2f382bf0e3903fe01085fb18b6088400788b700f606dc08f407f81d2220c03f88d100f61b942fd8021010e19641b88e230be2238c328828101fe316c146904b067103fe2fd8021010e0ccc0838da3082a464c30240e980fe234403d85fb001e22dc01080e911b2047c2f88db518b604bc080865901fe07c4474412f8042338c04341018dca01fc468800f116e0404374858d1db227b403388e8823f000447a8021010e1b942fd800f0f7e0abc09783711f92178c3668bb90c3a3fd457c82510d190406280807f11a203a446c90d3118d03fe711864f21b2238a074c50500f61b9400788b70d8a0f5c4748021014227b46f9807b11ea3fd40df82ae8143162423380a10a2a141c0a384171c0e361c3e0868f0436058a054c40d085d01fe03d88f50bf60b5c20a81c280f701ec03e80e880f708847678221001e22dc3898021010e23bc62d830502da4884698833901020a0403d88d925de4b54441904b11c501ee00788b700f623442cc84c91df501ee00788b70e26397403d855080fb003c01c88b680f7003c03388b6801f02a401080870792003c03d832900fa23d403f80ff1d9e088419683110e762234919887119bd03fe07f82ae80ff02a4007807b065201f447a807f11de06c42f88d011d9e391c0c282210502337c446407f8be2008404380a9001e01f447a807b06520f242fd81b11a0206144468c5b24660c5c66f407d95da0abc03d8329001e234403e80ab00fd01f6054800f00fa03fe468807f91de39dc463407d911a23442f58ecf0c1208841ff83c10382078c441407b8042021c080874f18b601fc03d88f500fa0c0471f88f680ff008404381010152003c3a78c5b06f60e6c12f88f71cda18aa03dc6810042021c00788d1020223bc3a78c5b055e018c49c80fe801f01ec47a800f11d23b2c16b400f801e0ce47ae88f700fe220c01080870e0e40e472e88d881ff007c46c407f801e0ce47ae88f70042021c1e4858900fe026c07f82211a5a403c08382ff148e3f9207fc00f01d30ce4010841a80ff003c19c8021010e01fc0078101067101ee00783390042021c03d80e90176220c85e903911b103a603d800f0cce1c1407f407b801e0ce4010808700f623dc33380e91b4201fa074c22f0042021c19c83130152238c7b5888280f7003c026cf5d0671003e0108087001e01ec47a80e911de01341468c5b15da0abc4238631118d03a62c4912310b10136007807b11ea489415780a9009a047c32880e9072a0e3c1c5818904a5047e47186b90d761acc6f983912332123446c817b11d227b469e40e98cb2199c6ac88f6809b0134007881b149a0e440c68196809b0084007807b11ea431c40d80a911c60f24074804d17c609341ca80250bf2365c93b865911ee0b3c6ea88e8809b162400e801b009a1d4c02a80b30312343410140e9a18e162418682fb01d201343a98055031245d2074c81b1c5e29342309079018d01ee00780a911c601ec46c80e9023e223486e8f9c823f3d2c1ca838f071605ec35d91531d6d03a6007802105020a3444682e905423d2c1108c5b072a183c9028419179901ee007807b1e3a23ba03dc00f25de1a040108087079217ec03d888d18b60ba4074871719fe32cc14092f5055d03a603d888d00421b140078589010e047c14991b50b9a43ec074411f8642003c83d90e90722139c0c690fb241501ee0078589051a2e3c40d82210042021c1c991b0801f0084043811f11b201ec47a813f055e050c4778b8719662234110800f141d050e08f90bd11b104fe2f8807b11ea008408f88d91fc202a40438b87111a0a340c2800f043e0e4483c90c5017e1394829407b823e23642c286c50042021c1e4807b111a42f48dc88ee80f71a541ca807a823f220c0108087023e23bc858888d02673e246698f64823f008419880868153047c19480a911de17ac19080a911de1b0c8af411f815223bc080c0210eca021a054c10111a217ec05488f7002623a4840800c82030084043857b0202141c8da801f111904062fd8021010e04040998339023e0f8c1108c5b026b041c02041338152450447b4101804202a447b88831b46069488b83e281b314f438b40a98042021c06c88ef015223d40808883170e22347ae83290e7e234484288d90af2141c8d882210be504067ae8329239a0f2437280a90e2e3d7419481910afa036401080870df6429c62d8c3523e1036605486e507921b0c06c81010e2e3faa080c0d91eba473419440d98d8602a437283c9020203642bd8e0481b3220c01080d9010d04067ae8329014e02a447a8b871119036629e833111b102a67ae832900420f2404688d10152036444681331106040403d90ed03560e540bd8da30af2141c0a885728267064428985eb0232287409a40d99eba0ca404680a701533d74194808d11a2008404388ef0152) (ReplayFast.packedGroup 6 0x278c097d18d025d046e00089db142e07cc69690390222242c16b857d1f79042620f8ec924ae0b54188908f02d9005602e801501f3025419e865b0d9a029c01086eb072a3f2c152405d812a03e41ef833d0cb61b346598bb90dd61ba411181cb24821a3402e82c91c5a086a00ac01501f3029c8ec81e4802b000404a8543015e184400a80f91495005612281b900021fdc38786c119e2161448a90a9002903e619e80010c2214fc6678014814f07240f280af0002046c05380f912bd029e0f281830fc6042400090af067a0f7c053865b0d1a3f2432e82eb04320e7c6b581988307079408d80f90001046e0848021015e26944a08095067a0f7c4a9410980320422089c65b0d9a1bac34586e90396490434682c9035d0426000894d03920794010898d01f32be485783de815f3fbc00040a78bc6196c366861b095e3fd204ad0af0001023e2a1800080333ebc0004017871a0e2c76a818901f100061da811b0002005c50f833d0706005c50f8019096627ba00cc74f04420062042c5891e2a107412182311eea447200cc01915163b3c0064019802e3d7450f4017802e257412289a3011e085412289a300020cf400b895d00321e1200bc017123a09144d1801f14c2045401c8d2d13dd00667b48b9e802f005c01c89ee802f09144d18017224e02144ae4017848a268c189800100ce0bf4197874f020e0884020900b0562294c6208081012a0a2c767848107fe00646154001814e420c00080f103ca00844d1801712ba089429e8a61066615148064017800203c40f2801714da190c5308503015e0c0412490d514a502be00b8a6d0002190c53085030042268c7fe891c8003287c0538321015e24741e786d112ba287c53b80af123a005c53680211346209c545858f042a08941e685bf06660cb41cf839d0226042435686a9062a0f4430186e9000206c2057c01714da29dc01089a3014e0c84057895d1c622a2c05d858f03ca089419686af0d521564077d02d21fd02be14480a7814e25744f78853143e3d743688a8a814f00844d1808f85ee27ba042ce7503c9005e08d808512ba154c195808f034215f405381e5044a02bc1bc808d032247342898257049a005c2838f09096229e200bc1e5104e298461584250c06424c62485e70bca03bc08b81830eb2005a057c08512ba029c0f282251b29029e047857d1779023e0e4891d010a25740f290b113c22982042c11b011e029c4f78313010a423c767408f814e27bc3a7822106020ac415b8287011d02160f2808514a62474842801f14c1029e042828d014e287c38983051c924242053c085014e079437d891d026602bc5304085811a27bc01089a30626007c5308d2d1f121d3c0838085123909363a9824c827b1624098864b0279095e1939000811f023c56d4253837239040c042518bd61b0c8888293222a063419091c51076347c0119139018d081e2dd82071cf5092e36193448473160c371420789a2104a023d2e106ca011a0a0c1410371035e50482251315011e8938d3f076a34e415786d100420f2411c824b12463254128825304fa035c0238c0f049a398c066820719263e441764253844208446458c391f2225f4659898084a3325413f827718e2035c6458c0f1c36324a125c30907d103a663480e91e92300a11cc6d11a72018a11bc357037108066838ae91bd644c410042338bd60a347968e46845f0e9c345421f82f62df2109c21303e7309c3868031142a07cc7658a2a83bb17ac0ee421b81aa12940cc42198d9a196c31685e319660a5430e4213876a28b20f9c6d103e50816385830106fa371490841f3945e42bc86f41e38b4249420eec6c3051a3ad40c2831f216a3f0a0ecc1dd03b20e5438c8abf170e28b20eec1d9145a465c0ec8a2d07960b8c71f41d9804226c40ec8039241a08947678ab883b3008401c82212419075e0eb81d924b617ac79641d7958203c401881d71e562a9a0ecc0f1226600c43828c6f14c2378c7788a5904de09b47fd41d7844200844d8803114c2075c26d84d3157e2a3c04683f083af170401841c98bf608520e0c6c306b900060008258837f00046af41b7800225820dac0011e7506c60008e4e835f00046b141a38002322200bc001002d067e000871a833300043a1419780021c7a0c5c0011ac1018627a8425188230ac652403f80720c8419e90cf25d20e541dc8197031633ac12f80210d8200fc18791fb0a663a44314403f838a1b0412f8277269600fc61d8ff100c1065e675825f05c6081436082772696011c0e28ff1100d062e1e58a1e830f288448f810d065e34b41888a0f13e1056e26b91091d9e1964110823882b34bec15741478dca42bc0a1413b815a04ec0568703158e051c6e78a36829314fc5524143829200844dd80b10a7e2a942058143158e153c7fb88e0828702b48b78142829314fc0a485430062054676580b08293027405841438a7e050c0a480b10c7600847d78a27131e253c20590028287050c0a4ca37028f30a405641438a7e050c0a380b1144e102c31d80ad1dc2243447f8a230c72479451841479a7e02b20a1c0b1015a00844c788210a8606e209fc6d1015904be2a382d6808b011496940b1815a02c41da8a6c8033161c00c411f9f122a9a080c3b5137902c638180b11b9e150c53240b19f5e285a056ca6f015a0ed408f40ad8202)))) (q (q (q (ReplayFast.packedGroup 6 0x1760d6813680b3016436186c100c501660038b5116720a645a5401981960314003805d04be1b0c36083470696018c003803300b22d445b28b2d038e068c00c8b7a81970314003827e818b017412f8033000e098c5a6826316be1e8c4e682110d12033414b80c501960aac5a98b1b057e2222066c6c10d862bac37086c50d8e250c61c8b55093a0d82065c6c10d862bac55a86c700760884370874f14220e1c1468981049a42c41c440c584c62d7c34486c10f461b1c361803b04ba0884359802d0d8244443a78a1080bb01741318b0280bb097c58787a30d821b0c0038b0100662c343448aeb10ea1b1c01d80d504fe2bf406591cb044a0adc98c8b0b068e0d2c2508b0515f60afc0e3818a806700cc02e80070d861b04062806281972bf42fe8b068193001c07f8b19162a0a6458b403380660174003834680e71b0436285db00e605942a840338066017400380c584be09e2039c0e71c1a176c27e84b70f79011636086c50aa2171c3de40338bb613d436e8e0d0dfa01740038033056e13ec039403388e21b7470686fd0dc2011406280f7158a383402e800709fa032406e8b0f16a22ce45b28b79163e2dec02c8033057e072c14f8e9a818b011436e8e0d0dfa1acc56892170906000410e817e8187001c06880cb163102be0038278808b11c4706805d000e127c25b8001008a2c3c5a88b3916ca2de401780cd053e016415f81cb011101ce3598f8b0c9d01ae1b48b8080bb017436086c500d60dd42ed855080d705e40c9405d815e001c36186c716062d5402a80c304222d7c4a1930916ae113402e861316c201cc98c806a80e72c0c0038b4d01a21acc5ac865505562c6c017875080bb2d5402a930916ae11340038b4d01a21b8436186dd0d8a1b1c02e842d07da2d6465c92b907ce1d6c82e873302ae01ca02ec007169a03445aa848300ba3dc45ac40c3800e09f2057cb0316be114c000408f800e1b745da406b8c960aca02ecb55091e2c6a01fc069007e0532022c0151b2205fc01fc03f10be2c2201fc445089a2c1a00acb1f163a113457b400d88a6113c586400980021b8436186c516ee2c3c2218b6b084a311c3b980491ddd001e00481550186001c35b825f015d002600386b3001a0314004400d800e1acc072825f018e10fc3134007800e1b0c3608063001a0d945af400d800e1acc006801516be00fc1398b0f006648c40228d0310fe13142608b7716e241545ba40458d660ed400a8b5f04ce2d1436082af16f6193c30c8ec516e1005636086c3000e018a006c0070d861b040068e731c2e018c5af8273078a03ac00c400d8d82001c36180630d820ed436186dd001a2b7c6e78a3e801b1b0400383b50dba00345718dcf148500365af82730d820ed415782e30d861b74815869107fe132434681210cb22f12003c045000e0bec6ed8cc502121ef2003c015001a1b04139853316be2d5c00386170289011600a800d04e61adc90f4015801a1adc360801506160ed4157800f008a088413d805d168a2c3c01980d3161e0bec18086b51bb6127c6628b7902122dc429d861906922dec5b2806b0592072c4e581b716ed01761858015001a1b041da82af001e011417d805d15fe00cc04780f91bb604263d884c51fa903e635b80d381860554057c98506b5023e18086b70d6a2cfc5a3844d00d62d0c0698751168213046ed81db075501761858015001a1b041da82af001e0114110827b0602185c30a805d02aa0d246ed8cc5011e00cc2998b7316c62dbc03582c9039606d45b6408f96121314588405d8d820ed415786150c2e003418686b706b601745b988690f79017600686b706b60bec36e805d0d3607443d8405d801a1adc1ad830d06021314822919e808b0c0435b803f008a09b459786170c2a2cdc59d84c51bb605540e8835a808b1b8436186dd0d8a1b1c13d8b03000e441430b8f3f16ae4d6c1f3403f967209b45af401996ee2c3c00089cb19f611445b54015801a1adc8ac400d84d2099c0008b0316be114c22a844d16aa2d6c67e8b568003023c006853f000100360108001003200fc0f2805d001a207c0ea8a6500620054000836b04be001c10790071b5e095420784050216067c3b1400d804200fc00680af134a011453140af803202bc7958a56815f011400c80211e562662053c4571f0102561cd837a80bb00fc0068015150a00645348f2b14e500fe0108015007e267c52e8045808a463416b40458a8e000201fc1c500010066057800106d60724010801503ca00fc00c8045150a267c52e8a1b2162256c7ae83cd075e27aa022c001007e068400c825f184e1b7c09580451b1100fe0008faf000200fc00a805d025e297202ec001184e097c36f850d025601146c485310a66476c8728626808b000428685f1204500fe00090af0042005436789a5133e23ec7d780450df600fa022c021131a0a941e64015814e02bc00a8019144201141908a0f00ba0794000822119660b1a022c015015e006401089a500ba0794053800113e20c4c857833d196640ac197822107fe041c04a8041008a124204ac021134a000448f81871f120b5c2a68a6280bb47640534015812a0cf4000801501f21fdc02e8245220e3cac4ca857b133103e604a833d0cb61b3437580f9002a025419e865b0d9a029c057861100020e5408486e90b1a163c00f811b0736) (ReplayFast.packedGroup 6 0x174110800b140201ae010874f137901761ff806900662e3c4bc807300ba45a4346848914720b8c1b280e880bb446c32a400b806601ac005805d013625e41ff9003004226f202ec00b00ee0174019868100d21b940478fa100de0a4406381e1198101be034866112f201cc34682e300dd023e02e868100d21b9401981ed03de1c5a03bc069099233cc34582090cb23a7c157400b806601a4414897900ee0a4c148808f0cb2196c5c282af000a3a7c00584c919c228e40f091391af9002e02e803309723534822800a811f0174019868b22d2132451c84b91a9a4d7404b846508c20ea45e6407780ba01a4019881b00e61a2c8b484c9147212e46a6935d012e118477240738cb2196c0ac406b806601a42c4806b003a006c73880970ea6015426480b30312126c3458d7d0cb2196c148815880d700cc2fd806900d625e4731881b179a29341ca83911f92063415791c90cb245a47b48a3880d700cc04d828d1d42206c1718a4d0d1a3c4432c8d7480d301ac0348ad880d701ac03b807280ff04d46964077816201dc567863b00421e144de407780d63c74019406b804226f4035800f231a2a9a035c54501622b240348ad909b602b45538033013a2b3c8ec89a112f228e47a59109102616ea034c007015a4664019405d800e33c401940358c76070a019c0350a8a00ca01ac035076a00cc2a1800e80b3102c0004049866a069201ac059003e00d402e806b159e0124034810d174e25e2035c04900d204347d4803500ba0124034810d00b23ddc5498d2d140206ac041831912f101a60108035137a0176256803280b300d4010810102ae012401082f1006a0ed474c8aa6809300d401985b912660f6c36a40358a8600ce01990af006900ce019806900b20ed402490cd0002420440e8a9280930ed45678049140201740358073803e25e2035c3b50092280402e8021137a24cc1128333021a1504007405d804226f44998aa7096642c44bc4049806a3d7409f4035809200d402e83b515b101764ff8033146e3d7409d4035806a00cc02e8069876a28e202ec0330092008401a89dd121a263c1898f890a7e084a01ac049006a01740a88b871eba25248ec89fa80bb01740a183cd0002136c31d822e80bb01747ae83b51401017605680b109b618ec3488857079900d6024803500ba237201ac021037224b4086803480bb151c02cc3b5159101260038059009202b401983b5064201740358a39129e01a41ca83bb1e220fec674801b004e25ac7e48a3480d70ed4024805900ba02b4190806b03ba25e403483951f9207144ba4069864201a2035c0ad096625e44b983cd072a0dac34f8c3312ea093c366862d104501a61c6903f06d60d5202ec033170e00545184059876a008456c89bb126201644bb81fd159a42c40a44059806612cc51b4049876a1b94024813b15b101261da80491fde2b22024c6e502a100fe0038cec80673ebc1da8033004226f4499803f14020c4c00f811e807f4c74019c03315b2420c500803f008b25e40108e75137900ce4bc8021137a00cc01fd127159d00ce1128cb30e9e0abc7b48a00805f00844de878512f100567658000801b17e40128293064e095c0b19070801318d431f82ae800f00fc00386dd0d3a005401f800d00d21b0c36081671fb614cc860806316e22d7c13880730011005600a803f001a001c36e802f0d3a00cc01f90c1000e1b7434e800d0d861b04000806316ee2dc42218e0b16d500ce0718d0a805f14bc00ac03f001a1acc017801500660114135862500fd00be01f86b30f7a356c0178001007e001c36e86a10dc21b0c36086c500c63b145bd8b5116ee2dac24a86870edd00fe00083b5002a003403480070dc21b0c35986c10d8a1b1c06f817504e205ac03b8fdb00920adc01f81711b46032439382db0c960734602849b0b2e0d9c5f091f500c600245b3403f800e0adc37086c30dba1b044368b2116462c9c00185fd053e25f200ac0150d82033c019c177001900be00686c30d8a4c2a00ac00d0d861b1400a8b5b00022d7c227844916aa4c2c5ab401580e61b0c36086c5006613b40008b5f084a2d543d191f4801b0174006852f00d5003600680010d861b14212803e801b000401f847100d6001c36186c10d8a1b1c0068b4f00b2171c2478551163a055c18d8297053e2e6459b400d80d6172c02c86c10d8a0004226855102ae01ac298800d000e1b742788483091e030c34e8b51002a2cb45ba8869005e12a45b282bf038e06fa035c08f00d60162047c00d00b203146b280070dba023c34e40c580020174062845316bd03163de805d000e1b8436186dd0d8a2cac5a68b5526b20fac21290d1163646bc2388b3507ce0a7c2c9405d80b2003436186c10d8a01742768425160e02be1da8c2a80bb1b04362855106d22c0a02cc00d0067001c4e84019876a290a006c0010032001c13c86c30d8a003402c8b0700662c3486883eb16121124587405980660034586844f161d0036019805900ba2da40068b7680bb00cc02c805d16da11345bb405d8d861b1400c80070b4a387202cc9cd015e0066019825f0d861b0400c806316ed0066003825f0d6e03140658019052e01646458365068e0da41c6805d16a22ce414f814b163d017600386c30d821b1436387a302c2033402e8b22819b1b0c36086c50d8e1a2457591cb1642)) (q (ReplayFast.packedGroup 6 0x28fa09dc541028902860a8802103d2003c56f813b028e2f3c1bb80a082a30f240a6c067147d05260a481f1147d052657783c91ef20f3451f4147953204be84080008247051c56f812f024625f43768f4b20ee2bb457541478246085c6a28ea082470f2437286ab15be04bc2de403d816200f451f86810e2e00847a589cf032206240c683951e820a4414984e71daa048c55c83ff1fee151447740ad815a44340a340ad8b0602b40718aef018a2bac51f8a99239a00240bd818d031214f455c85030ab23adc22b814912fa3d2c17483950dce44247a084751049052685c8184828f03145758583015a28fc7a58cd512f905164be8aeb027623bc0a2893703d204f20a2c021139e2ae408a8daf02872404004413f92aa002209ecb87147d04ee55c8021231a273a09bcd2d141104be2dc858d19563d8a038c01f204a2ae2031c021139d00f601e91cf0e123dcc56f83ad016216345758f85153100f601e8e3115d500f688a8a3f004204bc4e7817b00c62a6401e8137141100f626b874f1b5a34b4933803d058a35fc140829d221211f432c88da80c701c40bd8a3f004204bc34089cf026e28246d6811b050225f497a800100c644aa09bc66d026b2e1c4be4071947e00844e78937170e25f400f8ab9026a01c476685ad0a1a1b7c10f856e80e324dc01089cf003e2ae408a80090cda01c209aced3147d04be01089cf15be14f4739870715720e547a5897d000e24dc7c490391eca0c445e88a0882570cd48c74121876a2afa08fc5810159046e3a78d2d044204d2009c0130011001e00382388217001c6e54109800e06ca080c0071c4103fe003896a81f3001c77940f7800e4042075c0070ed503a6003920081c7001c9a240df800e3a1206ec00707ad035600387b881a7001c69540d1800e3112067c0071c95033600386448197001c78b40c9800e42d2062c0070919030e00391ec8167001c8b940b1800e33c2056c0071f81025e0038f04811f001c2e24085800e1b8a03fc0070d7d01c649b8d49141101be4ec8313142501b600386b91e4d01367e5828d039e21a47c14023883a0dbc01180851d8e11945c2881b1d0604f456840338af60022005cdb10532479a004c0091f5e0004005800906d6350451b85431462136c0268a350c6a00ca026c00b001201340e28a32809b002c004804d215e28da026c00b001201342a18a30809b000426d863b0d0200241b580338a8e064c65a400b8066002c01089b70bd61824010800b009a00cc4db800706420c9419186bd0bd6182c68e823d17810136010800b006626dc2f58609000e0ffc010800b006626dc2f586bf1a9614040058519135100ce010800b0012051c05690af137600cc32c865b254a26e2019c00b001242bc4dd8c270e1a06e48c28000801701c4036803300120134005912f044a1d3c29f800913ea1e941e6404d801600cc004806d225e01bc857804c80ef18d4000404d806601345528aa30cb61eb2037c53f001100ce005806f00ee00cc00f806d00fe00c40888ff7066610341108a4f152101fe00490af001601dc00f80011d9601fa03bc06f12e200240008ecb215e25da026c009015a051c036400b80da0134445822500ee232c00588e1063a000203bc06d009a222c0048033232223840178784809b0024019829700ee013446585890cd20ce46278ac2809b222c00f8471001200cc8f2807711a601b4206842f04420814561804c80ef0024056814723b2237a036c0090a86002403b806d215e2b3203fd18d154901b603b806d001242bc8ec897680ef01b403f91d9000225c426d85c112e101c62a3800880db002c036807700e201fe0048547001214fc46f918d154101c6000800705d202b4004803300fe18d41e5839507360dac0e289fd06420e346198e6b1d9e0634038407fa316001c17480ad052e00241e4836b192a327c0f1839b038a3edc65b865b13fa17ac19091fa80ef002c566806d001243c40fc8007159a0c840fd406f8a860022036cfef0011002e8578009876a01bc000806d00122b3c56c863b0016070c549406d80162a4c0048acf081208840368301056e020424084c909a61a8c3888ac880df00844de874f140201b40198ac3004226f43a78a0100da0a24019406d804226f40058a9300122b3c4bc806b844a01a619686ad002e180a02ec225085d005e20480008013476401089bd00121d94500400992f200240058a93002e2b6401980391472092c0ad8ac88013005c56c80ad00162a4c00084d500ba0abc0048bb880bb002c81a82310486191c7354017827e00cc37280ba8017001c0058ad9006616247798017140201a47ae8a38802f002c56c80690dca00cc05d8acf216625e401089bd044a005c5538055865a1abc8698000802f001c019800b15b212348d38321002e0eec1dc8dc7008b3b1c87d8a79004a482a005c00b159e39ac0058acf1d9e0114500822100d50116003800b159e106421085eb008a08c4664404580163b3c567400b801600be31d8000801701a4019800b005e20a4661822109921a2c03982871176041c0368e0f1379002e0058a01008a017403b800b140201a401991eb0c9a0a2c037865b055e0154010807f1379015601991eb08ca026c2c480551a3a001c4b591e3020606f2037c00700ba00cc145807723d61934232868d05c6403c02a8f5a80bb) (ReplayFast.packedGroup 6 0x72c39f846708c61a2c26484ff0ef6036c0278246806b4764039800f006a072c23391eb099200bc3454035a3b2003c0ea8035000101ce0c28155037200240b1811f0cb601cc02d828d1d3e06cc22b801f03623adc029814903e23d740da411fa3b205540dc800f04c606d408f81d526560002131c163030a09947e4826300b5099e78581b2830b06140d741ed84ca1baa0c2c6770cf2007c2f88155037200240b181b10a0606140d981ed0292014c75b84570caa0a0479281b5023e09dc0ea41ed82aa24640dc41558012058c2c78ff500b609f432c82cf0dd20e5413286a7036a099c0f68155179109f60b18e9f08ae407400f81b083db07b41b341cb82c6196432d8e2300b506be0b191d9001e0a5c0f7805b173e1b342f1865b177218747e48ff50d1a0b240e58265035d09e6366805a84ef00240d8850303e207dc0a481fd00a637c213acf5d036509ae0dc826b04e716342c7812284d7096c13581b884e309c412d81b9000244d489581b50e122f5a138c2971a6909be0dc80011d96096a135cd53000109a618986d1033235cc1bf819f072a46ea0c2c18508ae15740bd8cd4830b061483085f1072a3f2402d42678292163c5e581b304ce00e40da4267851a01cc1678265872a0e6c7e581b284c7492c007800104c6099499581d484cb18ec08f8f870371098e31d926f036606d41cd801f0362102c22e4259a36a003a11ac22522d2196411a92fa84ab02540ac424f83aa2be40ed423383aa08940ed421b8bc6016a021c01f0085049684f85f280870a3484d83bd008502362698000808702341468125072a08cc912805b001e178c11080430436180a021c00f244a016c36685e30442180c37686eb017a163432c8e031d82002435d85f7008642244c3424d865a058a0d4c39506420e441e5817b02c207e40d4408d851a023483e800e811b0004046800901c20e542fd800f23020f34109424b879a073a092c3010776031438880cb024a13ac3514249879a06d2121c1dd231a0752070c917010e0d94070418f831e002211cc369010d08be1da930c807b0ed401e400f876a003a037c3b500dd01ce1da807283af0ed40eb40d7876a035a0ecc3b503b105061da814080f30ed403c421f876a0f92030c3b500c1014e1da805282e30ed40b840ed876a03b208ec3b5023903f61da80fc843b0ed47ff421b876a3efa10cc3b52395085e1da9142842b0ed47e74211876a4c9205ec3b50179083e1da8360840b0ed47b741fd876a368a0fdc3b505dd07e61da936283e70ed490341ef876a1fe20f2c3b513bd078e1da8a3c83bb0ed454741db876a25a20eac3b5134d073e1da8a2483930ed454e41c7876a2a520e2c3b5124106fe1da8934837b0ed449e41b7876a23e20dac3b5132506ce1da898a83630ed44d841ad876a25ba0d1c3b5130106861da897a833f0ed44a84199876a260a0c9c3b515c5062e1da8a44830f0ed457a4183876a2a7a0bfc3b5142505e61da8ac082eb0ed44f9416d876a252a0b3c3b5142105961da89f882c70ed44ec4161876a243a0acc3b51211055e1da893e829b0ed44a34149876a240a0a3c3b5125105161da883c827b18c4000409d813a0002087c419021d04de2d6800882031bdc00440f7820203dc19086f4826b141c004407f864201fa064c2891585030603f8eb5030a0fe40c2828d019102de2f880b701820a1c7b3412391fa002204bc09701fd036e24c8ca70929034622b80ad8ada0022050cb91001101f6172839680e308b40684063880e0002024c6a50c05003e00780710299003e03e800f00922b7c0568071147e2bbc03180a11ec600042dd836509b6036c575406380c601f400780ad026d01f60568a0900c60c4c03e854100922bbc0048adf015a28240388a3f157238240f4893680fb01f449b854102ad02b60388039147d01c6031803d809204f400480711572140c01e8ffd126d01c6038897d007a24dc877830280e3012409e8009007a01c449b403d826a012457781230b0600f400f8ab9015a026c04285df03d612e400783ff1fed00f609a804915de048c0628aeb12fa0ba41e483cb072a0c841c6803d015904d65048145009304d40078021139e052449b810d028e28fc0248149026a003c01089cf026f24dc086813682930564372814882b32b7c0a38a3f00020f3476585bd072a220457541358a8200844e78ab9026a24dc08a8b7d1a5a05ec88a8a08826b2ae409a8a9900fa00240a8cde1000104ee36f85a706f504d62a28adf027605440a38a3f02b204d45754159828e246c51f4151957201f449b857b0042273c10f8bc2827724440048021139e282409d89371b7e150455c413b941200844e7811b027615040048ab90a063ce42c68151235a39a20a8c719045a34ea0a3c1470e120544058893682a300e4504815915be14f40a841598ece005457541518042273c81c8ab8828f051c44d8ade827b04f40a8404980920f3209ec3cd06420e5401089cf027a2ae48c68ded11dd04f601089cf00fa0f2449b801f12fa04f4575808d1532020c1e990e682af3e2455c4151941205167ae8aee80fb028451f807d15de055c35583cc80fb0514372814700f905160508a3f0042273c0a891410b5a28241e683950efe2bac09a811b028904d600f813482a32bbc0ab81511411055e0508a3f239a048a0a8c0a11eba))) (q (q (ReplayFast.packedGroup 6 0x2ecc011403d819200ec01e87170176003c0a984c9004205340c880450192054c0d0808d03b5064606380b50209054e064803b0342066468c8008807b032401d80b100124bbc063850303b606640cf8321032207ec01e81530bd6115c32a82930415064601d80b125de031c05d800f020a01f20a9cf9f034100f606481990342068c1e4832102a600f48818eb300b5054e0648199001e068c0d6840d0412016c2f885c300fd041606480090a06015486a81da81cf178435283b0818f03240d680210362039c09080c700b6041406e821305d2054c00782250642187c064815f9e9606b20a9c0c700b617a481a82310642082a063c0c9035a039c090803b02f21b3432d80c701ba084c095c07722d1039e06481ad004206c401d81790012031405d8031001e163c07391bd230504162f8803b02f20024018858f020a115c327865902561bba082c03b001205e4018858f0aae140403f40c78062002401d81790b1e3fca05ac0c7214a0324058807d00761c5c05d800f016a032401d80b10e2e02ec00780c700fa002407381050332163c5ef4105807602c438b80bb00aa003a073c0c9001200ec0d6817923060c44354887d0719031e058807d0192002401d817b00721c5c05d800f016a031c0d681792306163c6a840c7819200ec05887170176003c0048055228a066205ac1a100620156112805480fb002401d807d016a02c401c87168013064400440b58042075403e825b037206c4064814d0a0600e40da80b502b6003a03ec021037206c401d816300fa05ec8a2819080fb00ec05d800f004206c4004850300fa075405ac02121aa06c203ec021037200ec0b1858f17be06c2004c185010a02d403e80090d7a0e341c882d9123100260c285d1001101f60c281ed00f902d60c280850076031c05a824704ee09942638104818f0a441c8838f0d764c9a05ac18502be1c5c05a815304ed02d60af8185018e039407380b503a23c1c72d41d19e0e0e3a063c0c705be074483f800882bf0784524410b833e006493481b48123064c0d092690371014e28181ca807b161c0c8813504ca095c78481f514f100ee190911522220634149803b02163acc09683211a9617842f5886f001e04f4761403ba2220a4c190803d206e192410583bd007a40dc01080530cb232c401d800f019200841de8373010e090c048840d0395024602d800f0bc61b442ff8ff702bd014e19091c502624444325829101222f847be403d80421b4406480390542021488a819122220a44140817b0b1a1bc401e8251001e34f40d68213024206c41748cfe807b00841de86d100a634f403f81ad042604840d885eb0be200f45cf87848543032488a819102f61b7c2c390310b1a34f40e5c1d90359070e07080090386072c06342778322061413b429d83462e9c12d429b9a9206ac147c28f02d90a5602c800e851f020c0ba426782c6459412d420d8a860832124c163022a055a106c0dd0a7a00842a281fc83ef075408681c48007000c199807883df0894301413d80b604f400740ed851e32d2044c04f036a1c54009803f0a7a01e40fb80a301d9013e009814d03de096c7a58013029a07bc12d82e9011201e402782a305020e545df8163073621240d941ef8026022403c81490da2058c0d383cd02f60e541cd8266819b1c1c32c918b0dfd0226044813f04b50226066804f8372013c044813f07b21b440b18f2b024504fe0098b87029902260a48013029a43b40ea404f82f6013a03ec0e10011013e02784f30365013e009814d009e3d740b1404f86f21b44138401382920a5c027803503661b4412d803703aa022403e86d104b61c1c009882b02fa016c5df86f9072a19641bf8381041a1ab435480770c39022601a86d104b600dc0ea858d1f0a168c0dc407da20e06e201bc04f036600d40a480370e12034c72e8033036205f42b34037806a01f401b8089027d066e0708137001102260dc80350da2096c02781b3029235240be801f03fa0da4911827d18b101f606a8034806f11c401a804f00fa00dc0dc80130866066a03ec70901a600cc2b0819b076e1bf201bc04f036600d4368825b029205ec14b81ef036a06940d3803704920f4403e839905d6022426885c080031124000428f88960002144c45100010a1622a800084ff1134000427d89b600020cdc553033500262b7800884ef15c400442658ae60022131c4670011091e235800883eb11b400441ed8b3a00220ebc55f0011072e2d58008838716bc00441af8b3600220cac195001106460c88008830b15f400441558af2002208fc57700110386286800881b742bc0eb4073a15e0f82029c6b90745013e01a8053009e19647f380ab0077075402d86d104b6003c01d902b0cbe08443db81b880a700d4368825b1fce016c18f83bf237e003a027c0350da2096c7f3805b1c6e003c0fa81d51cee000201ac03504b6013c32c80530086495a029c163006a096c07082750369013e01a825b01c206d40b1804f00e606e438880db000e06cc1cd81490dd6014c6cf40db806a096c38891d9001e16a401f864300b642dc10885e3238d01ce0278009006a096c07081b502c60b3c1ca839b231e0b9c0d9404f809e00d412d80e1036a07b40b1404f806a096c3538ab7003e00040ea8dd7036100d68ec8073001e00d40d785f1000218ec0e181d50af6) (ReplayFast.packedGroup 6 0xf4c2e080810992127205ec5050a7a14fc29580bd001e0ffc06280c700fe17840f780d18da206e40b185bd0b8216342c7808d015a098c0ea40c78da2034412c81630b7a09cc06340d1801e06e473a8180819b063c28840c78da209640b181d5011a16ec2c6858f01a211ea062c53f0a7a007c0d080c5025e076a062c53f003e031405e85051be600f40b6814d04d205ec28880f6818b14fc00f853d029a06840db80c5011a076c6a3850509ca14fc2a080871bba14440bd823e818b007c29e85c1034102f605e853d003e031400a81a0818b141429583ff0a7a003c05e802f0042007c06181b904fa031488d807e818b003c0d980b103aa1204492829f0c09030e2828258817b007c00785050346030c29e85850179030e0108208817b064c20885c0817739d400740b5802e40aa058c0b104b605340b180b51e7a06d205ac06703f502c60a6837904e2029c03381b4814f05341bc82710b460de4138870704b603348b4882b0439023e0a6837910b609c2044c0c5011101f637686cd1f1e016a032c08f00fa003c02a8065042a04841078e9280cb015403281c503ba076c81c813302e9019602a80b100ca029c0fa40b1836e42140d640a78446089c11080550dbe019402d8b9f205624e432e8403017a051c0a2811f2652065c3b88283209605944f2863680cb1b7c56b882b1fce115c2c681d700ca39ec0b2408f839e01540b0802100fa003c047819f044a042c85180a599ba016a047c1cf00aa058403e800f003e4214109407d80aa0084039807d02c2073c0da81e300323b3c047819f0162364c0f2408f9d9e08848858127214501f6039802100aa01f412d81d50372023c0ad814c811f0084009407d80e617ac02a86df0eca01f40c09031222a0424888407d80e61b7c1e683950dfa163420885be80e715fc08f807300fa029404780a700a5029601085eb00aa07040b081f9039e079405580a51e9a067a047c07d00e615fc08f808f014f015405380b10167056408a8164816317ac06091670631029e2f5832f06660c4411080c10c1e01ec0b2408f80fa01cc01085eb00aa15fc0e080a5011e07240de82151e9a068a047c055004215fc2f581c10dbe023c37e83951e961b7c818816c811f0154052811f0afe17ac2c6808f0aae115c723828122c2076c0db81ad042e30b4770407d823e00842bf80550026096c0da804f00a6053403c858d05d20a8c093855680e700842bf811f00aa1d940098149036a013c0298b1280cb39ec2ad817d028d015603e85830b0e008436f80550da2019403981b1042600c409080a70b4e04ec0af4073830a160c0048073004201f402a86d11cf6115c56b805b016208dc0c98221199e054a058c18500e620c403e4065830a160c2c3800900e601f40c0883102c9015603e81850b0601cc00480b100aa20c40c04055830a161c03e8065030a160c03980b100fa01541cd883103c502c62c38073001206140b2821302f20e6c02a40a78062135c090407d8b060084004858903aa05d40e781c700fa060c36880a7082204ea053c589030a160c2c3802103aa00240ba81cf00fa060c36881c903ba34b408b8313038e01cc0f68207200d01f63a7831323ce36c404a829903b5015637682790dda1a9c02a40738042160c0c2807d00e6163c004818103c60e6c0dc825307960dec3a78299034101f62c680090b121b7c01086d10dfa0e5403e81d502ea073c0e48f4b06f6076a03ec6df0b1a1bf41ca80210b0e061403e81510012161c0b281b106f6084a03ec151039501ce0c285870b12060c032c15102f101562ab80a70ddd00ee05e8fa680130024011c03b01760122004c03b064200241c68395009242941e6818b00323f2402d85e901be030c892400980460c840598008804717ac0244009831a06240bd8023018e002401d804900aa447c05d80390e2e3adc22b82c1005603cc273915d26b901560c68009009204640324023809201cc02a80dd0046012402a90a5001217ac0c685870a0a3e6c915806480ab4bbc024803b00e60362024c03d0192003c0f080390162012401d8009004201542c392ef0e2e01f405a91b9037102d609685872372461c0b181d50b1e3e7c2dd845708e64b4410d860280fb003c112823302c606e42c7808d0b75015601080090076078401e800f018e015407480b50c06089403e40b58d5a039c05a40e9818e0084058800f020a084205ac163044a0932024c0c9007200840f080b50be202c401e800f007600240748311149a07b4077871725de031c03e819100aa10341128049076103be2f892d10cca0fcc31140e98162002412180e9016b016c058800f004202d43688009048608c4063850303221b343588055228a0c44077405583c2003c01e8055037106460f0800f0322058a121c025005217e4032423183c200e453c85f721e902d601081e1016200e4007803d019200ec38b92ef016908268da825a816b016c08580b505d232cc5cf822504cd02d612d820f0be902c60f080b500720784058803b0e2e14146f982090d263b1c9058025202d08266f98b85202e0cfc75841fb848a09ac0b141f59966016a0f6c1d504660cb2032c02b0526472432a84c100c907862c185dd010905c601081b4807b032401e8021029a151429e817103a33a640d641539d9e003a022c065267d00f601c803c8047)) (q (ReplayFast.packedGroup 6 0x84025800b00ba1b441898073012a093403ec221266621cc09e91a3001d01ce039804a80bb1b4400d807d0095013e02580210da2013c0d8805d035a006c03ec08302c901760278021036203c4007800b00b9013e02580210da2013c0b1807f03660e6c368803502c602242c6807c80ff1b4401a8024809f002c368804f00fe3b846968157022207ac043407f80963d74027c0f1001e013c02a80ca809f002c01086d11dc210bc0ac822500360472025c04b03ca00840da82130016013c007874f044208940cf9333027a468a027c021036a002c1098ee110e60582025c6d100360092005c00b0096067c02782128097002c01081b507fe01fc01181e500961d3a03fc021001606d414b80798426058481c802503c9002e1ff80210016008c03c81650362020c03f81ac81071b4404a817880ff059405d80db0c1d01e6005805900df21cc007406587fe10347a8800e809f476414a404b84420894307800e80274634043832d06221aa403783691e26353c1ca920304ba43fc82f81c28017004c03c806507fe01fc010804f00960164007860f044242b401281150015012e36880250095002e368815702b20114189800a809f46cc027406580ca01e203fc021037208bc6968025030101e600986d102f23d74012816480271b4400d8021002601cc059815904520cca039c021002634b4368802100260254014406581e20a52026c0390019012e0b6819f008f3d740cc40458e9e02cc1994043a19a449201fc143000d005e00b8707007e001a00bc087231a005a020c1370086066a00bc087004207640d6801703fa051c6968165222e08fa00bd1d9001e001c010800902ca34b43a781070442005c02081ac808736e437e403ba07206f2003c003000d00b61ff840d0099001e003807900861d9400385b90da2104427a802d001e1094057802f199900b600386d1025e0722003c0430da20084003825b0326000c0908545008a34b2015c6d10042029c0da400780ca008400381b900860de469681070056003c016867525f60a041298395026e32c2016c05b173e00ec815813502aa43ca015c021000e06e402380430e9e0884032804b0bd600b403983a10056021c101890703a60734050803080e7001c0218021037234b4001822e80cb012c003806500b647640078b9f000600ea032cad711ce4b8a003c7070096001c01080130e0e012c02382970da2000c03280848097012c03980670342449c007926925c2016a039c02100ce06e2025c02100e606e402180210da206d4053804b001d01ce03981a103c601fc007822524d2029466f407380e601fe3b2804280e7008400789ad00b62e7c05a824e80971c1c36880731de9010e0218025009501ee934800e80f31b44010825b220e0752026ce6b001d012e5ea80430da2059c0b68b8703c90116088808680874764007866d02ea1b440b380b525e6016a016c24724b100ae0f381df150204c47d24001805609fc0008ba4805703b45d440278d7618942628c208037010c006c00d1d421984136800d1d420a3487486610642006c072857504c2498200dc00d0cc20c8478880c901f608ec013400d851a3f2c0648081003600346a1802b0132022c0928df905c606a2015c0c906423c44146907b1f9602ac5bf8093208a118432984bb029608042a58cd101d5009e1908f11051a43a483d8e07033a00b405f8096801b0c8478880f502e6012c0158e07001a030200dc3211e220a3487480c900f2006c0138195009a027c05c8044809b01e41908f1102063f2c1a4828d0126411402684610eda194a03cc28d019201e4006881b246901e606483211e220a3483d92bd1f96030435c8e0701164114092804d048e194c05684c51fb205a2035c0210069010e0218fca804b002400fc321003e0cac0018025042e07f40a7822d06d233ac035800f027a1e12035c5eb0415009600f8333004a007c034c221044a054a031c12304c61634787404980c63e8a014c24902f10096001801f042e074200fc021007206d40a68321003e2e1c12d401f803e0f341ca8dec803f000c027858d036205240fe85bd035606e404080791a1a01ec0d7401d834609f40d040178da208941384003a24e008429f8003003a00940148ddc800701242c2801f0b0e005c1108dd11f6615040438587003e16142bf800303ee04bc0a040178092161400f8587001e005c0bd80690a82021c0d381a5021a01e200bc0490b0a007c2c380a3002d01a62c3801f0b0a052403481b6802f01242c28587001e05542bf807f002e0524034c06b0389005e024857f0b0e05542c2801f00fe003c0348233044a020c0dc8017011a120203fc01f0342053403f8d2d065e05b418886a9222a0e3443e819880ff007c2a0821e80d301242c2801f0b0e003c0aa807f029a01a40ed407f80fe0244190838d214a0e441ca82812146092a048c1b3051e2fdc11c810d053501fe0be8be70e9e01e2024c53f003e02f402480910a7a003c282807f236a09ba048c541017a14f40438049003e003c083850500fe46d406381b90b820a240ae407f820e0534696816c809314f400f800f017a041c0248bdb00b60a7400a809080931414068801f0092141403f85e1001e02f406181a1036e1504043816f01b217042ff80c5011a1f9206cc01f034215040438049036e003c00b81db018b) (ReplayFast.packedGroup 6 0xd0012003c0018001000a097c9a5827b05a2001c1ac8ceb212a0c946cc8c21004e00647ab801b1ca60fcc4c340078002097c003800b0be2033a005c359205e0d4a003c52d1825000e000800b02ee000c7ed80110272001a000c01700260054000401380263f6c008800b02d6001a00bc01d07ee005c220401d803a005e0098016803b3b140028ad0802b004c15c80148017004c0054007800e2212002cd410009006e00392128033001c9014017800e478200ac0071b05004e2a3800480231b6c002400f8a860012006c36b0009002e00381fe801334e400240079f5e0012000c001174600046568285195100160018021001200643408007000a00940d99127001e02c41b2800a800f00240358009000a008400380d30b1200da004c00d002200540b680050012056405980130442402c04081aa802b00e4002400d852e00940068013802205940048f6502b10036008800d003205940048159002605d400f8048802700440b2800d030200240598019002605fc19580d704fa34647dd806280270cac00880d7044200340c08019000a09f481a85bb00b6163403b92e7209d00461898011065e0024002820d045d0046004832b002207f469640118026004400a81ac802700440049039002a06da008c00500220dd417e8013002e003c002829700320f2400e827d013a00bc110868b028a05e415882b70cb2044c5c2828b0132016c03680fe802f01d40024013800a0bf41ba8009002608f484640138b7200141ba80190d020182008c00906f200140038013002e16d42d982f5008a088415b82b1012630f40084017800a1c2400380170066010200bc0130b1a0014004801900a6155c5e58457036e0dd44978e410502195c723807b00b5004e7dc80048013001400481e9002d002600491d9000a004c00780090192006c0b28023048205d2011c0090192006c0b2800505fa403c11081e92312021a00dc0090236364c004800505fa00640f8900b05620a1c3dd82811b5a05ec0f481bb010e241c0bc803103ba2f740e14009800a006c1d9801b0fe21d3c00c8009003606040bf827d0b7634642c6818501c202b42f582631e59007e0c084d702e9006e00d801d8032003c01788468037003c1128019013a06b200cc00506ca0064002830b217e03e200cc0050032002400d81870042096c02b801680371b9400c804d004900661ec8167024200ec090800502ce008412d8907002707a4043400d80ce0012005c06700c10016005801307b20064002800b002606f410a8d2d02ce003488b81a48033002c002801307b20854696802502cd004e009801b0032001403c401b80320cac002801303f2002c69681e50cda0032009c0050032008c00e801300360112009c005003a00643a780131eca007c0ac401d8046004c0028019003a0094110832b005240e4770816d07fe183c06b402982ae056479e81b6803b008c00c80050036007412a81568047001400e8023170e06da011c66d003a001400380d5037e00640ac837b072a09f42dd81290b1a01dc658805a803b0064854801387a2004c17481ad0cda006a009c019000a051c0b280130e9e05e411083d105c60ba40d6803f24ba412a00cc1710042001409f40139eba084a002c019000a001c009818b001605e400e8b870331007602a801b02fe00840b18907003a021a009c0210046004c01e8005000e00a407e83cc805300a4009803d001600140038055006a021438b802b02ca151404380651fed00ae7ae80228053008c009803d000a3d740ba4023802600f40058005000e084c0f28021036a241c0438055003b02140f5871680270a5c012801302e2079400ac0690e9d004e00480190026001417483cb073607cc0ba802d05d20f2c1cd80150fe2306a00ac32b001e035c05440138032002479e8022800b006400a80050042004c00e81b502c63cf40a6401d800a0074483808700521d3c110860f22aa10842f580708053001400980150032003c0148225035a06640cf822b005e01642ff40298e9e001200ec013000a005400c817904263cf40d64013802a0084002811b006900160108015001600640028009242e05b400481e50366004c021800f040a08d2009c17f00b6196c0954005801200540bf801923b2003c002805b173e196c65982211f32403a002c0090366059400a8055003a004c0c080b7000a246200ec0090052079200ac0090032008400a81b303ca005c00e83cd072a0da48f491d9001e016c0148cb2803b2e1c0b640158042002c00a81b50362007404d80e3037217041e885bd00be1324171858d020247ac6618051201d00a61108a4e803b0084015808f001d0056005811b0032038c00a8b87034200742e0401581c6006400a81e28033002c00c81870042001c12d800902ce046c005802104b61d3c00580190042096c0c380170242001c1108219001e15140c98d2d020e3bc40878fad14b6183c1ff9007019a08b44b34019801600640048f5d02cd008e01081b280171b44010804b001600d40b1802504e9002e02580210da2002c0118d2d1eba00a2011c04b0016013c439800f06261b448c180468017013c005805d004605940b685190d5e460c037405d809e0094005807f02c9013e027800b00421b4400d805d00e601f403fcee102b101f602a86d10036060403e801280e7))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30074 : (runProg 6 (evenMask 217) (s30074,get4 s30074 0) p30074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h80 h84 h91 h94 h100 h107 h108 h116 h117 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30074 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4379,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z808 80),Z5564,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1715,(R Z6980 u116 116),Z1715,Z1715⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨Z247,Z4748,Z247,Z247⟩,⟨Z1023,(R Z5699 u100 100),Z1023,Z1023⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7594 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2878⟩,⟨⟨(R u65 Z430 65),Z4949,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),Z5986,(R u84 Z1221 84),(R u84 Z1221 84)⟩,Z2083,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z621,Z5310,Z621,Z621⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6735,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u126 Z2388 126),Z3612⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4490 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5597 u100 100),Z864,Z864⟩,⟨Z1757,Z7145,Z1757,Z1757⟩,Z2658⟩,⟨⟨(R Z296 u69 69),Z4798,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5762,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1981 7),(R Z7741 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2928 u118 118)⟩,⟨⟨Z472,Z5010,Z472,Z472⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6114,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u108 Z2164 108),Z3322⟩,⟨⟨Z652,(R Z5360 u100 100),Z652,Z652⟩,⟨(R Z1574 u27 27),(R Z6840 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,Z2431,Z3696⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4587,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z905 84),Z5645,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1814 u100 100),(R Z7270 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R Z2688 u20 20)⟩,⟨⟨(R u71 Z330 71),(R Z4843 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z5788,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),(R Z7789 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z514 u27 27),(R Z5196 u100 100),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1340 u94 94),Z6426,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u108 (R u107 Z2272 107) 108),Z3386⟩,⟨⟨(R u7 Z716 7),Z5397,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1595,(R Z6867 u116 116),Z1595,Z1595⟩,(R (R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64) u176 176),Z4042⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4667,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),(R Z5670 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u117 Z1900 117),Z7383,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z2849 u53 53)⟩,⟨⟨(R u71 Z366 71),Z4880,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5845,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2052,(R u126 Z3205 126)⟩,⟨⟨(R u80 Z577 80),Z5258,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u91 Z1423 91),(R Z6566 u28 28),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2325,Z3498⟩,⟨⟨(R u80 Z787 80),(R Z5521 u100 100),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1654 u94 94),Z6898,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2507,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4411,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z5575,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1724,(R Z6994 u28 28),Z1724,Z1724⟩,(R (R Z2607 u116 116) u118 118)⟩,⟨⟨Z270,Z4773,Z270,Z270⟩,⟨Z1054,(R Z5706 u100 100),Z1054,Z1054⟩,⟨Z1957,Z7613,Z1957,Z1957⟩,Z2897⟩,⟨⟨Z446,Z4977,Z446,Z446⟩,⟨(R u84 Z1225 84),Z6002,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u121 Z2117 121),(R u126 Z3294 126)⟩,⟨⟨Z628,Z5333,Z628,Z628⟩,⟨Z1490,Z6742,Z1490,Z1490⟩,(R u126 Z2394 126),Z3642⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4506 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),Z5610,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1761 u100 100),Z7155,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2664 u116 116) u123 123)⟩,⟨⟨(R u7 Z305 7),Z4819,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1105,Z5767,Z1105,Z1105⟩,⟨(R u7 Z1990 7),(R Z7749 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z481,Z5019,Z481,Z481⟩,⟨(R u121 Z1280 121),(R Z6162 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u108 Z2177 108),Z3351⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5374,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1581,(R (R Z6846 u28 28) u116 116),Z1581,Z1581⟩,Z2437,Z3799⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4631,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,(R Z5655 u100 100),Z909,Z909⟩,⟨Z1824,Z7312,Z1824,Z1824⟩,(R u117 Z2758 117)⟩,⟨⟨Z334,(R Z4848 u100 100),Z334,Z334⟩,⟨(R u7 Z1146 7),Z5821,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z7806 u116 116),Z2030,Z2030⟩,(R u57 Z3019 57)⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5227,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1373 91),Z6450,(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R u108 Z2280 108),Z3417⟩,⟨⟨(R u7 Z723 7),Z5402,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,Z6884,Z1606,Z1606⟩,(R u108 Z2486 108),Z4071⟩⟩,⟨⟨⟨Z141,Z4698,Z141,Z141⟩,⟨(R u84 Z1002 84),(R Z5682 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u117 Z1909 117),(R Z7502 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z370 71),Z4887,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1197,Z5856,Z1197,Z1197⟩,Z2059,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u108 Z582 108),Z5266,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u91 (R u84 Z1428 84) 91),Z6610,(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,Z2336,Z3505⟩,⟨⟨(R u80 Z796 80),(R Z5526 u100 100),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u1 Z1672 1),Z6919,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2535 121),Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z5584,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z7029 u116 116),Z1734,Z1734⟩,Z2613⟩,⟨⟨Z288,Z4786,Z288,Z288⟩,⟨(R u117 Z1064 117),Z5725,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1965,(R Z7641 u116 116),Z1965,Z1965⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨Z456,(R Z4992 u100 100),Z456,Z456⟩,⟨Z1235,Z6026,Z1235,Z1235⟩,(R u121 (R u107 Z2125 107) 121),(R u126 Z3304 126)⟩,⟨⟨Z635,Z5345,Z635,Z635⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6754 u28 28),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2411,Z3649⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4535,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z894 84),Z5625,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1787 u43 43),(R Z7165 u116 116),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2669⟩,⟨⟨(R u7 Z317 7),Z4824,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5772,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R Z7754 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z486,Z5033,Z486,Z486⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6354,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u108 (R u107 Z2222 107) 108),Z3357⟩,⟨⟨(R u80 Z682 80),Z5380,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R u91 Z1585 91),(R Z6854 u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2443,Z3825⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4647,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5660 u100 100),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1831,Z7338,Z1831,Z1831⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4857,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z5827,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2038,(R Z7817 u116 116),Z2038,Z2038⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u107 Z532 107),Z5245,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u91 Z1384 91),(R Z6526 u116 116),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u108 (R Z2294 u100 100) 108),Z3427⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5409,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6889,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,(R u80 Z2490 80),Z4091⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4703,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),(R Z5687 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1924,(R (R Z7529 u28 28) u116 116),Z1924,Z1924⟩,Z2859⟩,⟨⟨(R u1 Z398 1),Z4895,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z5866,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2072,Z3245⟩,⟨⟨(R u108 Z587 108),Z5285,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u84 Z1434 84),(R Z6646 u116 116),(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R Z2345 u125 125),Z3521⟩,⟨⟨(R u80 Z800 80),(R Z5531 u100 100),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u65 Z1695 65),Z6925,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 (R u117 Z2544 117) 121),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4467,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5592 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z7105 u116 116),Z1744,Z1744⟩,Z2632⟩,⟨⟨Z292,Z4792,Z292,Z292⟩,⟨Z1077,Z5741,Z1077,Z1077⟩,⟨(R Z1974 u118 118),Z7713,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2924⟩,⟨⟨Z462,(R Z4997 u100 100),Z462,Z462⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6058,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),Z3318⟩,⟨⟨(R Z647 u69 69),(R Z5355 u100 100),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1556,Z6772,Z1556,Z1556⟩,(R Z2427 u43 43),Z3665⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4567,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z901 84),Z5630,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1791 u43 43),(R Z7249 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2677⟩,⟨⟨(R u71 Z322 71),(R Z4838 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,Z5777,Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z7771,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z490,Z5048,Z490,Z490⟩,⟨(R Z1336 u94 94),(R Z6394 u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u107 Z2233 107),Z3375⟩,⟨⟨(R u80 Z691 80),Z5392,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u91 Z1590 91),(R Z6861 u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2454,Z3895⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4655,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5665 u100 100),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1893,(R Z7357 u28 28),Z1893,Z1893⟩,Z2825⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4866,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1169 71),Z5835,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2045,(R Z7835 u116 116),Z2045,Z2045⟩,(R u108 Z3116 108)⟩,⟨⟨Z548,(R Z5252 u100 100),Z548,Z548⟩,⟨(R (R u91 Z1392 91) u123 123),(R Z6546 u28 28),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3446⟩,⟨⟨(R u71 Z746 71),Z5417,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u80 Z1642 80),Z6893,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u108 Z2497 108),Z4111⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4727,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5693 u100 100),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1937,(R Z7589 u28 28),Z1937,Z1937⟩,(R u117 Z2864 117)⟩,⟨⟨(R u65 Z422 65),Z4935,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),Z5958,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R Z2079 u100 100),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u108 (R u80 Z591 80) 108),Z5290,(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1447,(R Z6702 u116 116),Z1447,Z1447⟩,(R u126 Z2380 126),Z3550⟩,⟨⟨(R u80 Z804 80),Z5549,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u65 Z1703 65),(R Z6957 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 (R u117 Z2551 117) 121),Z4305⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4383,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z809 80),Z5566,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1718,(R Z6982 u28 28),Z1718,Z1718⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨Z267,Z4749,Z267,Z267⟩,⟨(R Z1046 u53 53),(R Z5700 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1951,(R (R Z7595 u28 28) u116 116),Z1951,Z1951⟩,Z2884⟩,⟨⟨(R u65 Z431 65),Z4950,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1222,(R Z5990 u28 28),Z1222,Z1222⟩,(R u57 Z2089 57),(R u126 Z3291 126)⟩,⟨⟨Z624,Z5312,Z624,Z624⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6738 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u126 Z2390 126),Z3613⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4494 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z5600,Z873,Z873⟩,⟨Z1758,(R Z7150 u116 116),Z1758,Z1758⟩,(R (R Z2660 u116 116) u123 123)⟩,⟨⟨(R Z297 u69 69),Z4813,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5763,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1984 7),(R Z7742 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2930 u116 116) u118 118)⟩,⟨⟨Z473,Z5013,Z473,Z473⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6126,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u108 Z2166 108),Z3323⟩,⟨⟨Z657,(R Z5361 u100 100),Z657,Z657⟩,⟨(R Z1578 u27 27),(R Z6841 u28 28),(R Z1578 u27 27),(R Z1578 u27 27)⟩,(R u107 Z2433 107),Z3754⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4623,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z906 84),Z5650,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1819,Z7273,Z1819,Z1819⟩,(R Z2689 u20 20)⟩,⟨⟨(R u71 Z331 71),(R Z4844 u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z5817,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z7798,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z515 u43 43),Z5197,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u91 Z1369 91),Z6430,(R u91 Z1369 91),(R u91 Z1369 91)⟩,(R u108 (R u107 Z2274 107) 108),Z3388⟩,⟨⟨(R u7 Z719 7),Z5398,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u91 Z1597 91),Z6875,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u108 Z2481 108),Z4043⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4671,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),(R Z5671 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1902,(R Z7390 u116 116),Z1902,Z1902⟩,Z2850⟩,⟨⟨(R u71 Z367 71),Z4881,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1182,Z5850,Z1182,Z1182⟩,Z2053,(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩,⟨⟨(R u80 Z578 80),Z5262,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u91 Z1424 91),Z6574,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2330,Z3500⟩,⟨⟨(R u80 Z788 80),(R Z5522 u100 100),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1659,(R Z6899 u116 116),Z1659,Z1659⟩,(R u57 Z2509 57),(R Z4205 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4415,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z5578,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1726,(R Z6995 u28 28),Z1726,Z1726⟩,(R (R Z2608 u116 116) u118 118)⟩,⟨⟨Z285,Z4776,Z285,Z285⟩,⟨(R u117 Z1056 117),(R Z5707 u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1959,(R Z7616 u116 116),Z1959,Z1959⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨Z450,(R Z4979 u100 100),Z450,Z450⟩,⟨(R u84 Z1226 84),Z6006,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u121 Z2119 121),(R u126 Z3301 126)⟩,⟨⟨Z629,Z5338,Z629,Z629⟩,⟨(R (R Z1495 u94 94) u125 125),Z6743,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2396,Z3644⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4510 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z888 u20 20),Z5614,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1762 u100 100),(R Z7156 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R Z2665 u123 123)⟩,⟨⟨(R u7 Z306 7),Z4820,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1108,Z5768,Z1108,Z1108⟩,⟨(R u7 Z1992 7),(R Z7751 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z483,Z5020,Z483,Z483⟩,⟨Z1288,(R Z6194 u28 28),Z1288,Z1288⟩,Z2187,Z3352⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5375,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1582,Z6848,Z1582,Z1582⟩,(R u107 Z2438 107),Z3800⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,(R Z5656 u100 100),Z910,Z910⟩,⟨Z1825,(R Z7322 u28 28),Z1825,Z1825⟩,(R u117 Z2761 117)⟩,⟨⟨(R u7 Z335 7),Z4851,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z5822,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2032,Z7809,Z2032,Z2032⟩,(R u57 Z3020 57)⟩,⟨⟨(R u91 Z522 91),Z5233,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u91 Z1375 91),(R Z6486 u116 116),(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u108 Z2281 108),Z3422⟩,⟨⟨(R u7 Z725 7),Z5403,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6885,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u108 (R u80 Z2487 80) 108),(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4699,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),(R Z5684 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u117 Z1911 117),(R Z7510 u116 116),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2855 117)⟩,⟨⟨Z387,Z4889,Z387,Z387⟩,⟨Z1202,Z5860,Z1202,Z1202⟩,Z2064,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u80 Z583 80),Z5267,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z6622 u116 116),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,Z2339,Z3506⟩,⟨⟨(R u80 Z797 80),(R Z5527 u100 100),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u65 Z1689 65),Z6920,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2538 117) 121),Z4251⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4451,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z5586,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z7046,Z1735,Z1735⟩,Z2619⟩,⟨⟨Z289,(R Z4787 u100 100),Z289,Z289⟩,⟨(R u117 Z1067 117),Z5730,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1968,(R (R Z7650 u28 28) u116 116),Z1968,Z1968⟩,Z2912⟩,⟨⟨Z457,(R Z4994 u100 100),Z457,Z457⟩,⟨(R u57 Z1242 57),Z6030,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2126 121),(R u126 Z3305 126)⟩,⟨⟨Z641,Z5350,Z641,Z641⟩,⟨(R Z1499 u125 125),Z6757,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2415,Z3651⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z895,Z5626,Z895,Z895⟩,⟨Z1788,(R Z7170 u116 116),Z1788,Z1788⟩,Z2671⟩,⟨⟨(R u71 Z319 71),Z4825,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5773,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z7757 u28 28) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2951 121)⟩,⟨⟨Z487,Z5034,Z487,Z487⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6358,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u108 (R u107 Z2224 107) 108),Z3359⟩,⟨⟨Z683,Z5381,Z683,Z683⟩,⟨(R u91 Z1586 91),Z6856,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u107 Z2444 107),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4650,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z940 u20 20),(R Z5661 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1834,Z7348,Z1834,Z1834⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z341 7),Z4860,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z5829,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2041,Z7824,Z2041,Z2041⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R Z5247 u100 100),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R u91 Z1389 91) u123 123),(R Z6534 u28 28),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,Z2295,Z3428⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5410,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u80 Z1638 80),Z6890,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u108 Z2491 108),Z4095⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4707,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1013 84),(R Z5688 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1925,(R Z7568 u28 28),Z1925,Z1925⟩,Z2860⟩,⟨⟨(R u65 Z415 65),Z4896,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1209 84),Z5868,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2076,Z3246⟩,⟨⟨(R u108 Z588 108),Z5286,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1435 84),Z6650,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2346 u125 125),Z3545⟩,⟨⟨(R u80 Z801 80),Z5540,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R u65 Z1698 65),Z6926,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2547 121),Z4275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4474 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z5593 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,Z7121,Z1746,Z1746⟩,(R Z2634 u179 179)⟩,⟨⟨Z293,Z4793,Z293,Z293⟩,⟨Z1079,Z5745,Z1079,Z1079⟩,⟨(R Z1975 u118 118),(R Z7716 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z2925 u116 116) u118 118)⟩,⟨⟨Z467,(R Z4999 u100 100),Z467,Z467⟩,⟨(R u121 Z1268 121),(R Z6062 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),Z3319⟩,⟨⟨(R Z649 u69 69),(R Z5356 u100 100),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1557,(R Z6808 u28 28),Z1557,Z1557⟩,(R u107 Z2428 107),Z3666⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4571,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z902 84),Z5631,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u107 Z1802 107),(R Z7250 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2678⟩,⟨⟨(R u71 Z327 71),(R Z4839 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),Z5780,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z7774 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z491,Z5049,Z491,Z491⟩,⟨(R Z1337 u94 94),Z6398,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R (R u107 Z2241 107) u123 123),Z3382⟩,⟨⟨(R u80 Z693 80),Z5394,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u91 Z1591 91),Z6863,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z4002 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4662,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),(R Z5666 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1894 u53 53),(R (R Z7360 u28 28) u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2830⟩,⟨⟨(R u71 Z363 71),Z4867,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5836,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,(R Z7846 u116 116),Z2047,Z2047⟩,(R (R Z3119 u116 116) u123 123)⟩,⟨⟨(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R Z5253 u100 100),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z569 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6550 u28 28),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3447⟩,⟨⟨(R u71 Z749 71),(R Z5509 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u80 Z1649 80),Z6894,(R u80 Z1649 80),(R u80 Z1649 80)⟩,(R u108 (R u80 Z2498 80) 108),Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4731,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5695 u100 100),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z7590 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u117 Z2865 117)⟩,⟨⟨(R u65 Z424 65),(R Z4940 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),Z5962,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2080,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z599,Z5296,Z599,Z599⟩,⟨Z1461,(R Z6710 u116 116),Z1461,Z1461⟩,(R u126 Z2382 126),Z3609⟩,⟨⟨(R u80 Z805 80),Z5560,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u65 Z1704 65),(R Z6961 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2560,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4391,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z810 80),Z5569,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1720,(R Z6990 u116 116),Z1720,Z1720⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨Z268,Z4750,Z268,Z268⟩,⟨(R Z1049 u53 53),(R Z5701 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1952,(R Z7596 u28 28),Z1952,Z1952⟩,Z2885⟩,⟨⟨Z436,Z4951,Z436,Z436⟩,⟨Z1223,Z5994,Z1223,Z1223⟩,(R u121 (R u107 Z2112 107) 121),(R u126 Z3292 126)⟩,⟨⟨Z625,(R Z5328 u100 100),Z625,Z625⟩,⟨Z1485,Z6740,Z1485,Z1485⟩,(R u126 Z2391 126),Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4502 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z5606,Z882,Z882⟩,⟨(R Z1759 u100 100),Z7152,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2661 u116 116) u123 123)⟩,⟨⟨(R Z298 u69 69),(R Z4814 u100 100),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5765,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),(R Z7743 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z476,Z5015,Z476,Z476⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6130 u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u108 Z2173 108),Z3324⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5362 u100 100),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1579 u27 27),(R Z6843 u28 28),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R u107 Z2434 107),Z3756⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4627,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,Z5652,Z907,Z907⟩,⟨Z1821,(R Z7276 u116 116),Z1821,Z1821⟩,(R Z2691 u20 20)⟩,⟨⟨(R u71 Z332 71),(R Z4846 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5818,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z7800,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5201,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R u91 Z1370 91),(R Z6442 u116 116),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u108 (R u107 Z2275 107) 108),Z3390⟩,⟨⟨(R u7 Z720 7),Z5400,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u91 Z1598 91),(R Z6876 u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2482,Z4055⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4674,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),(R Z5680 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u117 Z1903 117),Z7391,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4882,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1191,Z5854,Z1191,Z1191⟩,Z2055,Z3211⟩,⟨⟨(R u108 (R u80 Z579 80) 108),Z5263,(R u108 (R u80 Z579 80) 108),(R u108 (R u80 Z579 80) 108)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z6594 u116 116),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,Z2332,Z3501⟩,⟨⟨(R u80 Z794 80),(R Z5524 u100 100),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u1 Z1663 1),Z6900,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2515 57),Z4210⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4419,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),Z5579,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z6996 u28 28),Z1729,Z1729⟩,(R Z2611 u118 118)⟩,⟨⟨Z286,Z4782,Z286,Z286⟩,⟨(R u117 Z1058 117),Z5714,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1961,(R Z7625 u116 116),Z1961,Z1961⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨Z452,Z4983,Z452,Z452⟩,⟨(R u84 Z1227 84),Z6010,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u121 (R u107 Z2121 107) 121),(R u126 Z3302 126)⟩,⟨⟨Z631,(R Z5340 u100 100),Z631,Z631⟩,⟨(R (R Z1496 u94 94) u125 125),Z6745,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2401,Z3645⟩⟩,⟨⟨⟨Z35,Z4523,Z35,Z35⟩,⟨(R u84 Z891 84),Z5615,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,Z7158,Z1763,Z1763⟩,Z2667⟩,⟨⟨(R u7 Z315 7),Z4821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1114,Z5769,Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R Z7752 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z484,Z5029,Z484,Z484⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6226 u116 116),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u108 (R u107 Z2219 107) 108),Z3353⟩,⟨⟨(R u80 Z679 80),Z5376,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1583,Z6849,Z1583,Z1583⟩,(R u107 Z2439 107),Z3823⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4643,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,(R Z5657 u100 100),Z915,Z915⟩,⟨Z1828,(R Z7333 u28 28),Z1828,Z1828⟩,(R u117 Z2764 117)⟩,⟨⟨(R u7 Z337 7),Z4852,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),Z5825,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,(R Z7810 u116 116),Z2035,Z2035⟩,(R u57 Z3029 57)⟩,⟨⟨(R u107 Z523 107),(R Z5235 u100 100),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u91 Z1379 91),(R Z6494 u28 28),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2284 108),Z3424⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5405,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6887,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,Z2488,Z4079⟩⟩,⟨⟨⟨Z163,Z4701,Z163,Z163⟩,⟨(R u84 Z1007 84),(R Z5685 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u117 Z1914 117),(R Z7512 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2856⟩,⟨⟨(R u1 Z389 1),Z4891,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z5861,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2070,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u80 Z584 80),Z5270,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u91 Z1430 91),Z6634,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2342 u125 125),Z3517⟩,⟨⟨(R u80 Z798 80),(R Z5529 u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1692 65),(R Z6922 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2541 121),Z4259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4459,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z5588 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,(R Z7097 u28 28),Z1738,Z1738⟩,Z2620⟩,⟨⟨Z290,Z4788,Z290,Z290⟩,⟨(R Z1070 u69 69),Z5736,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z1971 u118 118),(R (R Z7695 u28 28) u116 116),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2913⟩,⟨⟨Z459,(R Z4995 u100 100),Z459,Z459⟩,⟨(R u57 Z1244 57),Z6046,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2128 121),(R u126 Z3306 126)⟩,⟨⟨Z644,(R Z5352 u100 100),Z644,Z644⟩,⟨Z1553,(R Z6762 u116 116),Z1553,Z1553⟩,(R Z2423 u43 43),Z3661⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4551,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z5627,Z897,Z897⟩,⟨(R Z1789 u43 43),(R Z7172 u116 116),(R Z1789 u43 43),(R Z1789 u43 43)⟩,Z2672⟩,⟨⟨(R u71 Z320 71),(R Z4826 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5774,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),(R (R Z7761 u28 28) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z488,Z5040,Z488,Z488⟩,⟨Z1322,(R Z6362 u28 28),Z1322,Z1322⟩,(R u107 Z2226 107),Z3372⟩,⟨⟨Z687,Z5390,Z687,Z687⟩,⟨Z1588,Z6858,Z1588,Z1588⟩,(R u107 Z2446 107),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4651,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5662 u100 100),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1837,(R Z7355 u28 28),Z1837,Z1837⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z344 7),Z4862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5830,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,(R Z7825 u116 116),Z2042,Z2042⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5248 u100 100),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z6538 u28 28),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,Z2310,Z3430⟩,⟨⟨(R u71 Z742 71),Z5411,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u80 Z1640 80),(R Z6891 u28 28),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u108 (R u80 Z2493 80) 108),Z4099⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4721,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1017 84),(R Z5690 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1928,(R Z7578 u28 28),Z1928,Z1928⟩,(R u117 Z2862 117)⟩,⟨⟨(R u65 Z418 65),Z4901,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,Z5872,Z1210,Z1210⟩,(R Z2077 u100 100),Z3247⟩,⟨⟨(R u80 Z589 80),Z5287,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u84 Z1437 84),(R Z6666 u116 116),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R Z2347 u125 125),Z3546⟩,⟨⟨(R u80 Z802 80),Z5543,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u65 Z1700 65),Z6931,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2548 121),Z4283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4482 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5595 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R Z7130 u28 28),Z1755,Z1755⟩,(R Z2635 u179 179)⟩,⟨⟨(R Z294 u69 69),Z4796,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1082,Z5750,Z1082,Z1082⟩,⟨(R Z1976 u118 118),(R Z7725 u116 116),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨Z469,(R Z5000 u100 100),Z469,Z469⟩,⟨(R u121 Z1270 121),Z6074,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3320⟩,⟨⟨(R Z650 u69 69),(R Z5357 u100 100),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1562,Z6811,Z1562,Z1562⟩,Z2429,Z3689⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4581,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z903 84),Z5636,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u107 Z1805 107),(R Z7252 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2680⟩,⟨⟨(R u71 Z328 71),(R Z4841 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),Z5781,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z7777,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z492,Z5054,Z492,Z492⟩,⟨Z1338,(R Z6410 u28 28),Z1338,Z1338⟩,(R u108 (R u107 Z2269 107) 108),Z3384⟩,⟨⟨(R Z703 u94 94),Z5395,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u91 Z1592 91),Z6864,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R (R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64) u176 176),Z4030⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4663,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5667 u100 100),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1897 u53 53),Z7365,(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z2832⟩,⟨⟨(R u71 Z364 71),Z4876,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),Z5837,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2048,(R u126 Z3200 126)⟩,⟨⟨(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R Z5256 u100 100),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z572 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u91 Z1421 91),(R Z6558 u28 28),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3489⟩,⟨⟨(R u71 Z751 71),Z5513,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1651 80),Z6895,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u108 (R u80 Z2499 80) 108),Z4119⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4737,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5696 u100 100),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7591 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u117 Z2866 117)⟩,⟨⟨(R u65 Z427 65),Z4944,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),Z5974,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2081 u100 100),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z609,Z5301,Z609,Z609⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6713,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 Z2384 126),Z3610⟩,⟨⟨(R u80 Z806 80),Z5561,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1706,(R Z6972 u28 28),Z1706,Z1706⟩,Z2576,Z4371⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4403,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,Z5570,Z811,Z811⟩,⟨Z1723,(R Z6993 u28 28),Z1723,Z1723⟩,Z2596⟩,⟨⟨Z269,(R Z4772 u100 100),Z269,Z269⟩,⟨(R u117 Z1053 117),(R Z5705 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1954,(R Z7610 u116 116),Z1954,Z1954⟩,Z2888⟩,⟨⟨Z440,Z4969,Z440,Z440⟩,⟨Z1224,Z5998,Z1224,Z1224⟩,(R u121 Z2115 121),(R u126 Z3293 126)⟩,⟨⟨Z626,Z5330,Z626,Z626⟩,⟨Z1487,Z6741,Z1487,Z1487⟩,(R u126 Z2393 126),Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4505 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z5609,Z884,Z884⟩,⟨(R Z1760 u100 100),Z7153,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2663 u116 116) u123 123)⟩,⟨⟨(R u7 Z304 7),Z4816,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1103,Z5766,Z1103,Z1103⟩,⟨(R u7 Z1987 7),(R (R Z7746 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z480,Z5018,Z480,Z480⟩,⟨(R u121 Z1279 121),Z6138,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u108 Z2175 108),Z3326⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5371,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1580 91),(R Z6845 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2435,Z3757⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4630,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,(R Z5653 u100 100),Z908,Z908⟩,⟨Z1822,(R Z7285 u116 116),Z1822,Z1822⟩,(R u117 Z2757 117)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4847 u100 100),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1145 7),Z5820,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z7801 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5206,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u91 Z1372 91),Z6446,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R u108 (R u107 Z2278 107) 108),Z3413⟩,⟨⟨(R u7 Z722 7),Z5401,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1603,(R Z6881 u116 116),Z1603,Z1603⟩,(R u108 Z2485 108),Z4067⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4687,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1001 84),(R Z5681 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u117 Z1905 117),(R Z7491 u28 28),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2853 117)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4886,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1196,Z5855,Z1196,Z1196⟩,Z2058,Z3231⟩,⟨⟨(R u108 Z581 108),Z5265,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u91 Z1426 91),Z6602,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2334,Z3503⟩,⟨⟨(R u80 Z795 80),(R Z5525 u100 100),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u1 Z1666 1),Z6918,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2516 57),Z4235⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4439,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),Z5580,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1732,(R (R Z6999 u28 28) u116 116),Z1732,Z1732⟩,(R (R Z2612 u116 116) u118 118)⟩,⟨⟨Z287,Z4785,Z287,Z287⟩,⟨Z1060,Z5715,Z1060,Z1060⟩,⟨Z1963,(R Z7633 u28 28),Z1963,Z1963⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨Z453,Z4989,Z453,Z453⟩,⟨Z1232,(R Z6022 u116 116),Z1232,Z1232⟩,(R u121 (R u107 Z2123 107) 121),(R u126 Z3303 126)⟩,⟨⟨Z632,Z5344,Z632,Z632⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6746 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2404,Z3647⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4527,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z892 84),Z5616,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1764 u100 100),(R Z7161 u116 116),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2668⟩,⟨⟨(R u7 Z316 7),Z4823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1123 u94 94),Z5771,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1995 7),(R Z7753 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z485,Z5031,Z485,Z485⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6350,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u108 (R u107 Z2220 107) 108),Z3355⟩,⟨⟨(R u80 Z680 80),Z5379,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u91 Z1584 91),Z6851,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u107 Z2440 107),Z3824⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4645,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z5658 u100 100),Z917,Z917⟩,⟨Z1830,Z7337,Z1830,Z1830⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R u7 Z338 7),Z4856,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5826,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2036,(R Z7815 u116 116),Z2036,Z2036⟩,Z3071⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5239,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u91 Z1381 91),Z6506,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2287 108),Z3425⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5406,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z6888,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,(R u80 Z2489 80),Z4083⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4702,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1008 84),(R Z5686 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1919 u69 69),(R Z7520 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2858⟩,⟨⟨(R u1 Z392 1),Z4892,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z5862,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2071,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u108 (R u80 Z585 80) 108),Z5275,(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R u84 Z1431 84),Z6642,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R Z2344 u125 125),Z3519⟩,⟨⟨(R u80 Z799 80),(R Z5530 u100 100),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u65 Z1694 65),Z6923,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2542 121),Z4263⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z5590 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,Z7100,Z1743,Z1743⟩,Z2623⟩,⟨⟨Z291,Z4791,Z291,Z291⟩,⟨Z1076,Z5740,Z1076,Z1076⟩,⟨(R Z1973 u118 118),(R Z7710 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2914⟩,⟨⟨Z460,(R Z4996 u100 100),Z460,Z460⟩,⟨(R u57 Z1245 57),Z6054,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2136,Z3315⟩,⟨⟨(R Z646 u69 69),(R Z5353 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1555,(R Z6769 u28 28),Z1555,Z1555⟩,(R Z2426 u43 43),Z3663⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4559,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z899,Z5629,Z899,Z899⟩,⟨(R Z1790 u43 43),(R Z7217 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,Z2674⟩,⟨⟨(R u71 Z321 71),Z4836,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5776,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R (R Z7768 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z489,Z5045,Z489,Z489⟩,⟨Z1328,Z6374,Z1328,Z1328⟩,(R u107 Z2230 107),Z3373⟩,⟨⟨(R u80 Z689 80),Z5391,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1589,Z6860,Z1589,Z1589⟩,Z2451,Z3868⟩⟩,⟨⟨⟨Z88,Z4654,Z88,Z88⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5664 u100 100),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1871,(R Z7356 u28 28),Z1871,Z1871⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z361 71),Z4865,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5831,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2044,(R Z7830 u116 116),Z2044,Z2044⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z546,(R Z5250 u100 100),Z546,Z546⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z6542 u28 28),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3443⟩,⟨⟨(R u71 Z745 71),Z5415,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1641,Z6892,Z1641,Z1641⟩,(R u80 Z2495 80),Z4103⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4723,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5691 u100 100),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1931,(R Z7588 u28 28),Z1931,Z1931⟩,(R u117 Z2863 117)⟩,⟨⟨(R u65 Z421 65),Z4903,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1212,Z5954,Z1212,Z1212⟩,(R Z2078 u100 100),Z3257⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z5289,(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R u84 Z1438 84),(R Z6682 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 Z2377 126),Z3547⟩,⟨⟨(R u80 Z803 80),Z5544,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1701 65),(R Z6949 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 (R u117 Z2550 117) 121),Z4295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4485 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5596 u100 100),Z859,Z859⟩,⟨Z1756,(R (R Z7135 u28 28) u116 116),Z1756,Z1756⟩,Z2655⟩,⟨⟨(R Z295 u69 69),Z4797,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1088,Z5752,Z1088,Z1088⟩,⟨Z1977,(R (R Z7739 u28 28) u116 116),Z1977,Z1977⟩,(R (R Z2927 u116 116) u118 118)⟩,⟨⟨Z470,(R Z5001 u100 100),Z470,Z470⟩,⟨(R u121 Z1271 121),(R Z6094 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),Z3321⟩,⟨⟨(R Z651 u69 69),(R Z5358 u100 100),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1563,Z6832,Z1563,Z1563⟩,Z2430,Z3691⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4583,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z904 84),Z5641,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u107 Z1808 107),(R (R Z7255 u28 28) u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2683⟩,⟨⟨(R u71 Z329 71),(R Z4842 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5786,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R Z7780 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z493,Z5056,Z493,Z493⟩,⟨(R Z1339 u94 94),Z6422,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u108 (R u107 Z2271 107) 108),Z3385⟩,⟨⟨Z705,Z5396,Z705,Z705⟩,⟨Z1594,Z6866,Z1594,Z1594⟩,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z4041⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5669 u100 100),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1899,(R Z7375 u116 116),Z1899,Z1899⟩,(R Z2848 u53 53)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4877,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1174 71),Z5841,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2049,(R u126 Z3202 126)⟩,⟨⟨(R u80 Z573 80),(R Z5257 u100 100),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z6562 u28 28) u116 116),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,Z2323,Z3491⟩,⟨⟨(R u80 Z785 80),Z5519,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u80 Z1652 80),Z6896,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u80 Z2500 80),Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4745,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5697 u100 100),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7592 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2876⟩,⟨⟨(R u65 Z428 65),Z4946,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),Z5978,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2082 u100 100),(R Z3261 u125 125)⟩,⟨⟨Z620,Z5305,Z620,Z620⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6724,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u126 Z2386 126),Z3611⟩,⟨⟨(R u80 Z807 80),Z5563,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1712,Z6976,Z1712,Z1712⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4374 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30074 ok30074)
