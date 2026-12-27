import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s27573 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9328721978) (lf 90117) (lf 90117)) (node (lf 11611185315) (lf 981883680853540916) (lf 11611185315) (lf 11611185315)) (node (lf 12101532526851584983048) (lf 136347898544230) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 3449251) (lf 828759098391920660) (lf 3449251) (lf 3449251))) (node (node (lf 1155085) (lf 1008926172358901850) (lf 1155085) (lf 1155085)) (node (lf 846773498580123812) (lf 864791190858891318) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 52232641372183) (lf 891789696731021320) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522869) (lf 7231844337501482516506) (lf 3522869) (lf 3522869))) (node (node (lf 14295670933) (lf 85766739279900) (lf 14295670933) (lf 14295670933)) (node (lf 105015642742935) (lf 1026940568519524410) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206689) (lf 909818389160312840) (lf 15101206689) (lf 15101206689)) (node (lf 3285391) (lf 7674701308757696561188) (lf 3285391) (lf 3285391))) (node (node (lf 2214846487) (lf 819749697026965548) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 1117012562409111624) (lf 106115691389105) (lf 106115691389105)) (node (lf 2007267) (lf 8191029985643268849676) (lf 2007267) (lf 2007267)) (node (lf 94561892663307) (lf 7674737351848366751806) (lf 94561892663307) (lf 94561892663307)))) (node (node (node (lf 1138823) (lf 1008911878707740736) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 981883680853655604) (lf 1368103) (lf 1368103)) (node (lf 14832771213) (lf 134705744510984) (lf 14832771213) (lf 14832771213)) (node (lf 3244303) (lf 8191246162823429537812) (lf 3244303) (lf 3244303))) (node (node (lf 647199) (lf 123153758814219) (lf 647199) (lf 647199)) (node (lf 167130062790702) (lf 1008906378532274230) (lf 167130062790702) (lf 167130062790702)) (node (lf 1558295504352788506) (lf 1044916484389896200) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3547567) (lf 999900282681540634) (lf 3547567) (lf 3547567))) (node (node (lf 1319063) (lf 981870486714122268) (lf 1319063) (lf 1319063)) (node (lf 16711622839) (lf 1008911876090298432) (lf 16711622839) (lf 16711622839)) (node (lf 7047258181) (lf 107764488110088) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 7305793449980110340134) (lf 3187075) (lf 3187075))) (node (node (lf 12819095703) (lf 864785693300752428) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 116556688965716) (lf 4765294659) (lf 4765294659)) (node (lf 8121147495) (lf 828753600296828940) (lf 8121147495) (lf 8121147495)) (lf 94566456066055))) (node (node (node (lf 2483134469) (lf 9060532296) (lf 2483134469) (lf 2483134469)) (node (lf 15637815461) (lf 1116991671688151092) (lf 15637815461) (lf 15637815461)) (node (lf 184723389923400) (lf 1103496268921569316) (lf 184723389923400) (lf 184723389923400)) (node (lf 3277083) (lf 8191075027137100775446) (lf 3277083) (lf 3277083))) (node (node (lf 1204243) (lf 136347898544139) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 1116992771199909942) (lf 12282405043) (lf 12282405043)) (node (lf 1810645) (lf 101165404733448) (lf 1810645) (lf 1810645)) (node (lf 3178833) (lf 7305658338692754096160) (lf 3178833) (lf 3178833))) (node (node (lf 8043492070650799079562) (lf 8265123215508996046876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559221) (lf 1116998268757917760) (lf 12953559221) (lf 12953559221)) (node (lf 1908841) (lf 909835981346619400) (lf 1908841) (lf 1908841)) (node (lf 774704900767711243) (lf 7305793452179133595690) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 123708011454623) (lf 981879282807259180) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953868501719538221060) (lf 1026940568519524438) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16712130793) (lf 1044936278015803404) (lf 16712130793) (lf 16712130793)) (lf 981883683873701940))) (node (node (node (lf 1237127) (lf 1117009263874179083) (lf 1237127) (lf 1237127)) (node (lf 3288703019) (lf 1116991672091082804) (lf 3288703019) (lf 3288703019)) (node (lf 14698569875) (lf 1103496271069052996) (lf 14698569875) (lf 14698569875)) (node (lf 3227943) (lf 7305766419586253045782) (lf 3227943) (lf 3227943))) (node (node (lf 46731190509573) (lf 810733699665920028) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002839869819446395028) (lf 6845694010) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15034212570) (lf 936836688792256520) (lf 15034212570) (lf 15034212570)) (node (lf 3490139) (lf 8560172043696106668064) (lf 3490139) (lf 3490139))) (node (node (lf 86322065875085) (lf 810742494819418156) (lf 86322065875085) (lf 86322065875085)) (node (lf 69823216705591) (lf 1116998269160849472) (lf 69823216705591) (lf 69823216705591)) (node (lf 1908913) (lf 6493920523659648335884) (lf 1908913) (lf 1908913)) (node (lf 1008892087766876188) (lf 936856486981271620) (lf 1008892087766876188) (lf 1008892087766876188))) (node (node (lf 3422871587) (lf 1116987273641771052) (lf 3422871587) (lf 3422871587)) (node (lf 98531217785703672605851654) (lf 1008926171754922074) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1720444884563509310) (lf 7674521155976508391444) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 100064618414134)))) (node (node (node (node (lf 155659) (lf 119852807700491) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 1116991671687921716) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698504387) (lf 134700912082952) (lf 14698504387) (lf 14698504387)) (node (lf 3178761) (lf 8560081965106489327636) (lf 3178761) (lf 3178761))) (node (node (lf 95118293082253) (lf 119853613269003) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580074636) (lf 981884780365283382) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12618104422856248672278) (lf 1044912086343319560) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3522871) (lf 828753601236353050) (lf 3522871) (lf 3522871))) (node (node (lf 7822230220957683957892) (lf 1026906483658801180) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 123152148201530) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 792726996127137800) (lf 6913040483) (lf 6913040483)) (node (lf 3424627) (lf 828759099599880230) (lf 3424627) (lf 3424627))) (node (node (lf 4228112411) (lf 954857684640153644) (lf 4228112411) (lf 4228112411)) (node (lf 106115557171377) (lf 1117015860944044104) (lf 106115557171377) (lf 106115557171377)) (node (lf 2023635) (lf 7305604284502109274124) (lf 2023635) (lf 2023635)) (node (lf 954857688331354156) (lf 8560226103384309628990) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 1204363) (lf 105559961894923) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1116991671688036404) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120960239353996) (lf 1103496267310956556) (lf 120960239353996) (lf 120960239353996)) (node (lf 3195157) (lf 8560226080294565445652) (lf 3195157) (lf 3195157))) (node (node (lf 1187975) (lf 125353654534244) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 100064014549046) (lf 106114751766673) (lf 106114751766673)) (node (lf 999920078253867210) (lf 747680004065902600) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3227975) (lf 7674737332057157451802) (lf 3227975) (lf 3227975))) (node (node (lf 1515681) (lf 1116978477548503068) (lf 1515681) (lf 1515681)) (node (lf 1515701) (lf 105561572573248) (lf 1515701) (lf 1515701)) (node (lf 128108474425541) (lf 122058139484168) (lf 128108474425541) (lf 128108474425541)) (node (lf 3383707) (lf 8191246172719034187814) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 94563771940908) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 981901275455766612) (lf 13356277955) (lf 13356277955)) (node (lf 8523800663) (lf 828755799320117260) (lf 8523800663) (lf 8523800663)) (lf 819754091852234763))) (node (node (node (lf 10000375941) (lf 136347495497739) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432230564) (lf 981883681659109428) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1712273) (lf 134702523826218) (lf 1712273) (lf 1712273)) (node (lf 3490077) (lf 828753600967917590) (lf 3490077) (lf 3490077))) (node (node (lf 10134659219) (lf 7084324429206577840156) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 105558888153146) (lf 12282388627) (lf 12282388627)) (node (lf 53332690034775) (lf 936833390257324040) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375445) (lf 8560054950105794822176) (lf 3375445) (lf 3375445))) (node (node (lf 1286173) (lf 981870489130188828) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 981890278728876096) (lf 12685058205) (lf 12685058205)) (node (lf 66527500738633) (lf 936859778536783880) (lf 66527500738633) (lf 66527500738633)) (node (lf 85765799510027) (lf 999900284157935664) (lf 85765799510027) (lf 85765799510027))) (node (node (lf 106113677893777) (lf 1116987273641639980) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369674949) (lf 1026943867054456918) (lf 15369674949) (lf 15369674949)) (node (lf 9445854497302812360888) (lf 7305793435686459179020) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 1026919677798285319))) (node (node (node (lf 1188989884648439812) (lf 119856096297046) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3288703013) (lf 100061329965110) (lf 3288703013) (lf 3288703013)) (node (lf 186922681647124) (lf 1103509465343000646) (lf 186922681647124) (lf 186922681647124)) (node (lf 3244331) (lf 7674728322658879438870) (lf 3244331) (lf 3244331))) (node (node (lf 10182981046450943836164) (lf 8412526031313100505116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 981901273039798330) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967062686) (lf 765702099425329160) (lf 14967062686) (lf 14967062686)) (node (lf 3375457) (lf 8560181050895361425440) (lf 3375457) (lf 3375457))) (node (node (lf 103914654638221) (lf 8043591158634331406380) (lf 103914654638221) (lf 103914654638221)) (node (lf 12886466742) (lf 116555078336584) (lf 12886466742) (lf 12886466742)) (node (lf 17248886961) (lf 7305577262904345001996) (lf 17248886961) (lf 17248886961)) (node (lf 85770967498780) (lf 936857586492899398) (lf 85770967498780) (lf 85770967498780))) (node (node (lf 12013838499) (lf 7084369478396991160372) (lf 12013838499) (lf 12013838499)) (node (lf 1630342) (lf 1117012562409209946) (lf 1630342) (lf 1630342)) (node (lf 2105569) (lf 8559982885914686996500) (lf 2105569) (lf 2105569)) (lf 1008906381149601846)))) (node (node (node (node (lf 548883) (lf 6845579275) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 864790090273521716) (lf 15369347237) (lf 15369347237)) (node (lf 14027415749) (lf 134701985955848) (lf 14027415749) (lf 14027415749)) (node (lf 3293449) (lf 7305766418486741418004) (lf 3293449) (lf 3293449))) (node (node (lf 10537246853) (lf 119856096591962) (lf 10537246853) (lf 10537246853)) (node (lf 3154468903) (lf 1116992771199664182) (lf 3154468903) (lf 3154468903)) (node (lf 2040021) (lf 747678904554258440) (lf 2040021) (lf 2040021)) (node (lf 3506491) (lf 7305676349792728727578) (lf 3506491) (lf 3506491))) (node (node (lf 10256777044239291965446) (lf 7822284264148849655836) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115288719541) (lf 1117018059967332410) (lf 106115288719541) (lf 106115288719541)) (node (lf 15369789635) (lf 936842186350477320) (lf 15369789635) (lf 15369789635)) (node (lf 3252619) (lf 882806693175001126) (lf 3252619) (lf 3252619))) (node (node (lf 6375858207) (lf 1116987273641410604) (lf 6375858207) (lf 6375858207)) (node (lf 141300197630113) (lf 136347495743560) (lf 141300197630113) (lf 141300197630113)) (node (lf 1728691) (lf 6493974566855176880140) (lf 1728691) (lf 1728691)) (node (lf 1008900880973791243) (lf 8560226106682844512324) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 1597587) (lf 116557292929096) (lf 1597587) (lf 1597587)) (node (lf 100066766635142) (lf 8265096207105371308084) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436465223) (lf 1103496267847827476) (lf 5436465223) (lf 5436465223)) (node (lf 3211543) (lf 7674539171474529533974) (lf 3211543) (lf 3211543))) (node (node (lf 86871083401350) (lf 125352782102539) (lf 86871083401350) (lf 86871083401350)) (node (lf 1581233) (lf 9150566945342316298294) (lf 1581233) (lf 1581233)) (node (lf 999919527894007962) (lf 882787994900283400) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424585) (lf 6493992592248802672672) (lf 3424585) (lf 3424585))) (node (node (lf 85231410240267290920763402) (lf 9150539909450900865052) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711688377) (lf 8412670166292385923136) (lf 16711688377) (lf 16711688377)) (node (lf 1099005867797004452) (lf 936853181466918920) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3539327) (lf 8191291208715307974694) (lf 3539327) (lf 3539327))) (node (node (lf 1297089471455674396) (lf 94564845682732) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 13624729795) (lf 1008922873220038740) (lf 13624729795) (lf 13624729795)) (node (lf 7986667575) (lf 7305703363693911605260) (lf 7986667575) (lf 7986667575)) (lf 864790088797028363))) (node (node (node (lf 13221666949) (lf 9329164360) (lf 13221666949) (lf 13221666949)) (node (lf 127555698294948) (lf 1008905279423381556) (lf 127555698294948) (lf 127555698294948)) (node (lf 6107603027) (lf 1103496269726875696) (lf 6107603027) (lf 6107603027)) (node (lf 3244321) (lf 8191102048734865047574) (lf 3244321) (lf 3244321))) (node (node (lf 10403111059) (lf 8043555121041219354652) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856916) (lf 105559961894970) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332690001999) (lf 747685501624123400) (lf 53332690001999) (lf 53332690001999)) (node (lf 3490133) (lf 882806692772347936) (lf 3490133) (lf 3490133))) (node (node (lf 18143888187405) (lf 1008892086894460956) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356244535) (lf 1008911876493148224) (lf 35738356244535) (lf 35738356244535)) (node (lf 16712016101) (lf 1044949469739221000) (lf 16712016101) (lf 16712016101)) (node (lf 954848888546885643) (lf 8191237171017337569328) (lf 954848888546885643) (lf 954848888546885643))) (node (node (lf 15100813457) (lf 9150566939844758159404) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 1117018059967332438) (lf 1630279) (lf 1630279)) (node (lf 2007261) (lf 8560181039900245147660) (lf 2007261) (lf 2007261)) (lf 1116991672695062580))) (node (node (node (lf 106507) (lf 125353654517846) (lf 106507) (lf 106507)) (node (lf 103915728511147) (lf 100062403706934) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916741) (lf 675616911396012040) (lf 14295916741) (lf 14295916741)) (node (lf 3211569) (lf 8191246163922941165590) (lf 3211569) (lf 3211569))) (node (node (lf 14295408787) (lf 7084369465202851627036) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091763) (lf 116556688949306) (lf 105015777091763) (lf 105015777091763)) (node (lf 193520556818464) (lf 891802890870751240) (lf 193520556818464) (lf 193520556818464)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))) (node (node (lf 6936696433977169445004) (lf 819749694074175532) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581121) (lf 123151745466440) (lf 1581121) (lf 1581121)) (node (lf 974947) (lf 8559955859918876213260) (lf 974947) (lf 974947)) (node (lf 1116978477548142603) (lf 1044946176573243466) (lf 1116978477548142603) (lf 1116978477548142603))) (node (node (lf 15235113123) (lf 8043600170231632674868) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 9150612004428334268512) (lf 57729796874311) (lf 57729796874311)) (node (lf 3187075) (lf 8560009907512451268628) (lf 3187075) (lf 3187075)) (lf 100064618659894)))) (node (node (node (node (lf 1138821) (lf 954868679756480519) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 864790091347263540) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624713357) (lf 134703462531080) (lf 13624713357) (lf 13624713357)) (node (lf 3244301) (lf 7674728321559367811092) (lf 3244301) (lf 3244301))) (node (node (lf 253963) (lf 123152148201483) (lf 253963) (lf 253963)) (node (lf 35737416622125) (lf 8265096208204882935862) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232909840411) (lf 891794094777597960) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408193) (lf 855785094605422618) (lf 3408193) (lf 3408193))) (node (node (lf 12282224791) (lf 8412580074508629049372) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 136347898544186) (lf 12953526455) (lf 12953526455)) (node (lf 1876069) (lf 891809487940616200) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 999900283486847014) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 864785692227010604) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933595480224) (lf 1008922871206690900) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2007253) (lf 7674566187574735667212) (lf 2007253) (lf 2007253)) (node (lf 94564845453323) (lf 8560289158177139441734) (lf 94564845453323) (lf 94564845453323)))) (node (node (node (lf 1409359877) (lf 125351037042695) (lf 1409359877) (lf 1409359877)) (node (lf 12416589991) (lf 981883680853770292) (lf 12416589991) (lf 12416589991)) (node (lf 6375989319) (lf 1103490771094913056) (lf 6375989319) (lf 6375989319)) (node (lf 3326231) (lf 7010483406417541988374) (lf 3326231) (lf 3326231))) (node (node (lf 11879587985) (lf 136348770959462) (lf 11879587985) (lf 11879587985)) (node (lf 3557187619) (lf 1008906380545622070) (lf 3557187619) (lf 3557187619)) (node (lf 14832853149) (lf 999881586956746760) (lf 14832853149) (lf 14832853149)) (node (lf 3195211) (lf 7674584212968361459744) (lf 3195211) (lf 3195211))) (node (node (lf 120407194837147) (lf 1026906483659030556) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629418) (lf 981890277923536960) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 57731273252903) (lf 909834881834975240) (lf 57731273252903) (lf 57731273252903)) (node (lf 9060401163) (lf 936849888971980842) (lf 9060401163) (lf 9060401163))) (node (node (lf 106113677910173) (lf 8043735273822407524396) (lf 106113677910173) (lf 106113677910173)) (node (lf 1613893) (lf 1117009263874326612) (lf 1613893) (lf 1613893)) (node (lf 206716307161192) (lf 891813890684928012) (lf 206716307161192) (lf 206716307161192)) (lf 954862086109429812))) (node (node (node (lf 73735) (lf 981901273039798283) (lf 73735) (lf 73735)) (node (lf 94569476931722) (lf 9150611980239078457396) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698586323) (lf 134704134553680) (lf 14698586323) (lf 14698586323)) (node (lf 3195173) (lf 891813891356016662) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 9150359765465805717532) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 5771952186) (lf 103915996995733) (lf 103915996995733)) (node (lf 52232909938767) (lf 855771894291628040) (lf 52232909938767) (lf 52232909938767)) (node (lf 3490135) (lf 1044936279357980704) (lf 3490135) (lf 3490135))) (node (node (lf 88521223397525) (lf 1116978477548748828) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356211759) (lf 9150611986836148224064) (lf 35738356211759) (lf 35738356211759)) (node (lf 15168258218) (lf 5903624713299868942348) (lf 15168258218) (lf 15168258218)) (node (lf 981870489734168604) (lf 891817192172601406) (lf 981870489734168604) (lf 981870489734168604))) (node (node (lf 1335331) (lf 1008900882987483180) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 136347898544214) (lf 56630151028807) (lf 56630151028807)) (node (lf 210015244697694) (lf 8560289126291302236172) (lf 210015244697694) (lf 210015244697694)) (lf 98965375664180))) (node (node (node (lf 1155211) (lf 136348502523990) (lf 1155211) (lf 1155211)) (node (lf 103915460059277) (lf 864791189785149494) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641470535) (lf 765688905285599240) (lf 52232641470535) (lf 52232641470535)) (node (lf 3391797) (lf 8560226081394077073430) (lf 3391797) (lf 3391797))) (node (node (lf 12147990677) (lf 8264961085922410414108) (lf 12147990677) (lf 12147990677)) (node (lf 101717107859607) (lf 6845808698) (lf 101717107859607) (lf 101717107859607)) (node (lf 17248821471) (lf 101166210138120) (lf 17248821471) (lf 17248821471)) (node (lf 3408231) (lf 891813892295540772) (lf 3408231) (lf 3408231))) (node (node (lf 8117414155484147122316) (lf 819749695953223724) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047604256) (lf 8456421448) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 811059) (lf 7231799293808627335180) (lf 811059) (lf 811059)) (node (lf 810742494416699403) (lf 7305793463174249873470) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 55528894341157) (lf 864790088797077556) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 1117015861346893920) (lf 44535120437257) (lf 44535120437257)) (node (lf 3252619) (lf 7231871355800711905300) (lf 3252619) (lf 3252619)) (lf 105562176487482))))) (node (node (node (node (node (lf 155653) (lf 116553870163975) (lf 155653) (lf 155653)) (node (lf 12148056227) (lf 1008905279020417076) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 134699569741832) (lf 1663051) (lf 1663051)) (node (lf 3514795) (lf 7231916391796985692180) (lf 3514795) (lf 3514795))) (node (node (lf 9887652997285959254020) (lf 1008926169741606923) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 792728653582860428) (lf 864791192469504054) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 65427317907479) (lf 909804095508938760) (lf 65427317907479) (lf 65427317907479)) (node (lf 3359031) (lf 7305631313796454940698) (lf 3359031) (lf 3359031))) (node (node (lf 117108525670533) (lf 954848888547131420) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 1117012562409111610) (lf 135802505322663) (lf 135802505322663)) (node (lf 17248821409) (lf 936839987327189000) (lf 17248821409) (lf 17248821409)) (node (lf 3482023) (lf 7674728330355460833316) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 819749698637578284) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744825) (lf 119855223881800) (lf 141300197744825) (lf 141300197744825)) (node (lf 2007251) (lf 8559964867118130970636) (lf 2007251) (lf 2007251)) (node (lf 94567328596012) (lf 8191246185913173721150) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1204359) (lf 1008911876090232843) (lf 1204359) (lf 1204359)) (node (lf 30239724199971) (lf 1008905279020531764) (lf 30239724199971) (lf 30239724199971)) (node (lf 14832672909) (lf 1103463281961631756) (lf 14832672909) (lf 14832672909)) (node (lf 3260687) (lf 8560181044298291658772) (lf 3260687) (lf 3260687))) (node (node (lf 647215) (lf 123154631475296) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 1026920777310191670) (lf 12953460909) (lf 12953460909)) (node (lf 122610379350171) (lf 693636807732150280) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195205) (lf 7453340374375221149722) (lf 3195205) (lf 3195205))) (node (node (lf 1515671) (lf 1008892084880998428) (lf 1515671) (lf 1515671)) (node (lf 12953526453) (lf 1026926274868215872) (lf 12953526453) (lf 12953526453)) (node (lf 7047258149) (lf 108863999754248) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 7674728331454972461094) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 9150449846254446313516) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 8265123246295321624660) (lf 5033730115) (lf 5033730115)) (node (lf 8121147479) (lf 7305658327697637818380) (lf 8121147479) (lf 8121147479)) (lf 94567060717612))) (node (node (node (lf 4630618117) (lf 6845693963) (lf 4630618117) (lf 4630618117)) (node (lf 15637880997) (lf 98964502921268) (lf 15637880997) (lf 15637880997)) (node (lf 184724396580942) (lf 1103509463061299236) (lf 184724396580942) (lf 184724396580942)) (node (lf 3375389) (lf 8560009908611962896406) (lf 3375389) (lf 3375389))) (node (node (lf 1543675923) (lf 6641602571436743295004) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 100064014680118) (lf 12148170915) (lf 12148170915)) (node (lf 14832803997) (lf 882790193923571720) (lf 14832803997) (lf 14832803997)) (node (lf 3211601) (lf 7674593220167616217120) (lf 3211601) (lf 3211601))) (node (node (lf 981871590655615114) (lf 8412697168098940895260) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12953559213) (lf 105561572687936) (lf 12953559213) (lf 12953559213)) (node (lf 66527500755045) (lf 936857579513495560) (lf 66527500755045) (lf 66527500755045)) (node (lf 774704907143184412) (lf 8560181056392919564330) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 10805813393) (lf 1008900880974135340) (lf 10805813393) (lf 10805813393)) (node (lf 14295802051) (lf 119853613269078) (lf 14295802051) (lf 14295802051)) (node (lf 17249018089) (lf 7305766414088694906892) (lf 17249018089) (lf 17249018089)) (lf 981883680853491723))) (node (node (node (lf 1368199) (lf 116556688949259) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 864791188308705334) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1103509465208782916) (lf 1744981) (lf 1744981)) (node (lf 3260711) (lf 8191210135125922136086) (lf 3260711) (lf 3260711))) (node (node (lf 46732801187861) (lf 7822230220953321111580) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857884217955877012) (lf 136347495497786) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123160269373598) (lf 999887084514967560) (lf 123160269373598) (lf 123160269373598)) (node (lf 3539291) (lf 7453376406470775062560) (lf 3539291) (lf 3539291))) (node (node (lf 103914386186389) (lf 7084360466799689891884) (lf 103914386186389) (lf 103914386186389)) (node (lf 69823216705583) (lf 981901273039798344) (lf 69823216705583) (lf 69823216705583)) (node (lf 2105553) (lf 828743704692031500) (lf 2105553) (lf 2105553)) (node (lf 1026906486007955484) (lf 999906881764573252) (lf 1026906486007955484) (lf 1026906486007955484))) (node (node (lf 6644097059) (lf 94566456541228) (lf 6644097059) (lf 6644097059)) (node (lf 98531217821735768159698950) (lf 1026940568653824090) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2105593) (lf 8559964871516177481748) (lf 2105593) (lf 2105593)) (lf 954863185621057590)))) (node (node (node (node (lf 286731) (lf 125351036928011) (lf 286731) (lf 286731)) (node (lf 125906229436579) (lf 98964502691892) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663171) (lf 134701180551176) (lf 1663171) (lf 1663171)) (node (lf 3211529) (lf 891813891221798932) (lf 3211529) (lf 3211529))) (node (node (lf 10537279629) (lf 1117012563415990362) (lf 10537279629) (lf 10537279629)) (node (lf 3288719403) (lf 1008906378532159542) (lf 3288719403) (lf 3288719403)) (node (lf 12618104419007622332438) (lf 675621309442588680) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3359035) (lf 7305658335394219212826) (lf 3359035) (lf 3359035))) (node (node (lf 1237015) (lf 1116978477548388380) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1117015860944044090) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6913024067) (lf 882798990016725000) (lf 6913024067) (lf 6913024067)) (node (lf 3473779) (lf 7305703377987562766374) (lf 3473779) (lf 3473779))) (node (node (lf 6375596059) (lf 94563771826220) (lf 6375596059) (lf 6375596059)) (node (lf 106115557171361) (lf 123153758814280) (lf 106115557171361) (lf 106115557171361)) (node (lf 2023603) (lf 8559982881516640485388) (lf 2023603) (lf 2023603)) (node (lf 94567328825388) (lf 8560289153779092930622) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 1335435) (lf 1116998269764829248) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 98964502806580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120959836651660) (lf 1103509461450686476) (lf 120959836651660) (lf 120959836651660)) (node (lf 3227925) (lf 8560289130689348747284) (lf 3227925) (lf 3227925))) (node (node (lf 1302673) (lf 1117018060974129252) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 8265123229802647207990) (lf 12953460909) (lf 12953460909)) (node (lf 999920078253867162) (lf 765694402843820040) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260743) (lf 8191246166121964421146) (lf 3260743) (lf 3260743))) (node (node (lf 101165808402580) (lf 85770363273244) (lf 101165808402580) (lf 101165808402580)) (node (lf 16711622837) (lf 954868679890862144) (lf 16711622837) (lf 16711622837)) (node (lf 125909316706469) (lf 127555697704968) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408255) (lf 8560181054193896308774) (lf 3408255) (lf 3408255))) (node (node (lf 53328528793629) (lf 981879282807144492) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 8412724220483030745172) (lf 13624713411) (lf 13624713411)) (node (lf 8523800631) (lf 7010528436916257636364) (lf 8523800631) (lf 8523800631)) (lf 98959939239947))) (node (node (node (lf 11074117765) (lf 136348770959432) (lf 11074117765) (lf 11074117765)) (node (lf 127555161342116) (lf 9150566944242804670516) (lf 127555161342116) (lf 127555161342116)) (node (lf 15101206673) (lf 1103490771766001706) (lf 15101206673) (lf 15101206673)) (node (lf 3522845) (lf 7231871356900223533078) (lf 3522845) (lf 3522845))) (node (node (lf 10403094675) (lf 774704902646890524) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 981890277923356730) (lf 1482805) (lf 1482805)) (node (lf 53332690034767) (lf 999883785980035080) (lf 53332690034767) (lf 53332690034767)) (node (lf 3391829) (lf 7305703374689027883040) (lf 3391829) (lf 3391829))) (node (node (lf 18143888236565) (lf 8412724189696705167388) (lf 18143888236565) (lf 18143888236565)) (node (lf 12684992669) (lf 9150566950839874437184) (lf 12684992669) (lf 12684992669)) (node (lf 1621361843598295112) (lf 999910174259494920) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 864776894657298443) (lf 1044936280431722544) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 123705863938193) (lf 94566456410156) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295801989) (lf 123152148201558) (lf 14295801989) (lf 14295801989)) (node (lf 2105589) (lf 8560172032700990390284) (lf 2105589) (lf 2105589)) (lf 1026919677798285323))) (node (node (node (lf 1188989884648439812) (lf 123154362794070) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3288702989) (lf 981884780365168694) (lf 3288702989) (lf 3288702989)) (node (lf 1531270608053633044) (lf 1103496271471706186) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260715) (lf 8191237156723686408214) (lf 3260715) (lf 3260715))) (node (node (lf 10182981059645083369476) (lf 9150395794262824747036) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638307581975) (lf 1008922871206674490) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 792723697592205320) (lf 1843297) (lf 1843297)) (node (lf 3408225) (lf 7674755349754201849888) (lf 3408225) (lf 3408225))) (node (node (lf 121506840682637) (lf 8264952087519248678956) (lf 121506840682637) (lf 121506840682637)) (node (lf 12886466718) (lf 1117009263874179144) (lf 12886466718) (lf 12886466718)) (node (lf 15638077617) (lf 7453151215494289850380) (lf 15638077617) (lf 15638077617)) (node (lf 85768752300043) (lf 999907981276201030) (lf 85768752300043) (lf 85768752300043))) (node (node (lf 15235063971) (lf 819754093060210740) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 119855223980122) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105537) (lf 7231844334202947633172) (lf 2105537) (lf 2105537)) (lf 1008906378532012043)))) (node (node (node (node (lf 548899) (lf 136347495383051) (lf 548899) (lf 548899)) (node (lf 12148056197) (lf 8043645206227906461748) (lf 12148056197) (lf 12148056197)) (node (lf 14832771275) (lf 16443179016) (lf 14832771275) (lf 14832771275)) (node (lf 3326217) (lf 7674701299961603538964) (lf 3326217) (lf 3326217))) (node (node (lf 11610988677) (lf 1026943869403299936) (lf 11610988677) (lf 11610988677)) (node (lf 4228243499) (lf 100064014434358) (lf 4228243499) (lf 4228243499)) (node (lf 2040033) (lf 792714901499052040) (lf 2040033) (lf 2040033)) (node (lf 3522875) (lf 7674611231267590848538) (lf 3522875) (lf 3522875))) (node (node (lf 84023517546408279781031942) (lf 864776896133988380) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 125352782102586) (lf 12416639157) (lf 12416639157)) (node (lf 15369789603) (lf 101166881308680) (lf 15369789603) (lf 15369789603)) (node (lf 3375481) (lf 891813892429758502) (lf 3375481) (lf 3375481))) (node (node (lf 10805829787) (lf 94566456180780) (lf 10805829787) (lf 10805829787)) (node (lf 7121298999747529801888) (lf 8456552520) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108019663920054450) (lf 7231844329804901122060) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 1008900883859898412) (lf 8560289157077627813956) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1597603) (lf 9060401224) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 8412670159695316156468) (lf 11879637157) (lf 11879637157)) (node (lf 6376005711) (lf 1103489670912180246) (lf 6376005711) (lf 6376005711)) (node (lf 3227927) (lf 6051252714582900473878) (lf 3227927) (lf 3227927))) (node (node (lf 10805715085) (lf 125353654730852) (lf 10805715085) (lf 10805715085)) (node (lf 1450129) (lf 981884782781349942) (lf 1450129) (lf 1450129)) (node (lf 15101305051) (lf 891795194289242120) (lf 15101305051) (lf 15101305051)) (node (lf 3457353) (lf 7010501426313609642016) (lf 3457353) (lf 3457353))) (node (node (lf 85232590831888008332066826) (lf 954848891365916700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 954868680964603968) (lf 16711688377) (lf 16711688377)) (node (lf 1099004218327990436) (lf 999903577189629960) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 100064618266635) (lf 8560226090190170095654) (lf 100064618266635) (lf 100064618266635))) (node (node (lf 10625756967207516225564) (lf 1116987273641525292) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14161600707) (lf 1026937270118940756) (lf 14161600707) (lf 14161600707)) (node (lf 16712130743) (lf 7674638245168773726220) (lf 16712130743) (lf 16712130743)) (lf 864790093830291508))) (node (node (node (lf 13221798021) (lf 116557292945492) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 9150593965840568942644) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 134702926594110) (lf 6107619411) (lf 6107619411)) (node (lf 3277089) (lf 7231916392896497319958) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 8264916049926136627228) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 1116998268757737530) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 69825498701911) (lf 765699900402040840) (lf 69825498701911) (lf 69825498701911)) (node (lf 3539285) (lf 891813892027105312) (lf 3539285) (lf 3539285))) (node (node (lf 1279039888305635340) (lf 1026906483793362972) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356244527) (lf 9150593972437638709312) (lf 35738356244527) (lf 35738356244527)) (node (lf 2040041) (lf 1044957166320730120) (lf 2040041) (lf 2040041)) (node (lf 85770967367708) (lf 8560172052492199690288) (lf 85770967367708) (lf 85770967367708))) (node (node (lf 15101075617) (lf 981879285223211052) (lf 15101075617) (lf 15101075617)) (node (lf 47833655337027) (lf 125352782102614) (lf 47833655337027) (lf 47833655337027)) (node (lf 2007229) (lf 8560199054298754662412) (lf 2007229) (lf 2007229)) (lf 1116991671687872523))) (node (node (node (lf 221195) (lf 6845808647) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 100064014319670) (lf 97318390292621) (lf 97318390292621)) (node (lf 14832804037) (lf 693631310173929480) (lf 14832804037) (lf 14832804037)) (node (lf 3244337) (lf 8560181045397803286550) (lf 3244337) (lf 3244337))) (node (node (lf 117108525670547) (lf 819740898920677404) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 119852807929914) (lf 101717107957927) (lf 101717107957927)) (node (lf 193520556703776) (lf 909817289648668680) (lf 193520556703776) (lf 193520556703776)) (node (lf 3539297) (lf 8560054952304818077732) (lf 3539297) (lf 3539297))) (node (node (lf 8117288054694580748428) (lf 7084369473998944649260) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738356162593) (lf 125351037157448) (lf 35738356162593) (lf 35738356162593)) (node (lf 974931) (lf 5903633720499123699724) (lf 974931) (lf 974931)) (node (lf 85770967695388) (lf 999913478834339920) (lf 85770967695388) (lf 85770967695388))) (node (node (lf 8338730055520019054755) (lf 8264961099116549947444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 1026943868799320160) (lf 44535120453641) (lf 44535120453641)) (node (lf 3195139) (lf 7305649324896429572116) (lf 3195139) (lf 3195139)) (lf 100062403674123)))) (node (node (node (node (lf 1204357) (lf 954868679756480523) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 9150449850652492824628) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832722061) (lf 134703730999304) (lf 14832722061) (lf 14832722061)) (node (lf 3260685) (lf 8560172037099036901396) (lf 3260685) (lf 3260685))) (node (node (lf 385035) (lf 1117015861950873696) (lf 385035) (lf 385035)) (node (lf 1369129474381430828) (lf 8412670160794827784246) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1558297154224275530) (lf 909808493555515400) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3440961) (lf 891813891624452122) (lf 3440961) (lf 3440961))) (node (node (lf 819742003734659206) (lf 9150449837458353291292) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 954868679756546112) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047258211) (lf 909823886718533640) (lf 7047258211) (lf 7047258211)) (node (lf 3473785) (lf 1044936279760633894) (lf 3473785) (lf 3473785))) (node (node (lf 10671579287) (lf 8043645201829859950636) (lf 10671579287) (lf 10671579287)) (node (lf 9445602264933327044768) (lf 1026937269984608340) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2007221) (lf 8560009903114404757516) (lf 2007221) (lf 2007221)) (node (lf 1116987274648551468) (lf 8560226109981379395658) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 2483101701) (lf 125353386082376) (lf 2483101701) (lf 2483101701)) (node (lf 15637815463) (lf 1008905279020646452) (lf 15637815463) (lf 15637815463)) (node (lf 1712209) (lf 1103496268653133856) (lf 1712209) (lf 1712209)) (node (lf 3162395) (lf 7231844335302459260950) (lf 3162395) (lf 3162395))) (node (node (lf 14027071633) (lf 9060728934) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 1026920777444524086) (lf 3557187603) (lf 3557187603)) (node (lf 15101305045) (lf 1044917583901540360) (lf 15101305045) (lf 15101305045)) (node (lf 3244363) (lf 8560027928508030550048) (lf 3244363) (lf 3244363))) (node (node (lf 120407060603027) (lf 85768752775196) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 1008911876090413120) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 65427854647335) (lf 936856480001851400) (lf 65427854647335) (lf 65427854647335)) (node (lf 123154362793995) (lf 999900283755282474) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 123705863954589) (lf 8265096202707324796972) (lf 123705863954589) (lf 123705863954589)) (node (lf 46734143692867) (lf 116556689096788) (lf 46734143692867) (lf 46734143692867)) (node (lf 206716307161192) (lf 909828289194442764) (lf 206716307161192) (lf 206716307161192)) (lf 954862082686615563))) (node (node (node (lf 188423) (lf 1008922873824018516) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 1026919679543509044) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1103490773108179006) (lf 14295916739) (lf 14295916739)) (node (lf 3227941) (lf 936849887629803542) (lf 3227941) (lf 3227941))) (node (node (lf 29139004465171) (lf 774704906270769180) (lf 29139004465171) (lf 29139004465171)) (node (lf 103915996881045) (lf 119852807815226) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451415) (lf 882793492458504200) (lf 69825364451415) (lf 69825364451415)) (node (lf 3359067) (lf 7674701306558673305632) (lf 3359067) (lf 3359067))) (node (node (lf 88521223397517) (lf 85770363519004) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356211743) (lf 1026926276613275712) (lf 35738356211743) (lf 35738356211743)) (node (lf 827437) (lf 6051198665889813790732) (lf 827437) (lf 827437)) (node (lf 981870486713761803) (lf 999903583229689918) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 2617548835) (lf 1026915279886385196) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 8412724223781565628506) (lf 56630687899719) (lf 56630687899719)) (node (lf 210015244697662) (lf 828744804740546580) (lf 210015244697662) (lf 210015244697662)) (lf 100059450884107))) (node (node (node (lf 1269899) (lf 136347495612427) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 8043645207327418089526) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641470487) (lf 792710503452475400) (lf 52232641470487) (lf 52232641470487)) (node (lf 3424565) (lf 8560289131788860375062) (lf 3424565) (lf 3424565))) (node (node (lf 14295474325) (lf 8412535038512355262492) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 136347495612474) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101321377) (lf 855775192826560520) (lf 15101321377) (lf 15101321377)) (node (lf 3424615) (lf 936849888569327652) (lf 3424615) (lf 3424615))) (node (node (lf 8117414157133615890572) (lf 8043600165833586163756) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 175926222913568) (lf 1008926169741606984) (lf 175926222913568) (lf 175926222913568)) (node (lf 679987) (lf 7305586270103599759372) (lf 679987) (lf 679987)) (node (lf 819749693805658123) (lf 7674728344649111994430) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 55528894275589) (lf 98960878813236) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259970569) (lf 1117018059967348836) (lf 57729259970569) (lf 57729259970569)) (node (lf 3260675) (lf 7305658332095684329492) (lf 3260675) (lf 3260675)) (lf 105557411708939))))) (node (node (node (node (node (lf 286725) (lf 116553870163979) (lf 286725) (lf 286725)) (node (lf 15369281699) (lf 1026919677798334516) (lf 15369281699) (lf 15369281699)) (node (lf 1486230763019452426) (lf 134700240912392) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3547567) (lf 7305703368091958116372) (lf 3547567) (lf 3547567))) (node (node (lf 1206980094170578948) (lf 1008926172627337306) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 846773498580123788) (lf 954863182198407222) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 65426780905495) (lf 936825693675814920) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408183) (lf 8560009910810986151962) (lf 3408183) (lf 3408183))) (node (node (lf 117110136348821) (lf 981870486714007580) (lf 117110136348821) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 119855223881786) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9445746397716005126304) (lf 999890383049900040) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3359091) (lf 8560226089090658467876) (lf 3359091) (lf 3359091))) (node (node (lf 6375612447) (lf 864785690750566444) (lf 6375612447) (lf 6375612447)) (node (lf 106115691323553) (lf 1026943867054456904) (lf 106115691323553) (lf 106115691323553)) (node (lf 2007219) (lf 6272586616372495335436) (lf 2007219) (lf 2007219)) (node (lf 864785690750451719) (lf 8560181067388035842110) (lf 864785690750451719) (lf 864785690750451719)))) (node (node (node (lf 1335431) (lf 1026926274868150283) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 1026919677798449204) (lf 56628540203047) (lf 56628540203047)) (node (lf 120960239354052) (lf 1103490769752735756) (lf 120960239354052) (lf 120960239354052)) (node (lf 3293455) (lf 7674755343157132083220) (lf 3293455) (lf 3293455))) (node (node (lf 9961593105864873558022) (lf 125353386098788) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 11879686289) (lf 100062403936310) (lf 11879686289) (lf 11879686289)) (node (lf 121510733373595) (lf 720658405899026440) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162439) (lf 7305793443383040573466) (lf 3162439) (lf 3162439))) (node (node (lf 1319061) (lf 1026906483658915868) (lf 1319061) (lf 1319061)) (node (lf 12953526453) (lf 105559961960512) (lf 12953526453) (lf 12953526453)) (node (lf 6778560549) (lf 111063023042568) (lf 6778560549) (lf 6778560549)) (node (lf 3416479) (lf 8560172046994641551398) (lf 3416479) (lf 3416479))) (node (node (lf 14966841503) (lf 864785694911365164) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 8412697198885266473044) (lf 5033746499) (lf 5033746499)) (node (lf 8121147447) (lf 7674593209172499939340) (lf 8121147447) (lf 8121147447)) (lf 94566456066059))) (node (node (node (lf 2483200005) (lf 9328967752) (lf 2483200005) (lf 2483200005)) (node (lf 15637881009) (lf 8265123228703135580212) (lf 15637881009) (lf 15637881009)) (node (lf 1513262256791076936) (lf 134702523793446) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 3391773) (lf 7674584207470803320854) (lf 3391773) (lf 3391773))) (node (node (lf 1812111379) (lf 6715389547731715719196) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 105557948629050) (lf 12148170899) (lf 12148170899)) (node (lf 1810589) (lf 891797393312530440) (lf 1810589) (lf 1810589)) (node (lf 3244369) (lf 8560036935707285307424) (lf 3244369) (lf 3244369))) (node (node (lf 981870491076804746) (lf 981870487519576092) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953559197) (lf 8265123235300205346880) (lf 12953559197) (lf 12953559197)) (node (lf 57731273498697) (lf 999907975236206600) (lf 57731273498697) (lf 57731273498697)) (node (lf 810733698323546123) (lf 8560226092389193351210) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 12953329821) (lf 1026915279752052780) (lf 12953329821) (lf 12953329821)) (node (lf 15369543875) (lf 1117012562409111638) (lf 15369543875) (lf 15369543875)) (node (lf 17249018041) (lf 7453340366678639755276) (lf 17249018041) (lf 17249018041)) (lf 1008905281637974068))) (node (node (node (lf 1630343) (lf 119855827861590) (lf 1630343) (lf 1630343)) (node (lf 3020251173) (lf 100060390441014) (lf 3020251173) (lf 3020251173)) (node (lf 46734814781461) (lf 1103492972668338246) (lf 46734814781461) (lf 46734814781461)) (node (lf 3309863) (lf 7305793441184017317910) (lf 3309863) (lf 3309863))) (node (node (lf 46732801122309) (lf 8043591149838238384156) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857885867424645268) (lf 8456306746) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123160269373598) (lf 1044923081459761160) (lf 123160269373598) (lf 123160269373598)) (node (lf 3318163) (lf 7674737335355692335136) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186381) (lf 810742495758942252) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691372703) (lf 1008922871206674504) (lf 106115691372703) (lf 106115691372703)) (node (lf 1712305) (lf 7010429357724455305228) (lf 1712305) (lf 1712305)) (node (lf 1026906483658555403) (lf 1044942878038360132) (lf 1026906483658555403) (lf 1026906483658555403))) (node (node (lf 11208532131) (lf 1116987274044571692) (lf 11208532131) (lf 11208532131)) (node (lf 13356253318) (lf 9150612001129799385178) (lf 13356253318) (lf 13356253318)) (node (lf 17249018081) (lf 7231817312605183361044) (lf 17249018081) (lf 17249018081)) (lf 100064618528822)))) (node (node (node (node (lf 548875) (lf 125353654517818) (lf 548875) (lf 548875)) (node (lf 12148121765) (lf 864790089333997620) (lf 12148121765) (lf 12148121765)) (node (lf 1794251) (lf 134701314785288) (lf 1794251) (lf 1794251)) (node (lf 3227913) (lf 936849887495585812) (lf 3227913) (lf 3227913))) (node (node (lf 11611021453) (lf 1117012562409111563) (lf 11611021453) (lf 11611021453)) (node (lf 3288719399) (lf 1026920777310076982) (lf 3288719399) (lf 3288719399)) (node (lf 16711950549) (lf 693635708220506120) (lf 16711950549) (lf 16711950549)) (node (lf 3391803) (lf 7674593216869081333786) (lf 3391803) (lf 3391803))) (node (node (lf 10256632915856606773254) (lf 85770363158556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651826838) (lf 123153758814266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913024035) (lf 891806189405683720) (lf 6913024035) (lf 6913024035)) (node (lf 3506547) (lf 7674638259462424887334) (lf 3506547) (lf 3506547))) (node (node (lf 4228112407) (lf 981879282807029804) (lf 4228112407) (lf 4228112407)) (node (lf 106115557105825) (lf 1117018059967332424) (lf 106115557105825) (lf 106115557105825)) (node (lf 1859795) (lf 6051252709085342334988) (lf 1859795) (lf 1859795)) (node (lf 981879286095626284) (lf 7453376426261984362564) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1597579) (lf 1116998268757737483) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 954862082821095476) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120960239304844) (lf 1103490770289606676) (lf 120960239304844) (lf 120960239304844)) (node (lf 3277077) (lf 7231817313704694988822) (lf 3277077) (lf 3277077))) (node (node (lf 1302667) (lf 1117018059967332363) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 8412697182392592056374) (lf 11879686289) (lf 11879686289)) (node (lf 999920078253801626) (lf 792716001010696200) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293511) (lf 8560181047596826542106) (lf 3293511) (lf 3293511))) (node (node (lf 1269787) (lf 954848888681562140) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8043735284817523802176) (lf 16711622837) (lf 16711622837)) (node (lf 128108474179749) (lf 882809985133166600) (lf 128108474179749) (lf 128108474179749)) (node (lf 3441023) (lf 7674755353052736733222) (lf 3441023) (lf 3441023))) (node (node (lf 53330676293661) (lf 1008900880974020652) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161584323) (lf 1008922871609426004) (lf 14161584323) (lf 14161584323)) (node (lf 7986798679) (lf 7305676342096147333132) (lf 7986798679) (lf 7986798679)) (lf 98965375107124))) (node (node (node (lf 13221601413) (lf 8456306695) (lf 13221601413) (lf 13221601413)) (node (lf 127555698213028) (lf 981883683269722164) (lf 127555698213028) (lf 127555698213028)) (node (lf 1728595) (lf 1103509463463952426) (lf 1728595) (lf 1728595)) (node (lf 3178785) (lf 7305658333195195957270) (lf 3178785) (lf 3178785))) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 1008911876090232890) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701915) (lf 1044919782924828680) (lf 69825498701915) (lf 69825498701915)) (node (lf 3424597) (lf 7674638256163890004000) (lf 3424597) (lf 3424597))) (node (node (lf 18143888236557) (lf 1008892085283848220) (lf 18143888236557) (lf 18143888236557)) (node (lf 864795044384964764) (lf 981890280339488832) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16712016101) (lf 1044946171204288520) (lf 16712016101) (lf 16712016101)) (node (lf 85770967253020) (lf 7305793455477668479024) (lf 85770967253020) (lf 85770967253020))) (node (node (lf 123708011454621) (lf 8265123224305089069100) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369543813) (lf 1117015860944044118) (lf 15369543813) (lf 15369543813)) (node (lf 2105565) (lf 7453376395475658784780) (lf 2105565) (lf 2105565)) (lf 98965107032116))) (node (node (node (lf 145140366778374) (lf 123151745466379) (lf 145140366778374) (lf 145140366778374)) (node (lf 11068262641749675245580) (lf 1008906378532044854) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531270608053633044) (lf 1103509466014089296) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3457325) (lf 8560172038198548529174) (lf 3457325) (lf 3457325))) (node (node (lf 10537312403) (lf 810733703289798684) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 1026937269984591930) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332689952801) (lf 101166075904008) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440993) (lf 8560226086891635212320) (lf 3440993) (lf 3440993))) (node (node (lf 103914386137229) (lf 9150395803058917769260) (lf 103914386137229) (lf 103914386137229)) (node (lf 105565935550622) (lf 116556688949320) (lf 105565935550622) (lf 105565935550622)) (node (lf 17248690353) (lf 7674512144379207122956) (lf 17248690353) (lf 17248690353)) (node (lf 1116978477548142599) (lf 1044943977549987910) (lf 1116978477548142599) (lf 1116978477548142599))) (node (node (lf 11476983971) (lf 7822239241346715402292) (lf 11476983971) (lf 11476983971)) (node (lf 57729259987013) (lf 1117012562812010586) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248821441) (lf 7305631310497920057364) (lf 17248821441) (lf 17248821441)) (lf 1026920777309929483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456192011) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369412773) (lf 8265006135112823734324) (lf 15369412773) (lf 15369412773)) (node (lf 14027415693) (lf 134702925594632) (lf 14027415693) (lf 14027415693)) (node (lf 3178765) (lf 8191210134026410508308) (lf 3178765) (lf 3178765))) (node (node (lf 11611119757) (lf 1026943867054456843) (lf 11611119757) (lf 11611119757)) (node (lf 4228243495) (lf 954863182332723254) (lf 4228243495) (lf 4228243495)) (node (lf 16644833492) (lf 101165002031112) (lf 16644833492) (lf 16644833492)) (node (lf 3350935) (lf 8191120065332397817882) (lf 3350935) (lf 3350935))) (node (node (lf 10671546515) (lf 8043645193033766928412) (lf 10671546515) (lf 10671546515)) (node (lf 12416639157) (lf 136347495743546) (lf 12416639157) (lf 12416639157)) (node (lf 1859779) (lf 855780690384781320) (lf 1859779) (lf 1859779)) (node (lf 3408249) (lf 909828290939273254) (lf 3408249) (lf 3408249))) (node (node (lf 10805829783) (lf 864785691287486508) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545776) (lf 136347898544200) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2040053) (lf 7305631306099873546252) (lf 2040053) (lf 2040053)) (node (lf 1026915282369413164) (lf 8560199086184591867974) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 7158066364012550996100) (lf 119852807815179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 9150539922645040398388) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 1103490770423824406) (lf 5302214727) (lf 5302214727)) (node (lf 3277079) (lf 6125039690877872898070) (lf 3277079) (lf 3277079))) (node (node (lf 11879456909) (lf 136348502524006) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 8412724203990356328502) (lf 3691421747) (lf 3691421747)) (node (lf 14832853205) (lf 909809593067159560) (lf 14832853205) (lf 14832853205)) (node (lf 3490121) (lf 7231862355198526914592) (lf 3490121) (lf 3490121))) (node (node (lf 85232590957989897410068490) (lf 981870486714236956) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 2039993) (lf 9150539929242110165056) (lf 2039993) (lf 2039993)) (node (lf 1099005867796758692) (lf 1044939574134423560) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 105562176487435) (lf 8560081977201117233194) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 1297089473536073758) (lf 94566456295468) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 15235342531) (lf 9150611997831264501844) (lf 15235342531) (lf 15235342531)) (node (lf 16645021878) (lf 8191147079233580695564) (lf 16645021878) (lf 16645021878)) (lf 98965106786356))) (node (node (node (lf 882795696851353733) (lf 116554004594699) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 10994466657705893576714) (lf 1008905281033994292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839151171) (lf 134703329247300) (lf 5839151171) (lf 5839151171)) (node (lf 3293473) (lf 7674638250666331865110) (lf 3293473) (lf 3293473))) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 169328347742228) (lf 105561572507706) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825498701903) (lf 792721498568917000) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359063) (lf 936849888300892192) (lf 3359063) (lf 3359063))) (node (node (lf 1279038238836817932) (lf 9150611967044938924060) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35738356244511) (lf 1008911878103760960) (lf 35738356244511) (lf 35738356244511)) (node (lf 1859787) (lf 5534689831825006821388) (lf 1859787) (lf 1859787)) (node (lf 85767678558219) (lf 7674755358550294872112) (lf 85767678558219) (lf 85767678558219))) (node (node (lf 123708011454609) (lf 8412724198492798189612) (lf 123708011454609) (lf 123708011454609)) (node (lf 56629748359235) (lf 136347495743574) (lf 56629748359235) (lf 56629748359235)) (node (lf 1810621) (lf 8191291194421656813580) (lf 1810621) (lf 1810621)) (lf 98964502642695))) (node (node (node (lf 352267) (lf 9060532310) (lf 352267) (lf 352267)) (node (lf 103915460059301) (lf 864791188845625398) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295802005) (lf 720652908340805640) (lf 14295802005) (lf 14295802005)) (node (lf 3309873) (lf 7674755344256643710998) (lf 3309873) (lf 3309873))) (node (node (lf 117110136283283) (lf 7822239228152575868956) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091751) (lf 123151745466426) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321437) (lf 936838887815544840) (lf 15101321437) (lf 15101321437)) (node (lf 3391845) (lf 7674638258362913259556) (lf 3391845) (lf 3391845))) (node (node (lf 8117414157133615939732) (lf 819749695013699628) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 175926223028272) (lf 6845808712) (lf 175926223028272) (lf 175926223028272)) (node (lf 974899) (lf 6124994649384040972300) (lf 974899) (lf 974899)) (node (lf 85771236130844) (lf 1044949475108126800) (lf 85771236130844) (lf 85771236130844))) (node (node (lf 1351717) (lf 8412535051706494795828) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 1117015860944093280) (lf 57729259986953) (lf 57729259986953)) (node (lf 3219847) (lf 7674584206371291693076) (lf 3219847) (lf 3219847)) (lf 1116992771199516683)))) (node (node (node (node (lf 1335429) (lf 105558888153099) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 864790092957876276) (lf 125906229436549) (lf 125906229436549)) (node (lf 14832771269) (lf 134704133701640) (lf 14832771269) (lf 14832771269)) (node (lf 3162383) (lf 7453376399873705295892) (lf 3162383) (lf 3162383))) (node (node (lf 647179) (lf 1117015860944044043) (lf 647179) (lf 647179)) (node (lf 167129056133164) (lf 954863185017077814) (lf 167129056133164) (lf 167129056133164)) (node (lf 1558297154224275482) (lf 936830091722391560) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3506497) (lf 909828290133966874) (lf 3506497) (lf 3506497))) (node (node (lf 10805764245) (lf 864776898818342940) (lf 10805764245) (lf 10805764245)) (node (lf 1515703) (lf 105558888218688) (lf 1515703) (lf 1515703)) (node (lf 6778806341) (lf 936845484885409800) (lf 6778806341) (lf 6778806341)) (node (lf 3506553) (lf 7231979452087373643814) (lf 3506553) (lf 3506553))) (node (node (lf 12819095707) (lf 8265006130714777223212) (lf 12819095707) (lf 12819095707)) (node (lf 9445602263833815416992) (lf 116555078352980) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2023543) (lf 7674584201973245181964) (lf 2023543) (lf 2023543)) (node (lf 1116987273641295883) (lf 8560289163674697580624) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 4630585349) (lf 125351037042699) (lf 4630585349) (lf 4630585349)) (node (lf 15637880999) (lf 1026919677798563892) (lf 15637880999) (lf 15637880999)) (node (lf 53331750412361) (lf 134702523777060) (lf 53331750412361) (lf 53331750412361)) (node (lf 3195163) (lf 7305631311597431685142) (lf 3195163) (lf 3195163))) (node (node (lf 14027202705) (lf 8456552459) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 9150611981338590085174) (lf 3959873587) (lf 3959873587)) (node (lf 1843421) (lf 720660604922314760) (lf 1843421) (lf 1843421)) (node (lf 3260747) (lf 6494001599448057430048) (lf 3260747) (lf 3260747))) (node (node (lf 120407194820755) (lf 1116978477548617756) (lf 120407194820755) (lf 120407194820755)) (node (lf 1414164371814563866) (lf 1026926274868330560) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400238713586335814) (lf 999906875724562440) (lf 13208400238713586335814) (lf 13208400238713586335814)) (node (lf 9060532235) (lf 1044936280029069354) (lf 9060532235) (lf 9060532235))) (node (node (lf 12953329823) (lf 9150539918246993887276) (lf 12953329823) (lf 12953329823)) (node (lf 55530236715075) (lf 1117009264277127252) (lf 55530236715075) (lf 55530236715075)) (node (lf 25233924214) (lf 936849886958714892) (lf 25233924214) (lf 25233924214)) (lf 98965106901044))) (node (node (node (lf 319495) (lf 116557293076564) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 1116991671688282164) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 1103496270666399806) (lf 14295916691) (lf 14295916691)) (node (lf 3162407) (lf 999900282413105174) (lf 3162407) (lf 3162407))) (node (node (lf 46732801122323) (lf 6715425576528734748700) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 123151745351738) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 105784551419033653416149022) (lf 891800691847462920) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391835) (lf 7305793446681575456800) (lf 3391835) (lf 3391835))) (node (node (lf 103914654638235) (lf 1116978477951549468) (lf 103914654638235) (lf 103914654638235)) (node (lf 69823350956087) (lf 1116998268758048832) (lf 69823350956087) (lf 69823350956087)) (node (lf 2105577) (lf 6124985642184786214924) (lf 2105577) (lf 2105577)) (node (lf 1008892087498440732) (lf 1044939579503476798) (lf 1008892087498440732) (lf 1008892087498440732))) (node (node (lf 2885984291) (lf 9150611975841031946284) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 1008926170144309338) (lf 56630687883331) (lf 56630687883331)) (node (lf 1720444884563509310) (lf 7231799298206673846292) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 864791193073483830))) (node (node (node (lf 1400971) (lf 9060728918) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 8265006136212335362102) (lf 103915728511117) (lf 103915728511117)) (node (lf 47834326425623) (lf 101164465094664) (lf 47834326425623) (lf 47834326425623)) (node (lf 3473717) (lf 6051252716781923729434) (lf 3473717) (lf 3473717))) (node (node (lf 12147925125) (lf 819740902544556060) (lf 12147925125) (lf 12147925125)) (node (lf 105015642841255) (lf 8456421434) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101305041) (lf 882796790993436680) (lf 15101305041) (lf 15101305041)) (node (lf 3457383) (lf 999900283352629284) (lf 3457383) (lf 3457383))) (node (node (lf 1302559) (lf 8264961094718503436332) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 1026940568519524424) (lf 106115691421881) (lf 106115691421881)) (node (lf 1666396739890462770) (lf 7453160222693544607756) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 819749699509993516) (lf 8191237178713918963774) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 10773348923200854310916) (lf 954862082686664756) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874249) (lf 125352782119012) (lf 57729796874249) (lf 57729796874249)) (node (lf 3318163) (lf 7674593213570546450452) (lf 3318163) (lf 3318163)) (lf 9060286522))))) (node (node (node (node (node (lf 548869) (lf 5771837451) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 98962892079156) (lf 99517413499043) (lf 99517413499043)) (node (lf 12175256455500754599946) (lf 134700509380616) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 3383707) (lf 7674638249566820237332) (lf 3383707) (lf 3383707))) (node (node (lf 1206988890263601156) (lf 1026940570868416602) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 846771849111306380) (lf 100061330079798) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12618104422856248672326) (lf 999876089398525960) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3424567) (lf 7305649328194964455450) (lf 3424567) (lf 3424567))) (node (node (lf 117110136283269) (lf 1008892084880883740) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925158) (lf 1026943867054456890) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 1044926379994693640) (lf 1859683) (lf 1859683)) (node (lf 3391859) (lf 828755801064947750) (lf 3391859) (lf 3391859))) (node (node (lf 2080595991) (lf 94562832302124) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744801) (lf 123152148201544) (lf 141300197744801) (lf 141300197744801)) (node (lf 2023651) (lf 7231817308207136849932) (lf 2023651) (lf 2023651)) (node (lf 954857684640038923) (lf 8191291221909447508030) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1597575) (lf 105562176798784) (lf 1597575) (lf 1597575)) (node (lf 10846928735012479320070) (lf 98962892193844) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114362766885004) (lf 1103492968776024076) (lf 114362766885004) (lf 114362766885004)) (node (lf 3178773) (lf 8560199058696801173524) (lf 3178773) (lf 3178773))) (node (node (lf 1187979) (lf 125351171489803) (lf 1187979) (lf 1187979)) (node (lf 1450157) (lf 1116992771199778870) (lf 1450157) (lf 1450157)) (node (lf 122610245001371) (lf 738672804676943880) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211591) (lf 7453376403172240179226) (lf 3211591) (lf 3211591))) (node (node (lf 1515669) (lf 85768752660508) (lf 1515669) (lf 1515669)) (node (lf 136902151184565) (lf 1116998268757803072) (lf 136902151184565) (lf 136902151184565)) (node (lf 13134550210374361710628) (lf 114361557975048) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3359103) (lf 7674737338654227218470) (lf 3359103) (lf 3359103))) (node (node (lf 8191210140627843104918) (lf 954857684640268332) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6644392003) (lf 9150566961834990714964) (lf 6644392003) (lf 6644392003)) (node (lf 8523800679) (lf 8560036924712169029644) (lf 8523800679) (lf 8523800679)) (lf 94567329153068))) (node (node (node (lf 4630683653) (lf 136348502523976) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 8412697181293080428596) (lf 101166882275492) (lf 101166882275492)) (node (lf 1843409) (lf 1103490771497566246) (lf 1843409) (lf 1843409)) (node (lf 3440925) (lf 8191093041535610290198) (lf 3440925) (lf 3440925))) (node (node (lf 1812127763) (lf 774704901707366428) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 954868679756480570) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 909811792090447880) (lf 1826911) (lf 1826911)) (node (lf 3342673) (lf 7305676353091263610912) (lf 3342673) (lf 3342673))) (node (node (lf 981871590588432522) (lf 9150566931048665137180) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12685058221) (lf 8412697187890150195264) (lf 12685058221) (lf 12685058221)) (node (lf 66527500755017) (lf 1044943972181000200) (lf 66527500755017) (lf 66527500755017)) (node (lf 819740897712504843) (lf 891813893100847152) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 15100813469) (lf 94564845797420) (lf 15100813469) (lf 15100813469)) (node (lf 125908377182403) (lf 119855223881814) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712016057) (lf 8191210129628363997196) (lf 16712016057) (lf 16712016057)) (lf 1008905281906409524))) (node (node (node (lf 145136138895364) (lf 119852807929867) (lf 145136138895364) (lf 145136138895364)) (node (lf 26941055082509) (lf 954863182198292534) (lf 26941055082509) (lf 26941055082509)) (node (lf 186922681647172) (lf 1103496271203270726) (lf 186922681647172) (lf 186922681647172)) (node (lf 3195179) (lf 7453367393773962166294) (lf 3195179) (lf 3195179))) (node (node (lf 10182836931262867980292) (lf 8264952078723155656732) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 116554004594746) (lf 1499191) (lf 1499191)) (node (lf 15034212510) (lf 747687700647411720) (lf 15034212510) (lf 15034212510)) (node (lf 3342687) (lf 8191246169420499304480) (lf 3342687) (lf 3342687))) (node (node (lf 121506572230797) (lf 7822230229749414133804) (lf 121506572230797) (lf 121506572230797)) (node (lf 105565935550622) (lf 1026937269984591944) (lf 105565935550622) (lf 105565935550622)) (node (lf 17248886993) (lf 7231790286609372577804) (lf 17248886993) (lf 17248886993)) (node (lf 1026906486276390940) (lf 909835988728627270) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 11476967587) (lf 819754092120686644) (lf 11476967587) (lf 11476967587)) (node (lf 13356253318) (lf 1026940570264436826) (lf 13356253318) (lf 13356253318)) (node (lf 17249018049) (lf 7305604288900155785236) (lf 17249018049) (lf 17249018049)) (lf 981884783653765174)))) (node (node (node (node (lf 286739) (lf 9060532282) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 7822284277342989189172) (lf 11611185285) (lf 11611185285)) (node (lf 14698504387) (lf 134701583253512) (lf 14698504387) (lf 14698504387)) (node (lf 3260681) (lf 1044936278552674324) (lf 3260681) (lf 3260681))) (node (node (lf 95118293049477) (lf 119855223881739) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 100062403821622) (lf 4228259887) (lf 4228259887)) (node (lf 1843413) (lf 720657306387382280) (lf 1843413) (lf 1843413)) (node (lf 3440955) (lf 828755800259641370) (lf 3440955) (lf 3440955))) (node (node (lf 10256777031044682629126) (lf 864776895194464284) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9076653868811560468630) (lf 125351171489850) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876195) (lf 909820588183601160) (lf 1876195) (lf 1876195)) (node (lf 3539315) (lf 855785095410728998) (lf 3539315) (lf 3539315))) (node (node (lf 6375596055) (lf 1026915279751823404) (lf 6375596055) (lf 6375596055)) (node (lf 141300197695665) (lf 125352782102600) (lf 141300197695665) (lf 141300197695665)) (node (lf 1859763) (lf 6125039685380314759180) (lf 1859763) (lf 1859763)) (node (lf 1008900883591462956) (lf 8191246189211708604484) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 1335443) (lf 105561572507659) (lf 1335443) (lf 1335443)) (node (lf 12282290339) (lf 8043735278220454035508) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 1103492969312894996) (lf 5436465227) (lf 5436465227)) (node (lf 3162391) (lf 7305604289999667413014) (lf 3162391) (lf 3162391))) (node (node (lf 1302663) (lf 1117018061242564708) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 981884781170737206) (lf 12953460881) (lf 12953460881)) (node (lf 990912328639266970) (lf 101165136265224) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3342663) (lf 6125057710773940551712) (lf 3342663) (lf 3342663))) (node (node (lf 50031738724379) (lf 8265096193911231774748) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581241) (lf 8265096213702441074752) (lf 1581241) (lf 1581241)) (node (lf 1099005867797004484) (lf 891817184522125320) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3506559) (lf 8560199068592405823526) (lf 3506559) (lf 3506559))) (node (node (lf 1297071879269629980) (lf 1026915279751938092) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 15235326147) (lf 9150593983432754987092) (lf 15235326147) (lf 15235326147)) (node (lf 7986798647) (lf 8560054939110678544396) (lf 7986798647) (lf 7986798647)) (lf 864790093561856052))) (node (node (node (lf 11074183301) (lf 9060728904) (lf 11074183301) (lf 11074183301)) (node (lf 127555698294950) (lf 8412724202890844700724) (lf 127555698294950) (lf 127555698294950)) (node (lf 5839167571) (lf 1103490772168654896) (lf 5839167571) (lf 5839167571)) (node (lf 3211553) (lf 7674593214670058078230) (lf 3211553) (lf 3211553))) (node (node (lf 14161191059) (lf 774704903586414620) (lf 14161191059) (lf 14161191059)) (node (lf 169328347856932) (lf 1026926274868150330) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332690034719) (lf 738678302235164680) (lf 53332690034719) (lf 53332690034719)) (node (lf 3473749) (lf 8560081971703559094304) (lf 3473749) (lf 3473749))) (node (node (lf 15944730714125) (lf 9150593952646429409308) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8412724209487914467392) (lf 1564735) (lf 1564735)) (node (lf 1908965) (lf 999913472794427400) (lf 1908965) (lf 1908965)) (node (lf 954848891969896476) (lf 7674728336952530599984) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 12953329809) (lf 8412697176895033917484) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276495052932) (lf 125351171489878) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2105533) (lf 8191246158425383026700) (lf 2105533) (lf 2105533)) (lf 98962892029963))) (node (node (node (lf 1138699) (lf 123154631229526) (lf 1138699) (lf 1138699)) (node (lf 97318390292645) (lf 1026920777309962294) (lf 97318390292645) (lf 97318390292645)) (node (lf 186922681532436) (lf 666609712007053320) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178801) (lf 7674737329858134196246) (lf 3178801) (lf 3178801))) (node (node (lf 12147925139) (lf 819740897981153308) (lf 12147925139) (lf 12147925139)) (node (lf 11437512784544503578646) (lf 1117009263874179130) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818512) (lf 855774093314916360) (lf 193520556818512) (lf 193520556818512)) (node (lf 3490145) (lf 828753601907441700) (lf 3490145) (lf 3490145))) (node (node (lf 121506572181645) (lf 810742499382820908) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819284126) (lf 119852807929928) (lf 12819284126) (lf 12819284126)) (node (lf 140753059315888) (lf 8191020978444014092300) (lf 140753059315888) (lf 140753059315888)) (node (lf 1116978478555529244) (lf 936859785516154954) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 12013887651) (lf 819754093999734836) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 1026943867188707424) (lf 40136939708425) (lf 40136939708425)) (node (lf 3162371) (lf 7674566191972782178324) (lf 3162371) (lf 3162371)) (lf 1026920779927552054)))) (node (node (node (node (lf 1106053) (lf 105562176553024) (lf 1106053) (lf 1106053)) (node (lf 15369281669) (lf 8412580087702768582708) (lf 15369281669) (lf 15369281669)) (node (lf 14832722117) (lf 134703328296968) (lf 14832722117) (lf 14832722117)) (node (lf 3195149) (lf 7305793440084505690132) (lf 3195149) (lf 3195149))) (node (node (lf 6346382602072256233604) (lf 123154362843232) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 8043735279319965663286) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 882786895388639240) (lf 1794139) (lf 1794139)) (node (lf 3375425) (lf 7305703371390492999706) (lf 3375425) (lf 3375425))) (node (node (lf 12282159251) (lf 8265006121918684200988) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 8456552506) (lf 12953526455) (lf 12953526455)) (node (lf 1859747) (lf 882802288551657480) (lf 1859747) (lf 1859747)) (node (lf 3424633) (lf 936849888703545382) (lf 3424633) (lf 3424633))) (node (node (lf 12819112095) (lf 7822284272944942678060) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595545760) (lf 981901273039814740) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2007269) (lf 7453205258689818394636) (lf 2007269) (lf 2007269)) (node (lf 94567060521004) (lf 8191291226307494019142) (lf 94567060521004) (lf 94567060521004)))) (node (node (node (lf 872488965) (lf 123154362794056) (lf 872488965) (lf 872488965)) (node (lf 15637733541) (lf 954862085505450036) (lf 15637733541) (lf 15637733541)) (node (lf 6375989323) (lf 1103490770692259866) (lf 6375989323) (lf 6375989323)) (node (lf 3293463) (lf 6493974572352735019030) (lf 3293463) (lf 3293463))) (node (node (lf 14026940557) (lf 136347495743499) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 1008906378935009334) (lf 3959857203) (lf 3959857203)) (node (lf 1810651) (lf 936831191234035720) (lf 1810651) (lf 1810651)) (node (lf 3162443) (lf 7305649331493499338784) (lf 3162443) (lf 3162443))) (node (node (lf 87421711769747) (lf 1008892084881113116) (lf 87421711769747) (lf 87421711769747)) (node (lf 32439015923739) (lf 954868682575216704) (lf 32439015923739) (lf 32439015923739)) (node (lf 57731273482311) (lf 891820483057057800) (lf 57731273482311) (lf 57731273482311)) (node (lf 9060286475) (lf 891813892698193962) (lf 9060286475) (lf 9060286475))) (node (node (lf 10805829789) (lf 954857684774584364) (lf 10805829789) (lf 10805829789)) (node (lf 8338874188302428700867) (lf 1026937271729553492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2039929) (lf 8560081960708442816524) (lf 2039929) (lf 2039929)) (lf 98960878764043))) (node (node (node (lf 1105927) (lf 981901276059746388) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 1026919677932896308) (lf 11611234467) (lf 11611234467)) (node (lf 5839151123) (lf 134703463465030) (lf 5839151123) (lf 5839151123)) (node (lf 3326241) (lf 882806692101259286) (lf 3326241) (lf 3326241))) (node (node (lf 7748434236364146507923) (lf 774704904660156444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103915996995749) (lf 116553870278714) (lf 103915996995749) (lf 103915996995749)) (node (lf 69825498701855) (lf 101165807435784) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424599) (lf 999900283084193824) (lf 3424599) (lf 3424599))) (node (node (lf 1279039888305586188) (lf 1026906485403975708) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 69823350956091) (lf 1026926275002662976) (lf 69823350956091) (lf 69823350956091)) (node (lf 1663147) (lf 5682263784414951669772) (lf 1663147) (lf 1663147)) (node (lf 85771235803164) (lf 8560226095687728234544) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 8265006124671624773776) (lf 1008900881376870444) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47834058006599) (lf 8456552534) (lf 47834058006599) (lf 47834058006599)) (node (lf 140753864720572) (lf 8560226075896518934540) (lf 140753864720572) (lf 140753864720572)) (lf 98964502642699))) (node (node (node (lf 614411) (lf 6845808651) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 7822284278442500816950) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002017000365523092) (lf 747674506507681800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3375413) (lf 8191291199919214952470) (lf 3375413) (lf 3375413))) (node (node (lf 10537312389) (lf 8043600157037493141532) (lf 10537312389) (lf 10537312389)) (node (lf 135802505339063) (lf 125351037157434) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101321425) (lf 792724797103849480) (lf 15101321425) (lf 15101321425)) (node (lf 3359079) (lf 8560081973902582349860) (lf 3359079) (lf 3359079))) (node (node (lf 8117414157133615939724) (lf 7822239236948668891180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 175926223028256) (lf 136347495612488) (lf 175926223028256) (lf 175926223028256)) (node (lf 811091) (lf 6493929530858903093260) (lf 811091) (lf 811091)) (node (lf 810742499986800684) (lf 1044957171689521246) (lf 810742499986800684) (lf 810742499986800684))) (node (node (lf 55528894275619) (lf 819754096684089396) (lf 55528894275619) (lf 55528894275619)) (node (lf 57729796874309) (lf 123153758863456) (lf 57729796874309) (lf 57729796874309)) (node (lf 3227907) (lf 828753600833699860) (lf 3227907) (lf 3227907)) (lf 100064014286859)))) (node (node (node (node (lf 1597573) (lf 105562445103168) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 98961818452020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027366541) (lf 134705073340424) (lf 14027366541) (lf 14027366541)) (node (lf 3211535) (lf 7674737328758622568468) (lf 3211535) (lf 3211535))) (node (node (lf 385055) (lf 123154363039840) (lf 385055) (lf 385055)) (node (lf 1369129474381430828) (lf 981884780365398070) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1558297154224209946) (lf 999880487445102600) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3522881) (lf 936849887898239002) (lf 3522881) (lf 3522881))) (node (node (lf 1237141) (lf 85767678918684) (lf 1237141) (lf 1237141)) (node (lf 16711622839) (lf 981890277923422272) (lf 16711622839) (lf 16711622839)) (node (lf 6778806309) (lf 1044931877552914440) (lf 6778806309) (lf 6778806309)) (node (lf 3539321) (lf 8191210143922015158310) (lf 3539321) (lf 3539321))) (node (node (lf 14966579355) (lf 8412580083304722071596) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 1117009263874195540) (lf 1597507) (lf 1597507)) (node (lf 8523817079) (lf 8560027917512914272268) (lf 8523817079) (lf 8523817079)) (lf 1116987274916986924))) (node (node (node (lf 1409392645) (lf 125353654517832) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 98962892308532) (lf 12416589989) (lf 12416589989)) (node (lf 1513262256791076936) (lf 1103490771363348516) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 3244315) (lf 7674566193072293806102) (lf 3244315) (lf 3244315))) (node (node (lf 936845490254913676) (lf 136348502573176) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3691405347) (lf 1026920779055136822) (lf 3691405347) (lf 3691405347)) (node (lf 15101304989) (lf 747682203089190920) (lf 15101304989) (lf 15101304989)) (node (lf 3342667) (lf 828753601639006240) (lf 3342667) (lf 3342667))) (node (node (lf 711654513434574986) (lf 85770363387932) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1414162721943142426) (lf 105559962075200) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 13208400238713586335782) (lf 1044942872669356040) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 774704906874748956) (lf 8191210146121038413866) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 15100813471) (lf 954857687458938924) (lf 15100813471) (lf 15100813471)) (node (lf 55531042054213) (lf 1008926169741606998) (lf 55531042054213) (lf 55531042054213)) (node (lf 25233924200) (lf 999900281742016524) (lf 25233924200) (lf 25233924200)) (lf 98961818288139))) (node (node (node (lf 581639) (lf 116555078336523) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 98964503052340) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 1103490773510832196) (lf 14698569923) (lf 14698569923)) (node (lf 3211559) (lf 1044936278686892054) (lf 3211559) (lf 3211559))) (node (node (lf 29139004465157) (lf 7084360458003596869660) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 125351037042746) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195679) (lf 909815090625380360) (lf 123710025195679) (lf 123710025195679)) (node (lf 3440987) (lf 7674728328156437577760) (lf 3440987) (lf 3440987))) (node (node (lf 121506840682651) (lf 6715425585324827770924) (lf 121506840682651) (lf 121506840682651)) (node (lf 34638576148527) (lf 105561572819008) (lf 34638576148527) (lf 34638576148527)) (node (lf 1908945) (lf 6272559594774731063308) (lf 1908945) (lf 1908945)) (node (lf 1008892084880637963) (lf 891820490707484740) (lf 1008892084880637963) (lf 1008892084880637963))) (node (node (lf 2886000675) (lf 1026915281496997932) (lf 2886000675) (lf 2886000675)) (node (lf 98530627489893313900199942) (lf 9150593986731289870426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 210015244501054) (lf 7305586274501646270484) (lf 210015244501054) (lf 210015244501054)) (lf 864791188308672523))) (node (node (node (lf 1663115) (lf 9329164374) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 8412580088802280210486) (lf 103915460010125) (lf 103915460010125)) (node (lf 65427317907527) (lf 882782497342062600) (lf 65427317907527) (lf 65427317907527)) (node (lf 3506485) (lf 6272613645666841002010) (lf 3506485) (lf 3506485))) (node (node (lf 14295408773) (lf 864776894657544220) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 1008926169741606970) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248821457) (lf 891803990382395400) (lf 17248821457) (lf 17248821457)) (node (lf 3342697) (lf 1044936279626416164) (lf 3342697) (lf 3342697))) (node (node (lf 2214846491) (lf 8412535047308448284716) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421857) (lf 119853613269064) (lf 106115691421857) (lf 106115691421857)) (node (lf 2023669) (lf 7674521151578461880332) (lf 2023669) (lf 2023669)) (node (lf 94567060160556) (lf 8560172060188781084734) (lf 94567060160556) (lf 94567060160556))) (node (node (lf 10773348927598900822020) (lf 98961818337332) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12101532530700077023300) (lf 1117018060370149476) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 3326211) (lf 8560036929110215540756) (lf 3326211) (lf 3326211)) (lf 4832313355))))))
set_option maxRecDepth 524288 in
private def p27573 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15f22ffc7050af900562ff80148bf717ec00a45f78bee00522f9c5f3002917be2f7801480cf0164033502f80ba40ba81ac0c700b640d233ec17f0cf909d603e82748a63165c29842e18b360b82171c59b05c508c6031823084b301f412c4fb980fa3ee208dc0610235025e03c80968a6b165c29a45338b2e14ca23bc59908ed0b7e2cd82de85cb166c17242dd8b360b722e4c5950b91050603d8140827f01ec09f414580f605121f4c06507d10ec61d883e49f47018c7d14067a13e019a33ec073018a052c098466d8a2a00d2306c60d0e2219cc15041738cfa1c0c336417182e617540b850c58d82110a1cdc5cd0baa0e521c9c39b0b9e0e4a861c4d313811afe34a86be8c771c8431d50c18186043285fc1950161188e08b80d68453017411440a58c46029232ec65d010d23fe477835d11fd18b6380862ca17b0bac82350118d4a182230ec0a52022187285dc0032173016403350b784b6415a85ac3a5080d08b611680a4a05f0a4481746b98e461ae2825c07d0161001e02c80068d530294825810e8c43029430e86210e421c4430486a9000f001c1ef50b387f210fa857c18900e642ba222c4eb088942c6175800ea15f031c1758112a15b00dc04345f9886a17e2312c6250149001e0038068a15701640874fc189da3f02854d06f0d8917e61fa80590bf1429e30e80a4a14b096c14e5031a06208a2383c7250e0e15f2824c059209101b6815806ca0ab016403650498076019a81fc28d001d1b9602c904080d70164035466586e60a82007c05920921b943328227001e001481f504980b2184431b9054845b412411650a38c6618fa331c015014a198c2f946af8d2a1aba32ec65d0149187e30f80a49f8302942228fc10c394286848837aa13f41c40d7509da0de186284dc4530992127284cc4c917e5425e1ab8374a12b1cac346c7250d19424e02c8181035e04343198650a0c701e405a827b20c5424638b869a8c07180c368508f9fa213c2846c59f0b75422e39586dd8e4a1b7238bc7190e2d422636c86f10e5d1b2e39286caa10f0adc1684ffb863a0c1a345c3751ff61a2a842d013059d420e2d484d30bb9420615b82cea0ff06741b7406b87f600f4035507d8d021a8438f8faaa0f70ac41ca5079859e41de34086a10e3e16f283ac2bd06c20cea393c7290e4e4052314c6290e46182a839c2b706761a2c39487130b7540a605580ad205141b615b906c8cc31c4433050718ca241be388860ca0cf0174833411380b602948258112a0db0b3c7f7833aa0d71ca43455069859e19c680985ba8c2f19c430b46678cce19c6338829ca0cf00e403350658e46185a831c04b012d41268248660a0c307341ce505b80ba416a822c17f029a0294042865d8c3a1c8430a45fd84ce0a722f8c65d0cca17c42fe86090d5a411282fc621014917e6052861d0c4217c42fc86090d524116822806aa0bb1c44354505b83be08a282cc3a509020f8a82bc0a50c3a17c4337829ca0ab019c001810ca0a7020c14d90518c2e19c63918670a09f01fc058504da0960292823d047014918ce3888632a09718cc824c7110c41411e31181eb021919d62fe8674a08b001c1f0462f8e4218ba2fac05b0be9410e02d803b2083019c815c0a52056182281dd03b0cb940d60c3810c8d7b1c8432e463d8e4618f2352c7210d49198e391861e8c83190438086bc8c4b40d4312414380f6050a2fac0c7014a187430f86210be217d42fc864d0c7a18cc0d881330992043a31ac6350e02198a81fc10d00ce40f6317903b8e42182281cc7230c5140de158839ca06b089c819c5fd0cc940c633280a50bfa18920a3c07b028d40be0ef8226828f03440a3502d85360294337902b8e421872814c049012d409e7d885b89f6b01ec0a346898b3e3ed2302c6050d113fbe7f7868a9fb70d142628fdaa04b11a4811c6d10b7a180e301871ca043181c7fb501f8b3e4054303c6070e4d407615885eb0add406e19d857b093940662d085470b71405e36882b70c0619fc16850158b3e17727f2cfe50d15404e38a86798e4a19e2803c59b200d180638b86010d360dd2303c6070e2616f2808c5f1201f1b04220500d889e11a2805c3490bad40262d683db090d401e16082dea00b06941b550038b2a178c2a985c8a00315ec1684fff8b3e16f27fec1ad09e13fee30386969ff31b342344ff78b561772341c7290d053fd60d683769fe7114c24e467b8cf60ddc300869a9fe31c9c7f7c7290ced3fb615a82d09fd712dc2eb47098e1215f2366c7190d991b6e36d87290c853fa63648fe78e521b6a7f2c7290e253f8e300868705dd3f862438fdf8d921b5639486d49fbb1c6433d4fdb8392022c0bb4fd9868a175a7ebc4b7081a10927eac5b91fa713bc7e8c7170e321bb2297c5970a5d3f3e227846684eb079c13a82589f9b0a7432e87210cdd3f2e1a185d683d71c0431a41e983d207ac2c943e580ca0f927e4c4bd08513f1e0cc84e29f8b10bc2214fc3897a10b27e0c7210d810f9e2cd82150a69087603283a907cd082e10e820b00693efe262834b0bad3ef62c183451f7713142eb4fb983da096237ac7250de93ede25e85d69f6b16ec7d9c5db1f631c4c7d7c7290e4d3eb62d185bc9f5716942de4fa988b6117401a4fa78b7a15d41674fa5857a0d4419c4fa383da08c27d0c4c908a6126a7cfc3db07fd) (q (ReplayFast.packedGroup 6 0x22dc45e88a711321244421885e82ab222442f872f0fe622dc0aa8493113105563cc876b0fe622dc45e807300e2455c88f815502a620a407181a90bce1f3c1938341072e21dc1a79082a2af22f4323864b0d9a1b5c379884390ee134c2278fcf108613ba444c7f3092222da3ccc79911121fcc45b88a71132455c248885ea2af22f4266807700e6127c36e86eb09de1b7c36b86cd08a2119c43b8843917a16a424383eb1085229e3f98493116d1e668ab834b0f321fcc45b855b114e1034892827521c1455e25c87f3116e45362ca912aa28f0254144514584224492895c5e30bad44962a69126985f1b4c15a8681059d309e26684f08fe722f43f988118e2a3ffa3f9c6dd117a01cc03b87f3225612dc8a688988fe71a343f988a70ab61e6489286dd228e01dc0389145111210348ab885f1022175c2cd8c2f184e1f3c04a80e30ed5204634688bd00e601d42f588111051455e3f988a70dba1a342ad8799224a4514444840d0c8a01dc03885990bae17a42f588991052210c88f85490ed6025421490d71ba5451645e807300ee40cc24f885f22ae226289ac44f0d96119a3f9d135113217a48a287150d1a1b7489a889922561c4c7d78645117a167c03980710fe61dac0a981a9088e458c282516d88b211da408c811226f0d5c19e5135a26e0ee403b91450e2a1b740399147226a217c81988890a1e3f5c2af852ea2d70c941725137a28a1c5436e8073228e44d442f86cb0d1a01d489b8466a2d312dc2cf840d22c612a289ac8bd00e601dc89a849f111212d41e48476a2cf0ac41c9516589a613c28b1c4c70bb1458615a835d05dd457e1a085d6a2bb0b04170515b879214ca8acc68f1fba421a8abc59922a317a42eb47f3902222f40398075067e41d419e82b70fe60d3c1ab87cf10520c441a485ed039a0e5a8a3c0d922a2451c42f5155896e103425451538dd613ba8a8c0d900e601c48a8876b02aa191c38b9144a2a3036445e859f020a1f3c2de87150cf2421c408514f8a2600d28a6c889093f133424f513580e601dc22684592269452e0398077206645262288ff99ff21b7a8a3c07300ea451438a868d0d9611a489bc57b226d45167ff88bca06f17ac81b51438bd6175a081c10308ed45062898511006944fe21d84eea27b11a423380d9077205ec21681a9087613ca89dc459095144e62cb85d6a24b01cc03a8347224944de19f8810a26b12844445133a1220dda898c1cb037602c2897c10505c544b60718154a25701cc03b84b309762224819885ea25341ac32151278a1e14c2892c8110f9e448e15b833ea2430a8c1ca511f80e601c488ec1ad02a5446e84d86df22331c5c2de505d889602c2819c45109411ab602e86ad20ba40cc88bd05f001608a27edc4c51fb60d14058807902ed44562ea8424a22712dc25747058dfa1c12327c1af0c9e020a888c199221f02ec058510d82a2020a885c0430cb944261f09011a02201a2883c19b01a204fa882c5610499440e041864f0361019e1b9818300cd44060c682eb02191896039805d052a062431250ff82d2175a336c5170cd90ed626185d687670ed41d98592a05f0d2416e4635897a10921c8c2eb018640bc31a810c871b0e441c685d6a1fb076c824903b044d43ee2c385c8a1f30b0416e43898712175a87bc03707f243d6034909d010943ce287852ea1e3185404250bf80c242fa2b6c56d0bad43be01b90b8a1db13042eb465b834a02c20eec1dd04aa196c0fe50eb87420f7a874c1a100c202c2873c1b121cb0214327d0650c9d438e82183cea1c3143c2ac50df8c561862838d0710361437615b8338a1b742047f78338a1b30b3c33c869906e9435e2b385d6a1ab09fc2eb50d38b9e15ba7e6cfcd045143460a48108a147043c8518132a19f0b9c1b350cd8bfe19da865c6b7218943260b480968ccf0a2c333452d8a5a0f3a863c6d90e154306063817f0c32186c3198653021a06bc85ac2e7215f0dc41b350ad810642ae84f8618a14f41bc82a509fa0de42e2839c52d20b30ea41e75053a07a42e2821c3af075a164a81fc25b012d40c685c903d20691ca634186768e4b0a2c12e81dd0ccf199c12a465b8cb619a22fac6ef09dd0c3602082670e490c16182858b0619062e0c585f48e4b01c4829465d80e21972391c05d206108b602e822c8e43169483945f980ee17e22f8c05f0be11c660c090428ccb0a3c332471180ee42d2387c295215d1c3621b90588e1306048604703830242aa380c181207d1bfe03890ac80d30164034413180e604c2113c05d044d021e038808684ab01d412a413380e604ca09ac07302690f8602f83e0810701c4041440580ee10121efc05f07bd0f8e02f83e284570174115410f80b6043a088c05b0221043602d810c810b01c4042440780ee101a37dc7190e111bc638c86fa8daf1c6436b46b18e321ac2343c7190d0d191639286448bef1c442fb465b8e22196a315c7110c551ade39090a68bdf1c842f746a18e421ada34fc6a10d3d1a4e35086928d031a84340464b8d42192a377c6f10ddd1b8637886e08db31bc436c46d18de21b4235ac6f10d69192637886488dfb1c0c37e46b38e061aca2ffc7290bfd1bde39486f68d2b1a5437f46e78d2a1b9a363c6950d8d194e38086528be71c8c2f946a38e461a8a32cc7230cb115f6387857c8e171c342be47058e16) (ReplayFast.packedGroup 6 0x914121854f0a761da42df87131f5e1dbc13482651a111dbe3cb85a10bb21e8a3b4c79b0fa207e4455453b99d6018c67387690e2a1cac2df88b50a76176445f4769804a0d2c12c8ce9069219e4130877721021dfa39fc679059d0e2e355854108ea11cc1c585990bae1cfc3b785bf0e263ebc3b485a10bb21dca39fc0af0152075c23884750d56018c030805700461cfc12d8347027e1e4c8ff827d04f2106488987af19a232946698cbd19aa01d4148818720ad1ebe057814b09c6332a3c9cc8f035a20ac3d787f90f2616fa39fc0af0152008c00b8097027e48021c5c5990bae02bc0548023002e0e2c1a18345012e04fc39f9201a3fe323c637814d191947fe8ff8c75029e32f28ffc151029631ca39fc73f0792156c3b151fd87e6203c69450df810a437c07451fb80e201dc63e84191a49158614685611a2547e68f98d228d57154c35551f1a2f201a28f6c0651a460fc469551098026001488451e980ca018465d83f119653d6e0328ce507e23372355c33523da1aac057833523ca0db442787e1102e0d742738f5a8d570cc43558553101e47bc42091e900c647c478c51f7889e40228afc4b722bd47d603291f507e60fe470b51f580ca32641f58c96a3e70fcc1fc8f5ea3e314e47bb431b8b660c6c3c151ef80ca479c7cc83fd1a8947b6355880f23d2479e1f983f11aa522ee1f98f6a844b412430482250d6d209e15a90d8901f02bc27346ab8aa60cd424891e5101e1aac3f8480fa3ca02bc27391e9101e0db47ad8827117616bc1ed91ec9177213c1ae8816904f209c1ae88ba901f02bc27391e90f0616748f38f5b23da47bc1ed88bb06c2203a8f7c0af09ce3d6c42783610ff947b643e886b23d713bc3748faf0bb1479e1a791eb23da0f6c43e91e710d547b645d91e7112d47ae42791e7106d47a60328f6aa3cf16742fac5dd0bea1cba8f2c0af00c6018418285b30f060daa8abc35d1fee0dd47efc69f0e611f961a591568c5303a431490b88fbb0dcc17587dc8fc712247ef84668d571f843f487e50d561f8a863c5ad218e4022355c44f201213bc36a86e8800f183c35583f3000d478e14686aca3c30a3439145f18be208a28efcec107e63b0a8eec0b9070a13ec0eb51db82c20c9a851c187018e052c85151d9a26616fa8ebc163064d47560658fb4a26344c48db51d3825a0cea8e7c6db02a547262d085b8a38717b47e551bb8ae615d48e151b7897e14128b9c31522e543860cb904a9fb70cc43c148a3881a10aa442c4cd093521fe1a58095050921be1ae837690d3134c7ad47e799f23c441f78f128f07179c2e4477d804201e403e82a3041a0a0a3bac20d05c9008601091cf0f051d9e03f807d0b0e1562010d1af0efa00843abc79f00fe01f487087438ab622ba010c5e700420d142ca8fba80431dd4010832f0e8646f443487568e871f9c3b387428fcf1dd4010832f0fce21a6056807b10d2138c8e947e7865e179c8db477580fe01ec2638775096e12b23bac02110d221bc266887e80431dd4056802100f607147ed4775a3760cbc056807b2392138c1b788851d423d6c1b087e7025e1dd2442c8a3110a134c44848a38992136c45151d3825e3a828e4c5e7065e46f48dbc4b10b9212dc03f8079005a00642a691d4896302b403f807b0b12139c25851af897a47223f7c1d307391c2e38586d108cd1e36261834523a51e2e26284288ecf01fc03e87668efb1df43c491af0b4a16f43898faf0ab622cc3f785da8f1301fc03e90e08efb1df43c58789057a169403f807d0b7a1c548db807f00f6113422891130f191e2e3c5877c8f271c5433c90868f17130403c807b0f161d0c1a280fb02f11e2e8de878d025e3eac38a86dd091e1e4c84d878aa3ab0f3c21551d38b32450a8e8c2110505473e03f807d0ab64384406507da0fa0b428e6c3610d111fbe3f783611165472e38a86792101472603f8079088e10a28e3c45108d146f603f807b096a46f28e2c67f0da240328e1c46923830b448dfc6810da546f622c84aea3730d0c8dc47e791220d843f351b585de46d42dd4767a1c2156c3b351b980f201f48dc51bba35e1df28dcc2a3050946de38385070ab13f8e7f1872ca36b181438f515f8b36457a8d7c07f00fa156c8d751b3899a12728d8d09d0dfd46be87087eea35b07141cb51ab805202b408d51a98df61cb28d3c34310bd46962ea839ca34740f408641f18ae215dc24341ef83de07c42c951a189921b7437584f0a33f13ec273519d80ba076c2f7519b818e1aa28ccc077086e1ada8cbc19d027d46562d385daa327065c0585191833202c28c7c26f231b079c12c518b9da63d1c7ac8197070a0d9a7d3c3770d321a6c33c87171f4d46265fd855b13c11c9e3938712a30f44cc7d55185a0220f7a8c1d08b0939460605d80b31ad945fe24c84068263061c0638130a2fb42a4220517b8186031c6ab51798be6182a8bbc03921711aa602d86a8a2eb014c01a461784ce185c04340d18336034408d504d83024134088517385820d2416f5171833a0d9a8b7cfdd0d3540861b09020a2af131404a817a9113113c44448bd89a622de84188a789e22266377872e9113420c23488778d9a1cb242fc2a30739210e10682dc9053040419282de8fe7179c2eb47cf8976175a3ccc5b30a9a1dae2f185c8864f032c09f415582aa1bbc36c86d10fe6))) (q (q (ReplayFast.packedGroup 6 0xfe41dc8065114a13dc64748a580ca049c7c746b18ee607c4358806500c6018402b8027002e229427b84fb09ea13e46f78127091e38ac1e785970bae18b40ff8f691cb63a7c78b83f500e6031c7ba852d1df600ec0ed90490c1218bc2f783d30e0507fe0138017079e1464032806300c2008c1f983fd1cb23db478981810a5a3be401d81db2092182c30786590ca607fc0d882cb21a138ae8f98f609be741dc8434def80ca049c76a83f31da5327e76e83f31dbd22964528127024a3b5a452c065114a323e0938f6a914b0fcc64784fd09fe123c4524c93848a3d42452c8a5024e3d8a452c027002e0f3c2cb841f0bae049c3168ea1114a36fa647c1271ee51dce3588773116b225c1ed886a912734ac1f68d208ee71dcc86f47c58a9e224a3b9c77303e2019442d87c50a82049c82647c590b607c43b986b10d56226c032806300c2049c092810123e63e3c8268f131cb23b4c43587c50ad6168c7a385b908d61c023c7c34b0f1d216e0f880651e511dce355849508ea07c2235c7150cf23fb20f8c6b108d6019464c885b1c3e0ff47118e0b0b8e22d444d873b07f247d40318dfb00ae1dcc1e4886b03e2224a3b9c06519320ff4711877323e922d623580651932216c70f83fd1c4647d46168e2100c2377c0318dfb0d62009c00b84fb09ea13e46f68181091e14b41e788b51be507c62d185b90e2a1c4c37a86d503e2121c293845508ae00ec0ed91792091216e032846b1c4213dc358846b191e150421d854f1126225c355889b0b4216e438d87130d661b541ff83b9077e216c2608477089a40244354c8f80ca388471184f70d56226c415c547112d11ae358806300c211ac1f983ef07ea323c7148e1b1c1e37fc6f18e2b09ee1cec208841f1c4e35c421a80371055323e235855f07e6383419782451bde381a45ac5d70a3200ec0ed90490c16183c32c865303fe07f40d881b50596096c0a48371069922960a68eaa90fb018c648828d048a324a43ac1e303c217fa35dc5b90bfe1c4a235cc9508d612160948c8e88d7327c35d806109ee327424783eb07e210c42498c8b090a0f6c235448580c632440308c8b00ae1ce423ec87919ce1a2443e446b916a217443a847d090a11ac30185b88d77203c64f46b1815e13ac0ad86b10d561aec64e8c9f092a138c260845908ee0f242af80631922019464c8ca10a72229445a46bb89d61ac403286bb1e53049c6914e1987da34ea709c24319e91aee0ad86b1024e349c35d855f1a551aee35886ab07da1aec69048a58a8e15244524e1183ea018c12346b58d6a1c72455c1271a4d1da614a90b08d631ac409390148d6340540ad86b10ed20fbc1fa8e291c36104420f8e271ae201dc21a803700c2378c0318dff10571594704828d105604a46f8482b80ae060482047978cf20b523b4c6b1202a056c35580651c3e388c1fd8e17083e35a42b28e050ed202bc032854702520cbc18e8ded10560db41b98e108ed3018c45a824b0a922294108826b0f2d1ac680a815b0d561da47098541216a153c45584ef0dda1ac429283fe9c2701947944769a02a056c1f7855f1c32437c1e487691beb090c6fa47698a8245dc0318dfd00761aac1468def1c2642d419187689c270dc412d829b213e19ca6f7c0631bfa0a340308de1015e04a46f781810e0242c4173836d1c2545de1228e06a1bf1aac24a501582b6019480a8e0d1c160fd42af8e0ea16b3f4c2df50158d56019424a8475202a413682683fb07de3db2826cf5f07ea3d9280ac06502b6157c7c7cf691dcf0fbc7b0452d804e005c2964cd3a1ae15b4127462d815e475a0adc6ab00ca0e2c3168d2323e6056c70586bb88ea12520adc62d00ca0e2c69191f31ed6018472c80631e2610f435580af01b200e406186bb0c12182c308862f20ca40e433a91011eb2334c6dc815b025647740a48dcf81d2118c24a415b80c2019472c80d900c63c4c0548057002e3d1c146829d04b6025c20c8f6700ee1adc0c3812b02b63a6a669c0651a4600e40578025010a1bfc0a4815104b63b4c12c91dd1e6e097c7a346bb80ca45dc691462d87160194030862d101e39c2316c6ab0716334c093849502520ff421e80af00ca18b48fa8e211c4637b423884e3092e373c77380110006031c6f384a71c3a101c84f86ba9dcf01946f68ee720923ca61218df29dcf060403180651bf602bc304860f0c5e194c880810d035e42d47084eab806e42ac0424dcf815e019401181491b9e35a40a6813f1bcd373e0578023083204fc889462d8d560e2c669849508c604a41fc80af00ca008c01c80c3101e3b9c7c7847108e63f9c6e7862d0292052c755841909520502316c06300ca3ca401c80e90c5a183c8334fe782a2437a741c13f1b133624741814f1b2936260a8814b1b1134f62df86031f9d342625b877e99d3167c2ec4ce785d60a548264cd38716332e032880f1a8922fe253877e8ff317ac7ec47d1812a10b23d7c1db23c10e2e1c5880f23dd0e2e2ae838a8f470d5c80a438b87d60fcc35580af0716348469e849509c6116425a812708ed1e6e2eb879386fa0daa3bfc0af00463ed233ec45108ce1b247f3906b093a052c33e81af06a60ce23bbc10902551dce01380170a751dbe0b2813e8717009c00b838b0a77153c1e7438b88e647f41f985990a8210f435580250bae0e2c1a5834904b2) (ReplayFast.packedGroup 6 0x18465980c300c633fc02b882b1902107c69b841510ae3504686885b874614ea42bc0a9002e025c12d806300ca33fc1398d19051a0a72415c15101091f76054801704ee025a3e2d06500ca018465980c300c633fc06c8057004a05243f284831902107c20a8d371a82011c1d1853b04b2343229dc07503be17ca241c03f010907c6057802302ba04fa04ec11100ca348c0f88483091e04a404e440180ca018465981810186018c67f80af00ae1f140d886510c661c2488082e7080102760328cdd00c232cc0c084eb183217a425e809d0ade0e2429d86330ca21f140d8453b80ca018465980c300c633fc05780570e124404173836d1a5d02760328061196606046a184eb0186018c67f80570a7634dc3e2809d03b6216a3e2c0af00ca008c0a484438296229204ec0470362194432b862b0d8e03a422183bb013a17da29dc06500c232cc0c0852d19e2011429d8c810d6b0544873453b80ca0184659818100c633fc02b8419048a350468c8077085e0a348654483888e07c2200cd2f06fa0d9a1dec52f044b163423b41f180ca348c0308cb3025233740f8831d065e018c67f80af0aca34641b687dd1a5d07c60328d23066a01946a181111a460184659812919ba332c276843308f6120c061806319fe226c0f883b9008e0fdc43285b90e2621d439d80570f8a0ef422186c7002907c641585b90d6a1002088c065022207c442b8c97110214ec1124c998a720a3435683e3001a004c8f0453b8abe0fb429d4c9790ae07c408880651a46224e2af889290af07c4088806510ae348c69083eb1a4d215e08881f110ad32460328cdb19c20fac66e486580ca219469b8d4307ee351a432c8651a7e0fac6a84c8d87d6340a645cc8507d631fa445cd1707d63472443c24519a922060938c9889ff13fc2eb4857824e215a43ec06119620fac65b486587e2386242bd1f5193914ee0938ca0844b049c64b41f190ae14ec1fd81f1022201941128065024e157c71148578a760fe40f880651ed2049c70f470d85d61c02360d07121711a9e30490b8810f099c043462d8bd2141229dc065022207c47af81271c2d1216146904483e30fcc088806503e23e3c112c55f209907c60f8811107de0fd41128063024e37e470d82451d42380a1ecc2451e9d08960308e57024e3772088c111024e08921c7c061030a063c6524225890a08940f88061071e12046458de107ea157c6f1438f890a07c411284390222018c030853b07ea18b42af8de11bfa063c1c78d6d083238941228e0700ee015c715438f8abe0f648bb4389871e0e221ecc03700c637f402b83d91be918b629d843900c6018402b8e291bfe378c208818f1c4e01dc2b28e2b1c1115b635c84048a7710e4031806100ae32746458c910822326c1d2855f194214e438686a70d72101c24b84990efe3232242c22507e604441f881f108721214650887d00c2322c0c7805708861b048cc86b7193601c420c8c6e890b044411283f303e213b42424225822207c403282250a76387c2b684ed025237b22b6c06519320ff4711862d00c2377c0c7843300ae15b486547c18d8e110a316c06300ca37ec14682451c0915b6032807100ee35a420c8e1c8a77049c088447d8c0616fa112c44703e2131c0888065024e104470e81ff083a11c42548491079210ec1dc8225110e222c2a485bf0d6a0ffa112c06509321dfc6f341ff866a1252088c6b1077207c40328063004e005c432811103fe0f3c20882251c1611f43168cd288fb01947b384c700c63a6c256849910ae153c12681f5042a11bc3e086d30d020b52112c11103fe21940f88225192a104469286b108fa34ac296856b1c2233b223ec3a500c232bc0c7806319f210e402b85390e1a1a9c35c840709323304316856d23c6344a112c1f108720444208806300c2015c1fa82251ee2397c78d8077031e12042b28e2b1e95089601380170a7607fe08881f100ca018c0308475192a382c6ed8df707ea383c2b58ea11c010446032811108ea325470583f31c1904460f8806300c2015c0ff843908fa38346938e5b1e2e0fd40c784811eea14b40928efb1daa00ec85c86090d4a18bc08887030012004411283e288fb07c40ff843910ca131c031806107e60fc48f68c9519f232bc8fd81250902335c27688810a0a170c02b847c91030184657848110d507fe0f880651c163da40928ed309da019469181ff1da521960f88065097a107425b84170efe3aac4328e0b1ed23d9c74d8499024a22042768ed29d5712dc3bf8417083a12f46938c951a4a330424c8125110213b466b4865896e1dfc20b841d03e201841f98e5b1ede3a7c240849910c93a8621c8057031e120439c8e2b851a1adc3548609217537be0ef8722991f0a4482d48ab80ca018c7788da300761bfe13390ab0dfd1c9e393908c914b04fc662485b848633c21ecc28d03b6099c32e808707b2186433082288ee716943388fec8d63009c00b85990b2e0f3a0f8c77303e21ac442d84f71149216e35881f110b622960938d2890b707c43b986b110b62294031806109f613d427c88ab07d6049c2478cf9195e34ac6098d2119ae14b42eb862d1982031c647828d220a344a647c3eb1a4247ec0318cf91a5614b467681db00c232bc0c084310d520f6c39148ab83e21ac445548a587e222aa42dc85b0d631dcc0f886b107de)) (q (ReplayFast.packedGroup 6 0xe40578023083236f40428149029e04fc74f46a7822202741f980611cb6030c0318f170c1640e4304803900ae3dbc03b83a5233a14ec77d8f390a5a118c23980e902921f742144385822203641bcc06102550a860c781ff8902043a075c09d07de0fcc2af8f60813b019404e876301d647cc826855f1ed103ae04e811100ca1d8c01c80af004603ac7b683fd1ed2107c6dc90b90c1641940428149029e04fc74d40eb8222027401c86a70ec6044403080651cb2030c0ff855f1ed203ac27d8f6b031e10cc150834f035218bc08682e7231601940318f1300ae009414b828d070903ae04e876300ca04440308e590abe3da40318f1300ae00940758f6b031e10cc1bc8f47051a419c30483858d6e01d40388f371b72091c13b825886f31d8c04e811100c2019472c80c3007207fc2af8f6901d63dac0c78433054202bc054838503ae05241bc84630c510de60138017079e154424a42a180c2019472c80631e26015c1828f59052a0bac399904681d71d8c03281ff00c239642af8f690a82018c78984c70d56056c44d80eb05420d3c17583050fd10a860328f4703523d641c2882106f242442df40eb813a044403080650ec6396401c81ff0abe3da4263815b0d56226c06180631e2606a414b828d20ce18243058611048e18bc81c867503ea14b4880846301d63e9c150408384ce020a3b1c12903fd0eee11f853084e30fec62f41ff813a044403281ff1da609c4765876300ca0eec1228ee88ec7019401c8d950ec61f1430c80848ec701940a48d89004602bc09f4271822201940ff8ed3013a02bc011827102923a0c088809d03fe019476982710292018c76090670c2219d414680a9002e429404b43bb87fa0fec772841f1db909c603280611c7a030c0318ec120ce182430586592072419401c80e908c609c477287631dba0fec1dd8ee9010a36541218eb7233a01dc20a8ee28ec7019420f80851b2909c603180651d82009c00b802508760fe41fe8c9f1dd214b41e78eb70a32076c0fe825b04ba096476341ff82220274032806300c209c43b181ff014206047268e6f10ae419c3e0861283ff0274088803900ca018c030885b1ed23c9c73780c303fe419a42dc09d022200e4360885789d6215a0ffc6c10c1613ac81c80e908c607fa3c9c181018600e402b86090c16183c31786b72072194c38180e90362118c27584d121bd1d8e1388111015e0194011814902961d8c09f8ea88ec7008c0a480af022202741fc83fd027e1d8a3b7c4b708511d8e0a5806500c6018402b8d891d163a6c7178ea51d5a060420c8ea7048a01dc2178e970eb3419c146902a8e9f0a4438c463790ae1d722e2c0af06cd110e05780230edd09c6057806500c209c40c081831cb239843c9827103020184032817f1c5e0274088806100ca30d401c83371ce60fec73290b9083e182c6bd906510550cde68490d684e302740888039015e0194011844304e20cdc2e286370802130426284b7083a05046c4874f0eb20fec1df87630f8a1864415854f1ba11f1601c909e8eb302bc03280611b923994752882b0186430430c8f790c664402373c82b213a419a31bc0d900ca01842cb85d10d6230d462f8c2502f6030c0a88fe7077e1d8a2e2c421080213fe2cc8595092910062b185d6866f0274032811100c6311c78983371b46107c2108f2121ae0fec795433780c201940318e4d0186311c01c815110563f9c30c861b08c618cc32987030362125435585c50992175c7f584c50eb109c604e811100ca018c19b82710ad610047898f0b048622aa200c56b007202bc032806100ae42e4304860b0c2218bc8328675105635ec6d887090cca0a3415082e7215e370a138c337013a044401c806504e20fec1d38dd084e30cdc04e81110072019403182711b460e9e855882a84e30cdc04e81110072019485c860b20ca20ac1388dc908220e9a138c063004a096413a827104950e9e01c806500c2015c85c86090c1618bc35e9065105635ec6e68dad01861c0c38482910a76416c174919908aa0e9c863433781520274088803900ca018c0308057002e009420f8415080242e4304860b0c5e18ec35e903909fe09fc04b834902ca096410f854f209a14bc11f85070c6e39947908ea51e9a3e347a080c30e060a3409883372332416c074844f218d18de01c806500c6018402b83fb1e5639cc7ca8f430186216a27fc56500c6157c1254443813a044401c8443213e1942221c4eb013a04440578065004606c40a48e83029605240578023097a107c20a84010886050420a84bd09ba160c27b84a889bb12f427f444380ca30dc27f44018152052400b8097029600e4057806500c6018402b802304f209fc09f8ea71d0e3a447528e8b1c5e0e8c82480c30a76182a04ec0650222348c04e812919ba110c20084471a851006275806500c232cc0c080c3021e18cc32886390dce30640578023036210040a4814b198a050425e84970bae13e46a2843309b9110e032806119660444691809d025233740c080c3021e18cc32886370cea18c43e28d4310ae06c40a481510886320242bc4ed02b5110e032806119660604061810f0c6e19d422188571a19110e032806119660604061810f0c6619440318cff015e008c03a82910d5210f422181b08f8b019466e87c510ea00fc0238c81083e34da43ad06500ca) (ReplayFast.packedGroup 6 0x1aac2038495092e166427183371aa509ce05780630a820fb41398cfd19b6345c2eb853903020a341c190cf0459062e06c80a900c6015c00b8655031610841f6817519fa336c68b809703020a3485b465580c613dc26e8c1f181a3044603818f09020a348cd418b884213fc057806321ae347c6728ccd1a0e139c146814b0316354a2b3c65505d201dc2108415183634e42eb83ed0ace353232ac2e900ee01c46018c7f19060fb420990d719110ba6039807100ea02bc011802505d231cc63c8259069604fa174c07300ee110c20a8cc6853f07f404e8735053e01c40398c8b088633241f58cc2853f02740fe82e90716222c14680eb025232440c088650222030c02b83d7053e015c69d83a1008e195239ac09d03fa0ba41c5888b051a03ac0948c91030204440618057053e34ec1d080470f7a1cd430783d7035e14ec2f9814902a234440ed8c8b0fba33d239ac0730e6a33242f5831920fe0e623dec0af06e20dcc1b58d308cab17cc0ed8e1287af18c41eb861e853f02740fe82e90716222c14680eb025232440c081110186008c1f58857053e0dc41b98d2d0f7a06c40a4814b232e330a14fc28d0302015c01281b50caa183c33a8075053e342c12d82588f7b060406180570ca2183c31980730e12330c17391708dff008c0a4814b232e3322307c6510c9a18cc35b83d787ae043a1c5c1fd01d61594122886485d3018c6468cfc84e730841f68c1683fb03ac094809d07de0fd40fe82e904e6107c2af8ee084e70ba404e83f5022200e4075812900c609cc7628d8f04863abc12286ff1d7909ce174809d022200e407580c307160fd40948057048a366c139823f1d750e2e17481fd01d60274088838b082204a430783f50072030c02b8d911d9e09cc1218eb08c1f0fd401c80c320ce0a3430486110cea0a743078d9b1b2e090c03b83a5233a3632307c25b0186419c304862f2202182c83283f50072015c011802504e6021412f8149029e183c12182591d91183e75991971cf90e2e174809d07ea0fbc088803901d604a406180571dc2364c13982431d690ba60fe809d07ea0fbc08880eb00ae0ba4307838b0f7a159420f855f1ea51ef601c905300ae183c1fa80c3015e0a8438183d307ae1ccc2738dd90ad636d21c5c1810072030c27584f707161ad482982a11bb209146da438b883e414c1508c931f250ba60fe809d07ea0fbc088803900c60e2c17484110abe369c7978793905610d41d2874f8c2a0f66350840485d3018c174438b80c6107c174c55f1e4907f604e8111007203ac09481fd07160ba41ec90b907e60fbc0318f23018602bc304862f0d420a843818f3107a60f5c20c84e31e5a125c20343d987de0fcc01c80570c1e1d3c3c990b907b21e4c02b860f07e600e406186090c5e1c0c1e98419048a3d5477a807723391e4e1fa83f307de00e406180571f223c1485c81db0c12182c31784190e063e6c1e980770be51d3e02b860f07e60fd4121823f1ead183e0c080c320ce0a34304906f0c5e1af438183db07ae445a174c3f307ea183c17482431bad0ba61fa83f300c60ba41218f3285d307d401c82e88c1f0fd41f980390186018c02b874f0c1e3ccc1398f048e9f0fcc0578d9d2092182431782a109ce3752307c5c70072030c0a890b90c1640e46e742e9a172054403881810072030c02b86090c16183c3c9862f2072194c14682950e12039c0d782e921b109ce038827287170fbc1f983f50072030c032806300ae327c7618eed0716366403882431d7209ce0ed827320920f4c8bc438b8716090c75c438b80c63b0c01c805703b610647758077074a45e4833427383b601c482486090c5e1af48ce810f07aa027c11441fd897a123c27583ef07e60fd4094838b03fa09cc1228f9084e70fcc1fa80a900c6005c1228f331dda1ef40a481511bae106404b823f1f3609cc7828077086a1d3c7a247bd830200e4360476390a60f6c42e46598f7a0f6c3e641fd807202a40318027002e3b347ab8f4f1e1a06041e7852d0a323bd482481db0d82182c0a481510cb236cc81f81fc87170cbc1fa83f3007204a4061806321721824317838b1e663bb488087011f12158617385c4871704a412180392172182435e862f0186018c1c586b10ac10e2e1f983ef1e463b7c781828d0715158606180392172182431782a10c16419435e84eb07e60194031856123be3cc40c086c1105613e40a58da50bae110c746456187e60a3488085610b8a0b9c38090fd1d7115861f98edb1e020e2e38181db07b608a21c2c41518fd03ae1c580eb0222018465780c30ec6349c04e8431070a063c24091ed00c633e42b086a8871703ac04e87631a4e0fac8fd8d20870b0e14075809d0ec6349c1f8806300c234a427d838b0d56226c41087e9060a0d3c3e248218d56226c0308caf00c633e417587c58e4e227a3b1c09d0ec603ac4494763822201840758caf00c633e4609809d00ae107c63e8411083a349421a83a50e66335c2b686310ec6061c66081f119a51d8e07580570222018c67c8061195e107c63e809d0822349421a83a50e66335c06180af021e12048cf8d288e6700fc03880c3030220ac30c86150c6617dc35b8223021903ae0888039217202741fa83f300ca182435080eb209a3dd42088f710d4f10d41d2840481d7182c075855f0d4e044404e83f320ca)))) (q (q (q (ReplayFast.packedGroup 6 0x18dc0428cd119be333c074c615074a4672070c111013a03ac0fe82730316039c00a8081087610a206fc3f100c6015c7ad838b1a0d005604e811101d607f40c5827301ce0fc4218812900c600546688d0118ee341c42b807701be091467b40df80c604a466881810186008c06f810f0d5218cc147865119f606c40a4814b232e32fa06fc42300c604a466886b1015e120468280df051e33ec27384f90f35037e0c080c300c6015c3079047036a0b9c1b883730b8a33ea00ac111013a03ac0fe818b04e6039c09480e9091e056c0c580e90222027407581fd04e6039c21d84bd0852124c27583f108621ac406183850902005406f807700e6352c66384f90705037e0c0843100ae432a00ac09d0222030c07581fd031609cc073843107e203a4249848f070a0f4c0c084eb00ae026c1c486390cae1c240d88223002a038406f83290f710e2604e84eb08621f021c2c18109d6015c39c8879021e18cc67386a90ca20a340da82b98c0216fa0adc4310186015c66f8f5b00ee0e942968ccf008a076c00a86bf080903a604e811101d607f40c5827301ce10c409480c301d2337c7ad80770572056c0c784810d520a3444342b9916a0272074c111013a03ac0fe818b04e6039c42b886b07b6027408880eb03fa062c13980e710ae225a073c129004e005c07383cf08c6123c15c8385072235246708181074a10d403b80c307123474122823f1aa233d429c804503b646743918627052a03a437f8d30871306041d2843500ee02bc02b828d066e0f5c24086b90712353a1c8c12901ce009c00b83cf091e0ae41c280c3015e015c20f8c8318ea01dc21a83a50aca060463d828d066e0f5c24086b9190e0e261c48406870b018c681841f18ed0ae600b8027079e118c0618063007e0ae47f38cd0857302bc02b838b19c2337c21a82b90722063c2738ce285730a342b28cd481cf04a40318057070a039c681838b19c1039e1c283b902520f242b2803f00e2030c03180570776334467b8d01030205444158435074a3f9c30c86150c3618ac31985f70c761a8435b865301ce0a8415c8407051619f21ddc0570716335466f828d086a0e440c78ce309ee437a1c8c057071600fc04080710186008c82383d705d6419466c80850292465c8ff438b807e01c40618181071620aa1c2c129018602bc0318057070a107c6418c7518ee01dc21a83a50302159463d828d066e0f5c24086b9190e101c27b8389892e138a1c2c1290186018c6a48d0319c2321421a83a503020e1468e8389021e18e435783e30a7209146a843898902353c1c486ab079212521c4c423025233840c080631a061ac4057802509f2175c1c4827d063a09641b38d11072234c21c2c1811a9210d403b80631a06030c02b828d066e183c823848105ce0bac6a78d31101e13ac0da83710b890e0e22185d6853f09141dd4273831610440fe80eb02520444061809d00c6015c20c827307060a7c1c28d0319c206040a8848307171864832863307ae043c05183d30e650e16088803f03fa03ac09482451eb6060442b86b4853f07f4075829f01390e0e038829f990a0fc41228c8884e70274139873907b61cf2139c18b083210440fe80eb02520274088827319c2335463a84311eb60a7c0c7818719c622fc65e429f807e018c668828d00ae197413384fc84e7062c20c841103fa03ac094811101860274057806300ae008c0c08273190a31dc63d843110ae0a3419b860f090206c4643814923fe129c0a04273830207f408880c3013a018c02b803f02a2120c35a906510ae0f5c681828d1a39062e0fe80eb02520444061809d00c6015c1c5829f0ace062c1398385030210541c18cfd1a2e31fc1468151090641941eb4383882a060406180570742011c1f6838301460f5c832882b0abe32221c1c4150302030c03180570c6231dc63d8c0319120a341c1904706fa1582318c06300ae1ccc2af8d06870b336c1f687348707104c86b42738186015c13983a107da0e0c05180a10c1e18c432a83850e6b157c67246558abe347a318c55f1a690e16057802306e606bc0a48151029604fc20a8c7284e7030c031805719fa336c68b8d2d051a06041b9860f035e05441c2418b813a07f414f8567071603ac09481110186018c02b818b04e610d41d2838319fa336c68b8d2d051a060485e43838186018c02b804707da0e0c6688ce519b2440431885f303b613f61218cce87070fb402380c300c6015c1c18d1519ee347c88086310be6076c1218cea870706041f6804701860364057806300ae0e0c6838cfb0b8e0dcc14783370c1e12040da81af1a0a13ac0a8849509c631dc210916c870706040618057051a417c82385f705d6076c69a824319dd09ce69c83ed0abe35320c5c09d03fa0a7c2b3838b01d604a408880c300c6015c012818b19be340469c8d1b03020e84023828d07ae41942f9853b03b6343c679825904b609dc8868c82831703ac139818a866f0604354427386fa0c742e2418b813a03ac0fe829f0ace0e2c0948111031609cc21584c5096e13043bf91ff092a1aac240875284e713f4215418b886a030c031818b04e613dc26e8c1f181a30440c78481051a1aa2139c435084209cc19b81810706018c32a90d7181a0a34608465580c6347c1468d06866f302419b8ce487070e9421a80af00ae1aa41eb84810d72) (ReplayFast.packedGroup 6 0x16f23acc1a902ed1d4e15382888e7b16ac1ae85da8e7706dc058473981b204b40bc4735898a1c5438e86cb0dde44f2399cfef21b91c461ab908d1fca4372384d0872026423237fc2b5219a3fb2373cff10bb51b061dc852e8d7f16f4242c7150cf21b2c2424469a37e11a235dc24f04de093235ac4cd09a62e5a358c7970e291a9e233848707d613ba32fc4510cbe40ca33ec451110a197e7f484668cbb136c5e5465986f642442dd4617889e185a2bfc57f0bad181e22786068caf16543f9465589e63f442df4641a2463fbc840463786ae2c42318c6d7090d18ae2698357035a22da313c3bf1f9d186e151828883fb038c0d681fd2019122608584888c2f038c303460f8686450a303c5a3204911ae2358faa8c0b0ad4071907c8c0706b48c345f1832602c22f7c35720d9171e00a87b48b8b084429a4567842214c22b0c015106114ee2a785308a5b064c0eb42a5854a0a2227ed0950bb5122e2a78534890b400423444838b3e16944fb447f8b5640821c1c1a30235021e2d1838280830104043447980ba14ea239c4b71145110e0cc919e884710d438840eb833e03aa209c03f1055101626287d0880317ac8d343e3868220a21ebc35d1fed0f4e07c91728777012c10f43a790160e46039807522450e3e3018fac871702cc8644389a21208aa1c2d1090be10e0e227848a86fb16b42d185a918010cb65128b6701c62492193c0e311110ba66e58d3f006e42b215fc1db052a089a0f1c459095506ce0cf83268317167c81385d8822308747a340eb894e1392074c5e3065a172206fc4bf0696454204ec1a106d9020e0f2823080af013404b40178a12150c35d401580c20054075809d002e015c04181291949020e1f781e307ea0fcc03080df01060fcc03080e881bf018406f80e9825238fa06fc0610252107471d40838252435c7214057802e037c030801501d602740888063010600e41f783f307ea078c0c580570802393c3738d7e80af01840318057096e1dfc074841d0826392c7368d791c5a399c1228071086a121472940e98982018c03083831c9e39e46bf8e31082e14b4038882b018a39d40748e448317062c21184210705062e1f781e307ea01840c5841f21ae39b20c5c3f507e60184057806300ae0e0c7278e790832091473a8e5500ee10d41d2828d20ce182435086b7080e061424b84e51ced020e088801500c2020c6388151007e06a400b80df013a036441586150d42038431b8cb7031610742098cb1196a0e8421a840483170184602840081c313140bd4083802a01840318ca9002e037c075809d010632dc21883f123d2215c2e38245113632b4146873b0352015c865889f071e060c393408380c2301420f84211962435c1f68cba802f005404e8061002e0ee41f783ed10fa157c65d401781d6037c0948061002a02740888083194a32c400b8cb7083e10446388cb5007e1e4a00bc01500c2018c65480eb013a044421891e910ae090c653804503b60914656828d01c231c4221801719460d2c0a5875c81c3215c088815104ce1e3c31b40838252018401c83f307ea038473c82431c8a38fc82486090c1641941c286bd00c2018c72781db051a08a41ea80831afe110c7188073018a4672041c151010503861fa803900c2018c094818b083e06cc71a8e431ae609141218e3701c238ca0d9c061083e0fd401c855f074e360a0c5c0610abe39b206fc01501d6027408880df03160fbc0d984dd03c701843588c3283670fd427b8501015e018c03081b3013e0afc0c181851cf6398c728824306fa0d9c0f18e46857f027c03080af00c638d47218e41048606447198e3906fa0d9c0f1c2e721f906ce1fa83ef007213dc280806100c6015c0d98e3b1c6a390c720841f048a10e46b98e3700e20a3482041b387ea0fbc27b806300c2015c0d981e31cd6392c7368d79087209142218e531c5a0a3483380732055078e030806300ae107c2088d831aea36046be8245087201dc3ac8d76836700e427581510d81062e06f84f70a02018400a809d022230146528cb9071e13740d982e9031631c20d9c43900c2107c2218cb1082a328c1d08cb5018a052c24c84070c8204ca0c5c061002a037c04e80eb0a0213dc65c838f087232942758111007e05440c58cbb002a01840318ca9013a14e421c81b3194e1ebc2b28cac8367005403080631952027429c843901d6015c11f8cad19320a348f0847f08f2029411682bf03c615f4329860503660dcc177418b80c2018c6548057048a32b4146861f20ca020c1218ca681bf018400a8389196e03ac04e838301be044200bc18b0152018402b80170886025c651841902d2031465a8ca5074a05fc331418b80c2009403a80711956062c63840dfa3d213ac030848f0a5a329c06f82451959037e03080631952076c0228431051a431435e80df00ae1af411483db0ec61ce42f7832901ba19621c4c09d002a0e0c03080eb022200e41f983f51cf204a471f848f0a5a391482486090c161a84832882b1afe10643538e74870b091472a438380c221f41f783f31cd109ce26084768447114423341fd8d961bac27941b58c0e17620c5c27904b1056e32f822681cf197c11440e1851a185a06fc3d50451005608880c301d60274031812903fa062c13980e7002a01c4040803f01be038425e8473096e14b43bf84c523fe)) (q (ReplayFast.packedGroup 6 0x31dc19787c09bc320dc7d687131f5e005405784e71c0e37844274e07906e00544278fad0e263ebc00a806300c2420c1a783050fc1378603184d31bc2420a6efc7c50d5720dc6ef86aa9bc3378478c424b83ea092a702c2bd23a5380e00a87e09c031a346fc4dff825e426a6fec0e31fd937ee25c8fd89bf30adc19d4df5802a20ca6f1c44f090d378603082eb1cb9377e00a883309a6213a6eed08f2031376e071846e906f005441b4dd9856e17fa6ebc4b50bad375615e835105d9374604a8cf481f30d2407c4ce186823382676c4b919d9373e02d90468e070fe401e8068800f001c1f981eb0e060044001918490870d1c4214dcd81c6421a6e5c3470bad372689985ba996332c46a34d1f899a3fda678c54f19e20d2410a8d1f0a62163c09382e299e333c46e1c34b012a08443a94dbd80f201fc2154db580f601fc2574db3861208d41874db1822e0c2a6c8c5890b16035a685c3c90a5d32661e68c9899e336c42a782050a1e14bc29883cd03ea350c20c84111a16364418e8cf09a1701fc6a58d0b0162070c15980be9b6313146d6c5970ff1369e1089126878f14441e3852e9b4b0d140e690369b471e6c1824d9d8b1e161c1844d99845e07ca6cbc129049918f631e860a99cb167c6724d95824e093a6c8c5c70f8a005441587e09b1f0dac0cb819d02ed344663a8d1117bd36361ae89e699d703b4311437d86fa33aa6c1ca3104462912373c3570dce42026c0ceff1b82098c79e4d7f87b62f626bec43b1f3d35ee111899a9af309741ba4d778aea17726bac25d21b9352e03f8d4a92e30d741ab89709ae70d5c19d4d5386a227da676c13b19d9354627384ac9a9b014c2974d4b875600d233dc67b059d352605584e899cb0df46724137826e05d40ca80d69a8f0d5c1bb4d438a1e15640f38d1c99ab29ec2668a7c986b335461a8ba68e5321e439491609a8304e42554d3f86ae299269dcb3506ae2bba69cc0ab06d534de7cc91e71f3934961f883fd1a45347e298858f05b9347612c85589a37088c4e64d1985860b1401a4d15858e3452678c06319e1345e4ec89d30992272a68ac2c9006932ae2cf8caa8bbf17642ef85a7162a0d5c5ae41b58b3e06d2689c05d1c5534361858d0d060d34462698bc497331ad45cc4d0f86ae177484a833c9a1b06841b541b789c2139c09c81b702e9342e09b80ed036e05c2684c45309b64022681c5db1a061762683c4bf22a13416263818a9a071cf41ab8a6d099a29aa680caf1210228da67fc0950f1503e607c82e499fb0d5c27e833c94d30d5c1ae8a6897470d5c19c4b999732136c5d14cfb958e0d8453b473b897204e425746878d0e1cb2066c0cd019e164a0e1c1c30e7533de0bb812502f133d6262842a8e6742041ab873299e7472c8464cf180c202bc1b5830499df02240bb4ced88c212aa675c5a117ad339e22984a099cb169c5ea4ce393c207e452e4ce1864640da66fc1a9098e46da66eccc705b9336e228844f167133662d484db08a6460c2ec462d898e18b266ac45108a62e7a669c55b13a133462ad8966999f136c4e14ccd878611da665c6cb194d33262f5907a8fd3420c3f4872c998f080c1098034998b0cbc81b4cc3899a326c8458ff68c2b1a8430a4cc18daa1c4a65fc5a908a6136c8c185dc81c302440704cbd856a16c437d4cbb825a05d2453c8a70bb932e626690c2996f0f5c65acff110f132162668c8499670efc1114cb1a2de0b42657c065016132b626484f087670ecc1f24cab9f6616f2654c5a32235329e3958c058b523012652c3350b91328e2d38b74994315447ed4c9f8e361bf429f4c9d9fa616f264dc451236532662a782170a69325e22484289927167c2d285a11585324607d84768c6318c43764c8d991629342648a429917134c2668a389913065c0ba4763a11a1d8a643c07b00f205e23c9c4c90f263e82642c4d31671320e26d8ce89903134c0c54c7f825a128263ec6d70dbd0126024809698f713347fe4c798a26215a3f9c4cd0fe531de1ae908298eb136c2668bcc98e7130404883cb085919660d6865898e3136c5e446f18de214f2102c513040a14c2623c1ad10dd180630085ba986f3f4c846482786ba209a445c297111530d62278bc498670efc2334c1f80a60f3a059c0b3012d301e8e0846e980b134c2ec48bf87b6151c45f4b978772215a45fc5bd0e361bf429e48b7856a16bc2ff48b58a6a14c41e6914e91572cc42ad8996914b153c2b746a78dde1b6436885a90d4d228e2d484d307ae1cac396872f0d961b5c37786a7889e134c3534469889e11a47f6489f83f220ae4158faa91370ad483c48878bc6221a44bc3bf08dd224e2238504911706a41bd4889856602c2443c5b30aa6220618f85c890fb07e443cc2b5059d18b60d4862c90b70ad442d4875852e0a02435c5432391219607186bfa3761afa42ec5a316851ac607191bb0d61216e0fa82ce90af153c297446da00211b2429c2a70add20ae15a908490531d2489688049043038c8a54817a10e0b4415a8a6e8c370d0c30d480f825e2492358c6b10b791fce2698bc0820713041e581028fd3167c88c47dd8686195a3e8c351230d1f3600a884e8f8b005442347c1802a205a3dec1ad0f730d748c347af825e448a3cdc19d06d51e4e36e91528f1f04b4891477f812a0d2c39a85be8ec7472452f475da142) (ReplayFast.packedGroup 6 0xcc1f24ea783020a4487e876905ce3a966b18ea19aca3a7e1c083689d3710cc7e04e97829204fa748c183051e1ada746c431085e3a2e6b483b11ad53a1e27b84e69d0b410c8ba4e83a30231bc70f8e8187e631ba73ec3b31ad10bd617a8d629bdf01d46f74e7ba2e2355a73cc55f1ae106261d88d68828f05f473c8d65031206346ab8d55094e051a73cc17d18460dfc1b54e779cde355273ac2351ac539ce11e8d629cdf048c6b14e6da2b237e2044c34b011205ea735c2b304a118de31b8b589ccf2cc41ab8aec962f25c4733855b1cd12a065408b1706a22b0a734cabf16b60d445894e678ab629fe7338a7f06c22b3a733c35d06ae29ba538ca8106ba29c24b8c97112e626141b089a492e325c44c183511325399604182509cc73eac55f4acd94fa0d845664e61966a246c0718a1a9a8312e46a04e5f888215b436147578eae0a1a719c04d1c65397672383f107fa306272dc3ab079d004600883de9cab11447fc849a9af7156c1df8d7a99ef0d5c1ae8a6c8ed71dac67b84f71ca934fe1ae8d3e9cb32a745788351166d395e57e8aa906a22d0a72ac58909c2364e273819f1c2d33de2498cf71fae1382651c5a9194533de2f1856f0d56364c67b819f111121de43b82229c9f156c4ba4cf79aa212dc2f18cf71aa1332e2278ccb08cd29c61ab8a709b27006401687891cae0f3a6a8c49309c1353e2ab842899ef10342578589194932c600e885180660f3a400cd4f07ea3e5a355c4930d5500863c480208f3f21441ab8800804300843cf883f0a8e22a2457cfab1fca3e923bece090ef9211626083c91b791d5e00c802b0ead1e7e01085490a8621123bbcd9307ad1d5e153821e8e8701fc03c842888f3163471a432b815a01fc03d8d508043008419583130582210c4438756865700841958329004200ac1188541049a08541068694865715041958478804300843a182a71caa393c45747438f12008434ac7430f3d152e01b854b00d21a543094021910e1504010833523561d9c05680a700f200a400c807b0b92124c24885cd0b9e33dc0eb877686370adc65840218636008272bc0ad237a12342714de78cf221e26c4cd891bcd395603c807d23a112c603f807b0b1212c425984ae9c9f393c45c4e53829a06c2728c34322411dae19a876a9c9f151442544798ece1daa07cc20d01f1089626083c9044a456a168c03108be0aee889847909510826289820922b5036e15d80db05a1391e6108e4718d939361f98c3e804346e40104e4b83a61252723c3f318d11cfe37a873f0af2149a722c4a71f8d07860ed81e1059d08ae0ed822a8ce3169433888789c87149c2bc82ce9c83090c6094e3f8a1222da71ec1d3198938ee07189289c7316946e44e37929e038c5d74e3580fa01fc2ac4e338b2e166482c4e318982195a717cf1b1cbe0bac7ae487586a23e941ba825310e90ed62cc834b076938b615b90da8367444c0d984a8910316cc440430d86e60a3c1864dd78b32375a715c4cd19d138a62d184c91fa9389e7e7844f1fc138961b082bd067137c618990f89bdb111c31a4ad19eb214e47874a8196be2b441b08a809bd73e941a8868a9b273f7c4374d879b0e053c0a58d929b0f361c0a88e809bcf379c6b44de59bca05346f54de79bda05346f34de99be235c40a68de89c4705440a78e849c3f00ec0344e1d818e04ca491c1ef04b1248618b91668d5b0af419d4479833e04fa1f0c07500e63612073c29101cd004e4958923099a2482006c6ad07c20034009872281cf11e40734e1b86860a8c1404e1986860cbc6644e17881a444a709c10105c90e3e1c78fce9c1b07141a28cc49c0f10bc2204db980a6087a48bc32b042a245c16e85cf21f614c248bc58f0a610ebe19483ae87cf346401a80ef05bd0ebe10a820507ce14c417083af00a203bc01a4907a352177241bc52f08223472382c7050a7911ee0de836507250c8e1a08e068223241c191894b122e044438a867905de07d410a8e128647245c08887150cf2156c469832311ce20dc0fa847a906f044438a855b11a60c8c473834305621a3441b861b050202341298db9062e23e47068361120d383686e89069b730d0c2f5840121c20e52191c343056217ac191820d19c20e5487c8761832e0dba23dd081120d044608885410aa642344a7411182220bbc4a582b108f6248c2a2894c88f742344a7833104a10bbe2a79126822338344a68111129e42342a3892282230ac42f5894d03ea234c1988553110e1e0c2b788f90b0e24dc177894b0a5e107c10e892307b604446dc825f1e6e3e8c12742ef8b4e14243b08341120e239c15b8361210219dc7d786830bfe178423d82ee9c2742044734e0d86860a8c706894b0ec2253c435894c8ec31d8441b83310bce0e541ce81970aa6443c2b746f18de21cb2706c2a3068608441408e0d129e4234708c541224d3836198855106363e8c1244e098622401a703c31121f1380e1a182ab0bd60e62700c0531a9506de2e785cd01f606da394c5ab0e51126624c8e889beb16ac7f18ff68c7b064c03d910e82d705ac87f40c5807203140a581330c7a01a21c3c435074a0f7a1bfc38706fe175a44dce010d31078e25a81e284971694125889a9be747148434de1a11e3eb26efc5a31be51f366fa8ddf1bc21f3418e8e028f9b377c6fa8de1106e3eb43898faf0f9a))) (q (q (ReplayFast.packedGroup 6 0x39bc6aa818d00b6008c0068d6d230202f46ac8d61206a0dcc6ab8e97035d044e7378d55031a31bc02c805b0d6e182405480a70046308c21d8239017e358c17982fb0226356c7418eae82270794742410f9cde35546b2818d0ed231ba050c1811ab1016e02d806d87d235a202dc05b0142043a02dc1131aba01b46b6814118de016c14681471cf1050629c8e78821f01b46b6805b022635741468c6f1cf214e42fc8d6b0aae357c64786bd0c1201ac0ff406d80b6044c6ae828d18de00341f98431070a14e46b8810f1abe01f405880611aaa050439b806c821f044c6ae8c6f00b60a3421883f3070a14e46b881991aca06840a08d5521d201ec0874141804600346118187031e06046ab8d6f1ab201ec058855d03e2175c0af84a3028106860898d5d00ea10c463783f300b60a34036c05900d906660898d5d00ea10c463783f300b60a3402c806d031a39da089c063001a39cc6b880210161016e6b0805b0332044c010800d0a7232bc6b44113822601840318d551aba06843f882eb1d4906860898c6f00ca35a41fa80631aba0b9c0d08d5b047e358a0d0c22b00760c0a0a3c3f50709044e010800d0161029618e839280b71c646b840259ab231bc05080a300b6018c0128d5d1ac2358c0528d651d3e0b9c00740a58142018c02ec7691ab9016e02d802d00fe35ac21a83e51ad100960068063004a357202dc00d20ba003427340258e021c34173836f1ac9008e0d18d69014a355c0118439086a10c46b78d6b1ada13dc07540239cde355401280c1004600a400681a100ba02c402d91810225016e02e81a11cde355401280c100b6044e19b8d5880b7068c6b48e8118de016c357861320a9016e0d18d691d02044c6b78c6f1cde3554012805b03420174310838707be35ac1d08d67082e051a0d0ce6f1aaa044c6b782f900ba39bc6aa822d05ce06846b281a31ad2016c012905f20de0a6c1138d5d014a355c7378d5500b600940178def0e46357c0ed825922e2356c8c7825b06e240b46b0429b87b64154637422d9cde355401280c100ba373a0d0c1a31ad239bc6aa82271aba016c01282eb00ba417c8378661045a0f6c0d08c6e845b0094113822d1ab9089e6378e6f1aaa089c0898d6f004a030401782a905360be60c084431ab10aa60d18d6907e6044c6b780a51aae003403b80011ad601a4253861309c61b1c222429b9b9e0b9c1184227822635bc0528d57034635a47378d5500b600940118029001a35b48888d59030213dc2718497094e35ac03b83a50c3e1ae420341ff8822359a089c05d1cde3554012818f034635a424080c10d51029608980a51aba39bc6aa818700e6068c6b480250182008c014800d016202f46b684311ac6373c17382eb1d41044e7378d55014a357408982eb1aca0b9c006836e822735840528d5d034635a47378d55004600a40068113086202c48c08c6f0e023562089cd6103fe35947378d55030e01cc0d18d69004a03040118029001a044c2408d6f1c3e196a0ffc0a51aba07fc0d18d691cde35540118029001a10c4058918118de1c346ac40a580e639bc6aa8187004a016c0968227014a07ac060802f04620b9c0864227834635a47378023005200bc00684391ade08c405882c901ae11846a441ff9cde35540398187018200946e741a380620f920d0c069000a089a0ccc2391ab904d61758226821f355c0bf81211ab1009601780250462009411c8d61051e3ac2012cd5d051a35840068029052a359401180b10522357c017825905520daa006c0251ad200341f283b10752109a02ec07500ee043c6af4025801a35b409a8d55032a35640cd8d5700e605f40128d5d00ba06846b28295034635bc63783f31d3504d60068d6d086200946ae817d026a12046b781a5033e35946ab917b052a0bac0398dce826b00346b681351ab210c40038c6e826b00346b68431004a35740c98199032e355c6b78d6509021c3a006cc6f1cf20a6c0128d5d02fa04d46b4853907ea003414a8d6503fe40f482a4135876235ac09a8d6f05f201ac17e42f9804a357402e817d0c12466414685651ac10a6e09a8d6f087210dc7454135804a35740be81a3034a35543b48d64821f155c6b540259d56358c0128d65051e31bc74386110cea3ab46b7906f00b20be411a8d5b1d6618ec31786731ab204d4753829a804b3acc31782f902fa06840ce8d5522f6043c0128230826b05f40ca8193032e3aa46aa8d5722f635941ac8351021e01cc09a84d920bd07fe0be81a1033a06946aa917b03fe35ba759c60918de3a1e7598d71046e3a1a759c06b20aa359c1fa8eaf843a35a217cce7505f2356a754c19503263aa217ccc6f00760b9c85c86090c5e3acc6b182f91aaa40c47574eb383420674754cea91aa93ac617a8d649d5b06940cc8eac9d5f355c0c98ead8ce63562755c2391ac13aa681a8d569d4f0974746cfa31abd19ce6378d650472358433286731cea41bc743d0491ab508e611c8d6285fb08746b3402583da357c0f28d5b006600ac01283e51ad212046b7865b034a0bf470fc4431d0e02fa08dc1a102350e261fa853907111c661228d62860740ec03442fd817a35b47468c6f017235647538d5d00ea308c70f8d691d5208c438c82931aca0bf418183b29c3f02e46ac8c6f017a35b405583f3000e120470f8d6f0c261b1c22284e69d53) (ReplayFast.packedGroup 6 0x115c0fb81fb0bee359c31f86691bf24374099809f04a917161e485c49ad304b444d4d6792160d5c4ae4d6588a613248634d638592188a6b0c51703e5357e8df91c69abb04bc64849f984a60cf246fca1311be04bc4fc4d5b8aa61daa2fec19f0285010602090510bf9356669f8ae49aaf388c6cd814b1b1535561ab8d4088fb152423e8c3294ff133453f489b91360dda0efc29103be09526a9c079050535061bb90912119344e018801f0211279e67482d491df279c47780e314cd33a6505890d01c62bc2666c05320e523fe47f8c8f991e24741b088f09983405c8e34cbb9aa6282a4f4c9f920ea27a2657c3571aee35ca648c3510d59323e1ab835111f931be0d68d46986f0efc0544c23949e23a40d68a1687af111c2b7430786a20af418383d69133038c44c4bdd95da37f44844295854e091a149c29505263c1a2f7c1f50bdd17162a785c496df052c6a342d3a37e0b4a53fc357203d245e28783a8913306b418d4893976e217e432895690a329fc734411b86ae37e2069c0d302351fc61b090828f9f0d847fb47698b46114c26485b91982121a3a9cd1117d903c607880ff00691cde0bf8e52818b05fc06242d188120b421d9c581076508b62f5822c8e47130466640f9865203e238cc03700d111ee18c847a86fb16dc1be470f896a44ea1f0c07107c11c362a889168bbf33a42ef47018b4622fa00bc5a1002d0df62cf837c8d7b2dbc5c184d316f51aa6732824e837b06f41c94675a3f23da21d9c5870b1e0eca339cd4721223ffa330c1170255193622787348c67134c2fa462186ae22f230fc587194918462698c7711323ff21d7c3af035d12262268489017118361a5914c853b0d1414e45f9835a1dda2b8c43b23d5159e2d48357212e3f7c2ee44e388a2471c24e84df81b232ea26cc3b1084912960e391b683db16640f644a38bd212f4449446f8a12151429e4445868617ac890441780a6214410f43df879e01347e443af8686332481b80bb8176464a1d4c54f0acd0e66110829704910e2615b82d281cf077c0734387825e1ab21c2c14b238d0abe0e782ae831b0d3c0c64381857a1c1a1bfc43108810d664bc888713910c562b885da861300942c68e16860f37d439587310cf21a3434f90871a8e428c6b94303a3963ffa17ec35721050bee3368558855f0abc1ce40078862001a0d8c18103610be622c840d036611da17bc43d09aa30da011c50f004a122c239804b04ee008a17ac5430b4241a2179c72b05e31a3436e901a85d700bc01988b5079d0afe02890e285530134871429d863246b214dc35106c22ca2136c43722fd075e8088386814f029c05681d6847317a41a3832503a6217a116c3431bad08ae5348a78845334445fc422789be35020ffc03304b107c62f48fb683db17a43e741e5841e1d4a0edc8791fe21cf20d7c5eb055615ba0d1c3cb04e506861a0916a809f0d04191804f1c110666160831501fa0b820c6c253067106261a5817482e716842cf8bea828f0d1c1068df082830a0c14485d51a9d04d603f9190800b00146db8d9f04ba36ba089cbc309a62f72087c5d5072d02e62c48591061102de2a783ae8153038c80b846e814712dc04c40a184da05cc16740998b36372a036c349225d01762618c9080b7156c4ec4025881a1562011c097016e3f5a007c0b7012d00362c78587060d00261a28398800b001479a82631ded0016133825f1de5000e1a08e08800300046ae823900063582000cd6300020a546b2828d1ac23a7c000828d1ac209146b88c6f000a356c82486090d7a0a546b280a318460b9c17b82f1071239f2002c001051a08fc6b0400380020a3c6b2828b1abe0a346ae82f51f450006000806d1cde355402d8431087235b48c080251add00067378d55000202840008e6f1aaa063c2218d6e800301740028d5d000239bc6aa8c6f00b24104001803b1b9e356c1738082800339bc6aa805b18de008c0068c2300ea01dc0398099000200246af8d6b1aae42e40f691970c1209647da862f094a0434044837f219d00160078d6101720dc43068c6f217202a4000800481730174006836a8153016c7378d55030235648c08c6f0e0602a2002c00f1ac239bc6aa8c6f00b21adc82f90411a261824330800520aa08a41ed806c801f01747378d5500b631bc05c8d590302003c6b182e70702043c0398e7a821f39bc6aa805b017235640c080bd1ada31bc02c86b72082182401e80a9a0aa359c1f98eae80bb39bc6aa8c6f1aca063402e8eab18de39bc6aa8d65031a01740548c6f021e00ec0418d5a821f39bc6aa8d65031a31bc02c90411aca39bc6aa80010016043c6ad81130c121af409a8e751ab9044e85c8c6e821f01dc6b58e6f1aaa359402d810f1ab2044c6ae82eb057e1af43048e830311044e05480751d19043e63780731aae0004011800d1d2e019a054ce6f1aaa35940c6805b015231bc01182e7021e3574089807500ee00246af8d6b03da05046b38e01028e356a0afc4fb1c89051e086903d20910506089800900020b9c7378d55031a016c63781411ac202f46b683f9234601a20a0c11300e6355c03a8d5f00120b9c7378d5500b631bc011800d028246046ac83731d2e424a0a0c1410c2219d414e825b1f7105063818c6e82270b9c7378d55031a31bc02c86b720be182432686330282044c3818d668283)) (q (ReplayFast.packedGroup 6 0x37f4515915f17061d36228874c86df074c1b747b98c0603e45498a8d0f721f846b68a928fc303e43018a93151a1ee425d8599151a156c8e189748f7323cc53285eb150a20c47ff87b90e2a156c33c89751b9a1f82418c8f3150a29942f58fff0e2a156c33c89751b9a12f404c89ea8c0703e414d88311b3e180c2478fff203e2b1438a87130e3e1a340f1869f0d5a004c0978b1f18de2dea301c48f0c05367e5498a6511e629d433981ad091e2a2a418c0f910612b1656289010f7a2b72301c92b1652180c5c548319b3e0a6c6558ae5171e2db44188b789b3f0a6c5498a6511e629d480f8673098e06a40d684a31515362e1b08fff0e2a1a345108303113e43740fa8175135535b654687b9045a393a3dcca8b1ffe1c4c7d78e2b151105d61298e1a81f3383407c40098562002207cc29b1b1603e40ba87b91ada11e45908fff08fe1c4c26681e3163d2dc635e84cd09b62dc26b6c48f01f11ee614d8d8b01f205d43dc8add0fd22b623dccac5203e131c3dc87d18352128a0bacae5171e2ca42618fab0fa21c540d4868d0d5a03ec096817503120d244da889f145503e66c5829b1b3e03e423c8b210fd22c7207cc0f90536362c6cf81c71b3211fa183c4c7060d03e614d8d8b1b3e2b7c56b8ac51ada03e44fd87b90d7e06a406c87e49b3f2b945c78b291f561f4438a81a90d1a156c35689b5025a0d2c6cdc095098a05da6c5c29b06d22a4c5468d8b038e156c4ba80df0fca049c6294d99898e128a6c5ca8b0fd22a1a0f1c3611f5e41ac7fb84c70d5a04b40f14d798976470a004c5ed039a00223f7c5ed0fdd35de83a8e251ab304b4129830896fb12f404c4775898a1dd2407c80f16f934fe1e783ab1f910a6e69f8a751a7e0a6c5624d3f9ab20d4469f8a929ae3473c25042e3865e3942013c101004d08662298e3e840f0d1c23b82e308ba116c10c8207006935be43c8fed03ea0364445c7e5111601926b3cd6714510a1e1a582869acf07e44d94c89833a32226a5c4c30b32402a00ac0151acd346600a904a98e300546384931802a24c228bc0150a2d03c600a80f08177005405d43af802a0eba444c01511110bee00a82fa816f005405b4135802a04d2175c01505d5345600a913099df00548274cdd802a4502663c015221d18f600a863c87cf00541f341c3802a070a64fc0151a9531fe00a8d1895a3005468a48cb802a331a45ac0151169196e00a865a8417005410540b1802a02c201ac015006922f600a8fa8909f232c43289648ddb32b437685a32231211e22785ad0a121c2a303cb8d16e60cb430348418b36402a41dc40d095920ce00a80950fca101431e81789063168c22782bd1062146c290870a9063168c22785b90e2a1b2c1c0851d1f9d1ff61ba8253052e21fa3f0c0a313d5186e0fa861a8f9b142415b83510b5e22dc37d86770d2e1a3c43c83750e4a0ce23e2c88715191f065c687b58ab626ca3becd6d15bd1dd61a580951ba205e42018c7e8caf0d142628656871701341c5474d870214741114287812a0a1a358c3df1fad19b600a866c8d5738ec5b545f1802a33721b7c32f072504fe25b840d22aa12b47de8461027d0ab601e91f08343005404a8065055a13143f285f102f10056355801480c30e841e0401580c20ac40d0801480c717ac2e24015802a0cbc0304015892a1f14030806306de0054418874d048e1dd40fa86b10f691dd603085ed06821fba1b7c5ed068a4182171c36f05c5138e26684e28d37113c38545c7896645421bcc4b522d90dbe2c8847680db083403640af86a235e47d2406180c20c74057424b86960a02057c061002a02bc19a8846815f018405780150fc20dbc2a7806306f2092a2b0c1f510550de603080150fc20dbc11f82ee86df005441d836f0b4a1f042dd87150d1a19c400a87fd06a23e94392860086df00542a18840815f0ca42e340658696451a030c06500c20de405781010ac21f141bc80d9002a181c41940af8b8e018403287c506f2036400a88331bbe1ff2030c0650f8a1f040d48015015e018c0308305069e00541bb869b0e2e16f42d08840815f1f8400a87d10ff90196032855323c901962a980af06da1f040328063002a1f84427835d06de2b444204669835a22f21f1c509193d0dbe03180611c5d0b160e48cee8343123c3e64027865e0d041f181a10efa401c1628027198e02bc1b78cc8804f0f8c2c8877d0eea0eac23b80270b9a0cbc15886688eeb0cbc3ba83e30b22163c2c5859912450abe19782ae8efb0d04080877c9247248c2ac4d6d8ab6261a1dec3c909820ef2646c941126e136c4a845f180f617c231fcc8d0c7e2912169cddb01c60b4a6b5c12f197d0dae056836a9acf3ea423b4c8f88a62cb2638c5931263118422f803491ff0f6c6c44775868e1dd23b6ca8b156e0f6c55046f991fe323c48646698baa0e6c1ce81cf232518fe52a84db147517fe6388bf28bef13342648b788a2f145428b80f08b8b166487644799f5611be7d8873c88af11e46da425580ea0a2c82f40b58bd212f4223856f085202d402bc42900ae109204fc34b12b20d2c48b8955127a027c498844f068e23ac48582b70b5a14242ff86c90c4e24a2099c2570a2e366204fc34b0b8a25541a388eb12160adc3b687710686246c49e825b125225642d6850907b611bc37c86790d1a1c1c167845308aa) (ReplayFast.packedGroup 6 0xfbc69542eb8792122a0f6d15b108a07b411241a186960682162c343058900ae01582ea878b111c7e142d1896e0b4217fc5110789034e17f80d288b7116c39140678076019a175c01d05d50be625b82f8854b0234152445d8b22117422d88cb05c103d62c88723058603d40d18c7e9083323c59545f1865231fc2f8477587721dd22f8c3e7005e17c241ec2bd067d081e1a182a3040d20e654d89f51067219447d47f3a38e40345e345218fe614820f2d08110f229ba047c34b011e079232eca711501044e08984cd0cb920c60438abf0a862b0a407c8df13d11fbe15886a88fc3131c68a439b8ab625c205dc39b0ade02ec1ce47cd81c6301a105c45d04151ee62608c968f6b349469383f51ed11dde2cf85da8ebb28dc4158a9c8eb320ac4b246fb926204f488946ad81c647121ebc5e907ad1aae2a480128cd3166c1a481f08c2f02d44bf4607869644e2301c08d085117fe0e1817a8a2712fc2f68fd883db144428980f483d70d340f64087810e15046d3808703d616dc67885410bd2165c1eb84bd0562449c8a88215069914d6501835714290f1e01a8cdd078b0f1429743bd8a6a0f1445a41eb8b6e021c0f58494875f13245fb4021880200842a081af835e02ec222430189a63ff20f5c0210a820f1c1e483bd0a5e144c07840e5889202c205acfff0e3e1a7c38a868d06ae0c0c6ba9096810f021c24783ae810f0ebc2f481eb06fa0c042a38b6716e602d425f8841089e151c41c883d05ce28947d687130daa1afc07280dd010e376456f40b583d60c042a38b67075e16dc2a080b50c0d0c0618081eb0bfe0ebc2a08bfd179e185c7d687131f5e180a30bcbb312a6185c52b80b5828e06642f480b48c07167c2f483d7088e0a5c2ec8cdf0eb917fe5ab8547164507ae2a1854916d207ac5ba40b587ae111c05a82b30816025c1e78fc2875f0ebc35583af0c0617fc2a38b8e8c071ab42ff8547075e19a41e98603144919a633486ac8c07180c56f46ad8bfe151c1d7830116451aae2ff8547170919a62ff8547075e1aac1ab89250cd22dca355c5ff0a8e0ebc56f46039ffe1c7c34f87150d1a0d5c18190970e4a43722ffc3af161e0ebc1808bfd17de2d5c1ab87e9179d17ee2ad89c6875f150c2a48b930a92150c5c38301164a2b841ab87e916e90e4e25985d686df0204142430180420c041b78365062e0e4c81b81d583aa02c21c9c2b10042150425d90d286df0c04158836e860317ac010854106321434013839306ca0ebc158856f0042150405d80b11cd6093c180822f025603fc10f45e1824a3382286c5b709290e4e158847b063200842a0850d198e0e4a29bc54717f914862ff8bda837306e41cb450d8bd6434c1ca41078156139a07ac10701e9142e273819f095d12ee22580b0855310941548428876b111c1ef8dec864f167c2668c9c860f156c4d2414581960512179c4db0f4507ae7d687150d9614847e740f581ea00d20c7c2c91b610436840916f212d021e22785a10a6e14342858087090e17ec0c781eb0219066610981988473134c0da4053888e019467f840500a6396a103c32f0fdd0416262883281f307d40ed40a380262e545c68a9115c601b4082892901f22e240518239036f0d8468f84cd025e0bca051c013172a2e345488ae300da041449480f917122dac0518a29172a0d845b5832716ed028e1b082bd040e2e042f582cb097617ac05140f9972a2e3457180f9125206dc11ccb81045a1ed20dbc361025e32fc5bb40f992522dac3da81b7170212cc1a185eb0bae160c07c8a2906c216ac6fe86771f5e41ac83a812d0956131c2f040f98bd603e20dbc2bd0b5604bc22890750d1e06dc37d410580da004c5488ae3020a2e245ca8b8d047228a43da82ab172a0d8443f806504a607d471642398bd608e46a58b6a84730af41b08207170212e442042078b5613342288907036f14245c8410580da02a61a28e3c80db004c5488b95164e02a45c4806d125217e42698b7680db004c0548b89172a2c9c5718a91171a01b4514810516d6156c4d983b5040e2e0422c81b722a9081e1b08d1f099a1cac8ab8cb70d1a1c947d2410586c2156c4d984c50696025411c8b8117221f34226844f060e4552036c01301522e245ca8b2715c62e34548884b0c062dac26181050ab626cc10383cb078631fc036460386920d842ad89b3098a210404a823917021296206856319fd08e666184cd025a1d643bb40a9802608e451484a515c6123c4948b6b0d5602a466083b9170210346f644a58472004c5ca8ae306d22a445c683610ab626cc2528c5301bd12962238a290bd22c9c54881c7094a131c0938cb70fca359a11cc013171a17a407cc55b16fa26ca009c0f90c061ee43f08013047112ee2ad915f12c9004e7ff87150e261a3400984bb06c21ab40f1812f101e009c6c544bb9ffe1c7437787131f5e2b7c25d8add0ab6261c1168adb1a3e309c1a781a91c0512ee25d85990bd6156c7e5898680273ffc389890108fe123c0f1801284731f843dc883104712a165c287f116e508e607c86030f721f845428fff0e3a1bbc38a86dd0d9619e42f58adf15ae37f44fd855b130e08e456e915f15b60e1664d8385184d2a16480883186c232aa3f0c7b90c0603e45728b8f0fc216642f5855b136a13047e547e192562e3c2d285eb16da16f438a86790d96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231a207c459072f34148aa41c1a35e07046cc818a872706b46a041d589a624d20e0c1c103a90e2e38a871f0cf21a3434f811a86fb3f94435436b81c60b54292846c869300345134329877e34f2189c5b7116a152429b40ad803602b2082c34b02090c1628a88de85c3157c41b42ad80b20ab216dcc870bfd02b605686fa85af16a431941bd865e06f2161c5991af10b0631f87a285230a4459542bf823624ba148c71f0d3e1c543468679174228b4496811b15cd09d62298dd884672bc451b8ba90f5e24ca114c34506321af210ac3170889029615881d30149084e25c8dac8407346c4dd41f381c646ec24285b883db0ee46be41dda36243ba0e8c22b05360f6c32e41bf852207720ccc1bf03a202c20c7c5ed0725051e25984aa81fb2f6449e8afb036e2a9a077c0ef01fa00d2080c5a5057a46d2018c031154e16b456040318b5e16c45ea402b97e225540d68b58801b0034443802a801b00341e9802a801b00340158313028e00c410a82be806300c4006802b028e0b046f882ef0baa03bc07e81b301ea19b4019822f03e608341144031801a00ac189814701a645745b382030426066413a400d820200ac189915d0406084c018802b0626457410182130b1a07b40a382c1001a063c34a80f4831f188c08b8143032604aa08ccd7f1729044e31b8bfe801f04646d940019b0e3794000400d801a051c015400d96aa003c10982030056021c19480d307a60df41618101091e13048038477006216e438a871b0e261bd437e8faf0226063c07a800d1c69063e08b818f1b463642089c3b903ea0884119823721a610440898d1d0a0e149c29f8bfc858700ac00783290b6e0afe109820301a6066413a82db01de0e5c07a8d1d001b0dac0064275a00e17540d980f5022e063c6c883051a7206740584199846608dc1eb849481cf04f4311400f805637c42ea832922ba0364160902f010e034c2cd8199020203bc073837d036619b407a8a69045e07cc114843b01ca003c2238119163e0c1421585b9069e100c38a86cb04ea1c9c5cc8521112e17da13ac7f30f2508a62ab83cf222906ce01683cf1b7903d63368a690069039e22b866d01ce16240d9840f006a08bc1148305023203d2114c79b200a12aa106c447092903d6444824681cf31c41178d0c806346f422c8031006a123c56240c18b4616845e740b7992235647d2402b865200aa053ca6719ee2b32036c13b0cd900ae015806d235e02da036c20d014e00ac24985b501a60da40368347162e111c1a3859b01ea178406082c304260b5c58f40c18b360b6415f402b8452400c2c5802b05c2084c10180d3041a0d1c38680a7162e161c2a983690b3603d43b58767163e09d41188349004a29a42fb80351efa38547c18f1f1e7e3e2c0608047074214e40734349951a1594354402b841a0d241a38229014e154c2ea82db01fa39ac16f86a9012e00ac2b2842c85870b841618a708453029c24a40f587620f9406bc033084d029e248848f01a608340808b6700da175423b83cb08b60da41a383490b3608742da80a708ba03d417085930406232c2838b17158a155411481210716035c3dc852c845304ac08a82290d520acc0728056845315042af82288ea724e41ed89528453138416e82290ea6324c34488bf17a6156c4e540a7a356029c09544779b7a11da5b3c2150a76163c1704b55842a0bba58fcb1f21c511de22e8476963f0f3c2c38a68958b10348aa86fb09cd23fe37c829b045623fc32e4a8199ae2a047684a8d958a2a347bc83f71f012b167c28ac51f112b8628a8a6983fe237a533cb0d16aa0d4455c422b9cae08ac1b08a69159122d65c98b950a862e3a3a9c8b50ea520065338800822717642fb852102261514284852694cf0ff48f38d448f272ec45d087931751210e69a8f8907e63e1216ecd331f060fcc7c3420d85ba08341538843058608c412344278a2a34721f3c59b07250b9672c8cfb06ae0d7453342df8462093216ec2dd042608541018ae10b360e5c68e858f0b0e145416f82bf07ce01e421382310abe15946ca42dd85ca0b742c8858b0b1e03f42cd839712452b8608082df0b1e384c1098203072e34722c6c58d1c6a22f256bcc0117ea134c5ea4ac587d63dfa546c3f107da3dea540c3ef1da500c601884b5081e0aea538c231220a091a4f4d09917cd237e20585589177139c25548b582262fac2648bd68ea7044c5fb42299a2208a43a984c917b11af60e2839c817717ac05d45e18d7a17841f783f91f011af67bd8d2d07e63de22f8c031079d178669783eb1a61034e01380d2835f06bc2004325864a33e21cbc07f081617c21a0cefd04c63cea192cf1307e63c5a074c051079d034e35e85e1064a17ac1a082df0b1603a472583250682034c1cb41afa37206ba35ec3411c7a154c24a43b787d20eda2fbcb710d7a17dc5c540d385be034c095484b807200dc000484197a22f9426d8bfe8f6b1ed442546758cea21047738d26909734ac7ba83f31ed91bde37b86c8908347cc1f58d208eeb22ec7b9475785a22b4208dc11b16de421a3a6d08114d507b6422810103d90896365874c843707d41124209844a0f24104821b00291c8e8e3822301b21dd2142c07d00f21d5c142420b99b6210205bc0b7042a163c29d41ed879207b422d820b04e514d62028c9f19fd144629a8a548917) (ReplayFast.packedGroup 6 0x1cc48414349825e3362183cbb901c62562163c40519fe0ee4201867c8393023405f41b983720d141ce81c90161055e163838903ea0a24140808104a6055c89490dc858f19dc33f906b0c9243740ab825306dd07be67285dc82670b1c09941b9868a0d940dc41e9858e08bc0f481ef1ac10b7622785ad0e150a162d383db09a6389a13dc12d096e20ea119c3b1043a10aa100c27b0499043e2e6810e826708040994107a2aa009470b8107033e346210cc1191801072e0a5909a8367167c42e41018ac614d207fc5851f7d03b607682da803300640d940f7822e358c296812a80ab024c07f83cb00a903961e1840b076d01b603e8d52802705d403680950696096c26282910a320034153828500ca21fc0fa825306d2040422380e5002615242df87150abe1b74365868d0292070c16d817701b203ec09681390f2e0e1c07b833d226e32ea080c06d02ea0a9c43f855719fd01b628c86ab00da111c2db844902ea13140808457081a02c439d845909290406036829106d2111c2df8713001a0e4c27082190abe3e2a036c1750a3201b42f491af020215242a18d15098e06d441889e3113e0d220b4c1bb039605a2080c06d02ea0a4411985b90e261b547d787150d96123c27581490a322b84009842d0ab60e142aa83070202260a036c5190d5616dc28681750a320a4407d85b50b7e1c4c22d83e518e600341b4801300da13841c982dd043318fc2ad82191a2d01b62cc84c508ae103422c873b124601b445d439385220e6a1adc6790d1a0d6a0b4c16919de1e2a0c1cfc90ab2022c68c41279a5607746e040f7824e3b647ae8dc10306193c01b8d2a81c303dc0704219997208621c3ca03141627f42718a00870b2624659898c86b7421c26f8df885f7156c4c442919c1a05d2101c12f193507ae2f583430b6105d6006817483bf0ee429341c1825e127a0bac1c102e904062d285bb0e261a0c38a868d06a237547d281011c72077c3358653036105d60ba81eb05f6080c1c2835b070e0e4c0d684270b4a19c415a8e390b76147c1a887150e0e2c1434684530521109e0d68ab314e61bb4097822b11350e4e0ba86f911fa24342d286710c021c944574387969a2a0c48e8ad5025e32a4115872086b72ae40538951161a0d6c5f043858b3e42343898faf070a340c84687131f5e05d41c383931c562b2c3f88b388727423438a86dd19aa29ec53187271bfe08aa1c3c6f9122a347c478438582ea029c344435b825e1c82101c4830b761c7c34f87131f5e1c543468203070a0d6c5268a0b11da35744fb435b86b631bc6c68392870b291405389f311ce0e1c501435b8df2237468f88e485f707ac20684770b6e12540f5c48f03d50a461158afd070e24fa112c5090e0107ae64981ea8407203c50e41eb82ea17a422381eb027a16ec101871f0d3e1c4c36a8faf0e2a1b2c25e85190026089465982e50522114c17d8377035214142638c8320122eea17dcb331c7e29da112c5bb0e3e1a7c3898faf0e2a1a3433c817505f60d6c39e822517510d6e5598a6b023623da17dcb2d14f637f448a42038e263ebc38a86cb04060bec6598a2b13d61cf450642fb8e263ebc51b8a0f0e7a27b2101c7131f5e29344f8873d142504f68d784470bd212f420685b11fae10a4026808d04f20c2417d813d016107ae0ba823303d616ec38a871d0e3e19e4377869f0406156c4ec88db134a25bc4c187a10f4a19647fa80db0ee619c415a828f06b6011428f81f70e0e272c7fe845509a2198a101c20302ea08cc0f5855b070a05d42dd871d0dde1c4c7d784270e7a266c715899c884f25f4462897318f625ea1c2c45922aa131c4b88726840714fc0ba823303d616ec38f869f0e3a1bbc38a86dd0d96156c21383850406265c4dd8c471199080e427820306ba35ea101c3bf196635ec101839311a1109e28c84b7081a109c7eb8429009a0f3c22f8396884f05d41a68563084d08ce2cf85a50a8107ae119817503d515562c5855512e9162e2c5873d1336268468489988b1725ec4c08d0912f1155639e8994846708cc29fc55b0aaa25ba119d1af0316131c0ccc199094505d60ba81c18a9214640094175801a05d42cc853f0982183a0bac53f0b160d0c2f591b90b62070411985a502e908ce47e81f3153905d60e085bb0e2a05d4112c1f3044905d634686791a0208cc0fa8174844b243449988fd044a25222d8c4b7081a3fac2c184a92226067c058858d81ca180a2c5c53f068607042f5848313ee28dc2dd871514161a3415e8225149a3fac2c185811c2e00940968253067d14fe2c5853e8433275c4be89c3043227322c5c1c10a3215042ad86710a3e004c4f187011395155646d8865137d15062ad89828a7f07042ad896e8a6f111c216c40d0d61070600681c0870b23144be8977070a25ea0e0c42d038114566598a22885b0d0c70c87611989109e7f58583072d07062ad81c1211a1c4c7d787150b3e109c21685150ce20ad428f8707089a117429b8e2b08a6270a29bc9cd131a1fc44e0445d9c2e11748aa451592fa21944bb8e2b12f61216206847788b2364c387445d833e139a216d08d0e263ebc38a86cb12be25ac4b28e2b12d210b422684591866259a216d08d0e2a1a3470b812d20ea2582213c1c1211a1c4c7d787150d1a234c46b88c51186142445b8e2b089a234470b812d20ea)) (q (ReplayFast.packedGroup 6 0x440c328906f00d63c6c2b5825f1e11018601b90f480a3429c67c400787b2001c1e0811f1c92001c788805107420e8a028c05107d23c4a028ccf9000e3c4401e80690c121a84030805100223c646a88497096e108c1958f1501d6102474480ef00e6031c0ec82ac80c3021467c80071e2200f402880611a26047c724818101920f9478987e700d2063430484810c761a8478c84e71aa2067c24b8e891c3a108c0a68f15082a3682064ccf9000e3c4478b860f1e223c5c38186130d8e0dfc30a8f12810b0144042816d02de4532042c0071e2233e401e81491b42021430c906f0e321f9c1d88cf480a3018424a400780c21254003841100a203242a685e30b92162429540c980a2018408f8e4919f2125410e84831e25014610e8f13000e104478a83a5083e368420e8061023e392467c84950192014462280e9075a3c64240818d07ea3c6c2e185c10bae410c16c81090292058c1368e88875b018407483ad000e104424a852b9aa2139c0cf9112800f01840928ebf023e392467c8495043a3c4c78b83250862001c2408f190a5603a41d58d511e2a125c21186a1201d14ae24a85298a9a1daa241c54d1e323c6c24083f503190f660928ebe819f33e420f8da108223c5421a83a521de03361ec86088193018424180c91c92032c067821d1e26311424a8cf90c6e0334294852b049918de2e08f1b07ea06342408f191c2e13821d1cf130746181a319c11f1c91018623a8f1119f2118c03083c187d21f9a030c03d00d2182c351806107823c4c1cf83e484bf096c12f82671e0e463477746238242392212ac059030a10cc85382548c0f0ec478a40c5818a3a2205ec60719f2415405e8f1707d23c4c218860722f918561d88e071e29181e3038615043a3c4230ac0bd1e2e183e1fc8cf88c0f0c9405ec0bd0abe093a301c3510d1602da300c5971f7505e60bc82530f1d13f61a5908d1aaa0d5c38a871f03521a3434f8d9b06ea0a5c09689f910fd12ee0068a3288bf021c393413b8276118470b43cd83ea384212bc0230a1e009412b9169079a24c21f1c45101c61bfa18dc54f21e504360868b14860f0c1c06c90870cee19e483586990ffa4372183c4c5012a0d2c3f28179035235a2086cc01021a0f8a130c459057507be266812f05e1043622f8b5d021a07bc84087330cf21a64130830717e907be16581ef0636338c27e431b88be2d741ab831b21ba1a3434c826109762fd218dc1f5063507be16581ee821b117c5ae835706ea043434c81f50d1a437418dc25304ca2784165828703dd098622f8b5d212e31bc4ac82610e6609a418d44fd99e22fea130c45f16ba425c130831b93c20d2c27e41ef88be2d741ab8a5d12b216d439881ef210e0c6c33b8679035a41ac34c8bf521ba425c183c261097627820f7c30703de123c56b45ef86ae025427e86990cf21a3484387391bf113f66a3909703520a5c6cd8065025a17ba25dc5e9097612fc30380e08977123c5dc8959001a297458a80e31b9a19fc368900d17a9117e58a8e0d09762fa422f8ac112b204bc60085ab06c213f483a453783ea0bba289c5970a2513a643b8d1e88bf117c0e28319068a40da22fc00d162a297422f834309762fa42f585c517720c1c66044bb88be22e40f5445f86ca46221f1c00d14b909b601b826d0c2a021211ac5a107c621aa110c00d044208d452d831d002508d611a823d224d0886006823504423844043845f0026295a22fc00d1c22150c2a38a24844300341978235047a0c74893859f0b761c4c34182210026285c4fa8dd51409112e24b84e086cb245c1ce40a5a35e074c10380a506ca17b418b844b0562117c25d848f0a0a13a445280d70a6d112e05283650562074c18b845f0bda18042258cee8c0314142ffc40d09d10e660fa83988be309a41bd45d59aea1802176c5ab05da1a1c7fb436b8d9619e41b5418d8baa17c458e818d16e617ac2ff82b10a9e2294170c20505c117fe0c6891716e517c65bc8ad919460adc1ab86e70bb607d439587310d1a1a7c2da8ba3212e247c129829704ba092c4d4418d96f2328c56c818d0be207e437345f193522dd45bc8ad9031a17845bb8887150e076c39e81f50e561cc4346869f0b6a21d41a5891e8bc30d5c2a18688831b2b6415b851916f2328c5ba8b1d0bc22ddc05185430b7633cc2ad871503ea26a418b868d068633240c68e1a8bc3156c4d481af8662154c0d745d5801a287a2dac69f0d021a4c08d458b9456420457245858cf21b7416790810af62b7456d888515c915762dd908d0b422e4a2aac84b00d114862ae85d689c7138c2908bd28a83079c006821e8a7f1cc417e4535865e469a296c7131f5e38aa21cc42f2165004631786a5090210e400882a089c714844f444df87fa0fc46974483803617c205cc0b1217e065c05c44778eea34a222fc5cd2349115e017801b043d10b60438688884f0d3c22244058cc200d21e3c5d504fe10aa0eac4cd03a90ef625b87dc8097025c00d804b07790ede46888cf09b6236a1d9c54f040a32641e342bb896e103415d439d8a9e0e6e10282b10bd60b8445243898a9e0e22101c0e32292080a170c50f05c10e4e4008d3687130f2487942178a1e0f2426082eb18f2085c45e801501ca03c21c3c3b3043a14ba1c2c95714b6038c5db40e18696123c0e38095088e038469f83c486df) (ReplayFast.packedGroup 6 0x293a034c3b914aa167c1e4801100d2408c6c14069881a28ec6a18068830b16dc6784181810e1f1c3b187150d96156c4b585eb068607ac2e28a450a2a00420a6c5eb029905be22c837908e60be40b08e16829b0c5c15881b88113022416280d9025a39b209ac13502de125209acb09030200344438a0314da21e433b814d0a9a178c65285890b0e04d20c0c1f505de05320bfc4c1041105be2488b0b029a2b740068a0302de29b42d28b090a8e16e438a867902f3216c177416f89222c2c043814d15ba2c242a78af5070e0f6c18e8f6c829b2b74583814d16162bd41128b0882bf0d3c344414d960e221c0a6414f9f9e00420a6c14f029a057a0b6c4910021057e05383690aa62b74584854502b30cd47ae414f80262c2a0a6c333029a1704801414d95ea12440088add06661e0c58485890b0e04d436486271f9e1b045834135961a2bd456e86d51a12041c57f41319842047663483ef18c5020e44080828213003451440ef9a9a14c2067c369031a08ac04240c98b4e16b45ec40c78bd2111c45282a7018e12f42cb838d0bd2111c2eb800d02d20d32063c597097a17a42eb84a3018e0034153854f05621dac678834c818f111c2f488a4818b2d845fc81ad12b902f600689ee810b210c26f8f8107ea34c203fc12f1ffa06b488e84cb099e0ddc1bd835304d6442a034ce111a7901861ab868880a33674110830e809324f41ed8928808f038c4a5403d88a21c8a016c4c5069602540bc8286803f00cc00f821e8023011c00885530079004601e8335002226ec01685c8808f178c01ec03d1756004448b89ba807b2ebc0098037975e00dc5978bb115d600ee1ab842c806f2bac5d780871762423438a803b0d1a19e400889bb056e42040fa8e1b04a60ce41a78214802300dc54c803d165e2eb40238baf05222eac2878010808f00f45978037007f0cc42a987ee807b00dc54c825b0ab62eac01e8baf0a9a44942f190f31a862ec420885ab0ade0a5c01f403d8b6e00f201fca9915d60d441ba86030d2e3ebc6818bb0807b00dc5d78a990ab62eac2878011175900de5758887175e00dc01dc00d146100de04382b70ab62eac5d685a10b761c5433c8537059d00b60d785b3153200345188bb1165e1cf439587310cf21a3434f8aeb1ade0afa008c00d146214ec0fa86710a8e2d92003c3e900223afc0908f13007a3c540038df719f200e401681d719f23c4c19283f50abe3c6a016ce491e26004475f848108863c62008c02d1e2200dc10e8011064a014201bc01100763c5c276803d1e2a1b147e2402d802200ec78b84ed007a3c5401b8cf8802300440038df700923c44023803d1e2a00ec21b818500ee33e402c905f20de0f04034401199f201241e08049000e3c4401d81a9017a004478983e5005a02c401f812a8023001c6fb804700d218240088e4900c21594784403f807a3c540cd8499007d018605e828f05163c3c783807d21d100ee1f4803b00c20c92035c6651d2219ba030c03b07d21f9c024c03d1e2a0fa478983a5086a001c6fb841f1b421d3c209403b9e32001c6fb804919f200e4034860b20ca018420f803a80c33c5c1f48f13000e37dc67c803900d2184c363803d1e2a10d42204049807a3c541f48f13086a0e9478880610092182c0038df7008e01a467c4061807a13dc31a40498d7200f478a844b080d010e28584e0807b0ec40248da100863afc0038df702a200f4788804700c233e2024c04900863afc0428e8902fe01cc03584151e2e00f4788807f017a031c05881a5018a3c3a063c3eb0862017c30e408580d6106c622808502ca175c27c80ea810b01ac25385fc80d7105478b803d1e220fac21880431d7e3c6427680848087010c6d0841500d503162ab829280d73c5c024862300d600f47888cf90e06182431780bd054204d478c406b800e37dc061862280c31f9c87a4043807a010c1d887e68087001c01e8df700863a240a78cf91e22011c87a40438c7a0484724815f1e32001c6fb80c3007a3c4478b804300930ec4789404387d610c415084810c721abc875403d800e37dc20c8da107623c4c208803d02a2053c75f8e8919f20c942aa860902423924008815f1e3100fe0038df7032a066c0628ebe807b001c6fb803f19f243d478b8cf921ee01ac788403b8826368201bc703215210e2003c007007a00dc25e8232806f02f4003803719f2311402480431dde00ec0308f170a0213dc20a84dd1d7e3c6478a827d04f2061421b80771e123c1c14586e480c310ec00384bd007a136410e803c8087001c05e8037097a012401e8cf9188a418c13b827f00c243547848f0709ba3c642818f1708663afc02182551e220ff423a8ccd1e3500f600384eb1e2600f478b83250862021621f80510d89018627a84f921a900f6789803d019e3c4201ec00709ee3c6467c8f1307de00f40348609002218ca021c00709d61c0c85490b2806f00dc6d0800702da31140f840378292010c7888cf9006e0184035c21d064900de01b8e8902c6001c62284dc806f01ac75f8cf9006e001c0a484eb21ca1cda035c149000e05640dd81cd1d1201ac08e8e4880d7140467c805900e23c5c042806b086210bc3038f12810b33e401b90f080d7061c317863b0d6e40d4098835f05ce0d9c7874043800e047c7248043029213ac67c90f71e2e140475f81810362))) (q (q (ReplayFast.packedGroup 6 0x12cc04c87fb0f620e443488649225a123440d416782ce04f409a416780e601d489b86910c9200240b3813d02db00340c341678112059c09e875e82cf01cc038912d015605b40a2c493015503ae044800900e601d43a491370e9502ae0448771001220b4055889d223e190c835835f102502ae07588610b320024055888d0112171c006834d015604f444640eb81121dc400683670fa502ae044877100e601c405586e30c96123c430912d06e502ae039807719ce21ea044c08910260024044882d001a1f4c055879d00e601d41c8838d0c821a3406c81f50d32222a055c08900e601d400687d3102619040fa81f905de22b2044c009092602ac044831f00e601dc0388dbb039a3a72055c08900e601dc03883690156051440a87db06ba03aa0a2c08901560da42ca807300ee01c40a287f706a23a8c6e2816502ce44aa0a2c08901560da4039807700e20d5c075cea3039a3712055c0730ff620bc41187df20ea1a4c39887f1103902260398089098e063c44380ab0ff61f7c83a90950f9d02ae04484c7031e221c1b480eb00e605143ed835d015505160398075028a343a0c7c08901d6221c40a882f06d21fdc1a8807301570cd474c4089831e07340c7855704de01c403a80ab011236aa055c36f01560b0a1b7c35d06c21fea161c7df06ae1f6a137c1cd04dd0226038807501120da2137c815105e01c403a879b1b560d4404487f6839b059c0b2914c831f155c03980751d2a178c1f0859500e601d40b58e7f031e13b420a8e92831f01cc03a8823114204d467e81458b4e0552055c07100ea02261908da8804f1a4c1b7402399221ea2004c023092600243ce80230ab6031c456400980460d0c1618861004e1a4440983430012008c2f6807300e201d41c8833d067e1f4c1a782bd0b361fd40c7831121f2000c0a2839520c609bc6c2402780121dc401185ed00e601dc03886490dc244b481987d307ce2232004c027004600343e98009069e12fc0e6834500de204c1c6808901b2322405840278f3a008c28983a280130024011c02301560e1c409807700e6008c0558387111a009c43090330dc61a4c1afc39106e5009e0558023070e223403b80271f4221ea013c02301560e1c01387d30dc61a4c1af43a38ab622b21c3c00d070d0e86404838da2b20e421c3c3870f86124442c883510ce223c3538691072220221c3c49106fe1b8c349838707220e321c3c37f0dbe1b5c3df87b7070e1eea1c6c37f0dbe1b5c40288070ffe0e1e26491f702a90dfe039807720663e8442a40ab80462274441886d08a601cc03b800d094206943718693072204d2011c02301561dac8aa85891fb502ae0d785e70b2a37ec25b840d0abe015c05584e7027d084e287918d0049008e01188ad0ab607ac3ce40238046084c3b8402380460dce00687d2804722741b9879d029223042ad88ad004621ec42483b907920554142886086e70d9c116886086cf01cc038912d0c8641ac1afc39110250ce62a483288667447c3a242d985b20602198c1d914510cb6043865486573d1c7ac83731da50b2664684d305910c960068a3e8637256c0718bba861f27d407188fa85f32f4c57b835716790b668438134859313244a442c588b20de420c84ae857f178c2a98852855b420409a42a19bf2052c84341cb839632b214fcc2f08cd095e6e18256852711b406c81a103ea390a143c0870b7509f604385be84ef16947ee871710f20f342dd426d8aa60a9c1eb425f881a010c8aa42559abe3fb2073c46101cd07ae8dc81ea84430b24675421f8a9e4072064c5a1019105fe422817e8063324c01840ad805e02b2029cdc300a50826483872b0a3a44d20ecc1bb0176031c2a7888719e2449c1b281f50422350c201818d03ae021c2ae8715081a16120ebcb89172a2b8c494862b164d06ee05d8a930a9e06ec4798a65018e2a2c89390f303ea08446a190810cf21a642088c6f203a29d20ddc54f152633c4893865703ea29d454785a70dce299205dc0bb15bd06e6043908c829b108414440bb837205343e281d7029a165441f81bb16460d142a982b1066202ec8a141bb829a07645c782e703ae1cac39886790d1a1a7c0f28fa5212e07d405781ba83b32e3c2498a8483af05345c7892503ae2c8c2da8731171e124c5c282fd0319075e0a6803f910e00fa0a6c2cb171e2e3405180870e120534196848f031a32045c2414d814620fc0eb814d164506c62f58e1b04a643741a781b083af2e3c5c6859f0146021c2dd871f0d3e1c543468cf303ea0d5c38890970baa06ee1298297049626ba0dcc00d144906c618b8e5083030694529818700d2245c7068a4f030205d20d2c187035e01a20cfc12f0269066e36586dd0079061e0c38a50832b19cc09a4187830e01a448b8a4f0a8a288a0c3ca1514aa061c52987630e263ebc0ca873d13e506560c38a5314aa14442164187910e12440088a1514aa27cc51180690e7a1cac48b86cb149e189c51d414f898e47da034c06914a6154c0c390f30772143c5118a5100d2294c52a85a70bc6053c0cd829f2006162451d83db092200440ca8e26833743cc208856e829f066c50a806914a6295444389f3030e1cf439686d70e561b2c87983b90ed6288c5288a3b1a122914387814e83370e6c0c34195820e18fa0c3ca4f0ab625aa034c96b030e01a418d41878ab6) (ReplayFast.packedGroup 6 0x2861b082bd0b56113c26982092105009e01390dc813731f46ff4099877e0a1454f40898d5a37f203ac075174901de43c874c80eb21944a140738ab6291a038cb8300df01c45f6806f17ce2f1c19a800d149a1244443900317522acc2c3844f10ae14ec1dc81f5053d01c603989d300e22faa039c00d149a16dc448855b17ce33c44a48865042e2ea2038c917178e08945f3406f80de2ea42488bed178e08945f5406f80e207d4037800d0aa629340fc89d3054e0cd4128407180e201be0378bec80e300344438a4d156621e45c1867f0da2189c5e3406f88c616dc038800d00dd01c6009808700e22f842ad89d30b7e0d2c04a87150e6a1bd433c86cb0ae615ec0398a4d05261494834407387a6004a038c4630ab6274c153805280df2ea44a48a4d01c61afc5f6402d81b200b2027c19b058e1bac89f402389aa062a005c1ab09ae13c2004ccf111d9000e00480230e2a09f4027881501d601d4001806f1f4a1a3c7ee80091bd6008c38a85a50d0a3754005809b00e221ac43e8fcc80e301d4004800300de3e943478277116101be0118715001216fc00687a900ea01cc32081f51c2201ba027c0091022008e006868d000601cc038804f00461eaa027c071009e1a3400483911f561f6a038c04f0d1a002414385a30f7e0e44403404f81321a341658391009e1e042ad816102f1013e165804f0d1a01c40fa807705d605e203bc68d0722002440387ff044a0552038c68d0722002416584630dba19e437a807300ee0b54167887901b215e42bd87db028a021c0bc8527077205bc250880880df002400987ec809f1a340bf87131f5e0224037804f00e200340b3407183ea01c404cc00d014101c6206868d0cf21bd400482cb059e02640bc80130af2374404381de809f1b74038810f001a013a087c2cb02cd01c6346800900ee01c4206800d02f2028404c8013012a01940438dd3048a36ea050c68d000601cc03a87ab226e1f5a037c08900ee01cc36e90330c8a01c46e1806f021e44b43ad406f9b860024006806f04ae02643eb408981120bbc050800d00e6191400180090b6e01c40638cf102a6447c896818082a71a343a2839102a502860448645000600242db80c70022447c6788750811302242ad80a10d1a06e2044c68d000601cc03a8089116106e61c8878082ff0034137410f801a1f0a044d1371015000e0bf80890012043c14888b1011205fc08780090522000c84681550a8e02ea087c10f0012000c0dc817f1161043e0048003021d05fe1b28088821f21ac0aa400381121c54087817f001a1a340e6822d02f21a340048003052107363468179039a09be40283910f75073600482910d1a021c2f581cd1bf6160c1378391072e2052137c009072e1f5a0e6c00905221a34039807501321eac2ad833d0632109c3bc40998d1a19140398071072202620bfc715001a1a34004816702f20a442f5817e82f30e9c3e541678dba1a340398077009e05e41c8816682ff171434683430007156c00141798dba1a344028391009d043e2cb87150dba1914039807700e2043c2f580c7026a00343d581790686205424f88091bf6375c4144179801a1eac0b0c2ef02a71b7433c807300ee07d4167857b0942350c2068808821f003438a81610b2e031c00487150d1a0e440c085eb0e261b5436e864500e601dc03880750fae167c24f87c31bf61d140a9833d03520d3c18c810f0f7e134c244825e82c31a3433c807300ea00340b08391107a1ea20b0c00d02c21eaa0b3d0331011013e0398077009d05860bc87da828b05fc4024099a25a1d22027c7bb20661f0a001c51900e601c403a878107221de402783110646000c2a08da91d1e476c0b09028811302240068537104a026400440ab881a158c3c5409982aa0df40e6408981321c5400687b1001220ac04440998d1a00340e640898b7e021c3ef4009801a059c0048089013202860068778813302640048089028a1e4488f86471fba02ac050877b1bfa12443c34089828a0034044826f03020ccc32287d7194e1efa137c0ab066a051404c82c304de124480182b50ab600442c387cd172e2252161c0ab110e026488f82c30c8641ac1c887da8587026488f86490d3a191c7ee81ad0be221e2137c8870fd5063e2ad80ba8133022404c87470143221c0554099811200343a280090e8201cc03a809904d219043a44099811200243a0800d0e8a0ad4055807100ea02840fa81f9224a1d92004c0ab09220514006809901120024039807700e209bc3e187b10e8a06040c78451035a35c2137c26f028a026400482c301c620841d042c390b2004440d837f0db6447a137c099011201cc03b875b0ea240cc371869307221d220e6c7b107221fea04cc099102a02240e6800d0e8a0e443478fdd04de1d44161874710f21d540fa86cd089e32f47e785070a3e0ee4299876485870e4434786cd015602240398075064219043aa8fcf0a4a1e643b2426f892202aa0e6c0ab09220264039807110c607343488649225a03aa0e6c099072203aa0c7c00d0f7503ae00687d68133026407580ab0b2a178c7f540eb81120d1c0b3818f0e9203ac3aa86930a7d063e0398075223e190c325906b0de644dc180880682cf02ac044800900e601c43a587b10ff60e443488649225a124440d409981560224004807300e2059c3a588230bca)) (q (ReplayFast.packedGroup 6 0x1562051c2a7057e05348a64083801e020c4da85a70922124c0c689a7135a113c03580bb0a12221c65389750702261a041c18f00d700a4007403d8b6a1cc2007c06b0146003c04180ff007a04240bb890e821301ac007808301fe00f4084827d0e2a00340aa8177821209f43898faf010e177c34484c70f3e06620aac0bb141a0dac087c48f00a500f6084827d0e3e0034087803d03022c842da8134807b0424043803c821f243c01d890081ff01ac084800f125602ec13e8715001a28ac1b58b6d01062ca438f869f0e3a1bbc043848f031a168c4268b8b035a3fd47fe865909e60644268828f02a9020e04180e1855646e418c847b0802073c0584083821201ac0c780a5010e26d44d6803d99020632007c10900d6063c05d80e1098a043c00c81770106003c01e84a502f500f6084827d0e2a1b74365803d01fe2db20bdc27d0e2a1b2c33c86f5010e00345108b6316f6033e35f80cf08ca0a4a07fc10904fa1c4c7d787150dba1b2c01e8e2b006d020e4da89950212021c030877c801f13141a5809501fe16c4153857f00ca363c0e1800f010505de084827d010e17ac7de81a7136a26b41cb852d1355043e3c684c5021e0d2c04a815381f60b6a087c0bb021226d44d8877d0bc22652070c18f0176123c0e385e904fa1c4c7d78087094603840c684c7136a269c2d185dd02a60d3c1ab829d132901ae0848519001a01ac173810f19e2076412d827d0e2a1b7447082ef018e06045158d4313f6100c20681c11441043e084806b04fa1c5433c8087001a245c17781f5021d01ae0bb800d0a3201ac29b8109122e1d620bbc109001a14640358cf1018e143c2a7853102ee07d44158109030228ac3de88e082ef0424006825b0a3201ac0bb839b141905de28785610a610426571817702f626cc0848b950336027c4948ae3001a28a426285ef164e17ac0d3c2ab0451066e5718b81069206320bdc18f02f60b9c0068519066105ee571817782122e0454880a3018e2e245ca8cf1036e24a2084c10902ee26cc0c78cf103362a440bd8929034e19dc7f68dfd10f2036410d8b6a834f2b8c0cd8a9120d635dc5ca419b82f6146416582e7066105ee3e0817783d62c9c09e8ae3096e2e540c6800d03ae28a40b5c34b0bdd058654d830f0d7d04565ee88ee819f021c3bf40cb80a6082c23340af915e02bc0df8dd4810b081c029408382ee47540bd404b8b2e0d347f540298a52020c158800d228a178c2a685970052449411f85c909623fac1d98ced069900a604182b1110e0da42f1854d194a161c42b83b90106124444383e900520ac406380cb019e012c7c180850bed032e2b2808280970a6c172865d014e0e4c14284c900dd00a62a68205110e08c40148d97228a084c04182b1110e15342f18029022a0acc8a285b7018e146402580ca822b065c1b6404b8b2e01e40b5804a805300a404182b1110e0da2014c3350051032e0e883d1019500a62a685e30b9200a43b383b28197032c2b28084819717dc0b040298052020c4448115034e032c09540838a9a0cd42f1824f010609420bcc2c9191a075449f41619b8e34cc2a58f8a81bb0ab40c0407f84fa1c7c34f871d0dde1c5436586790c8a01c468080dd0302287450588ed0faa01fc11140dda102279a035c1bb13d500c60188bcf122e01aa018c0dd02c2043413e87150cf2003451f806b054e00c40bc8064806303740b0810d04fa1c540068a3f12760dac5ce806b01ba0584086827d0e3e1a7c38e86ef04b600c459f8873091e2f2c0d68ff51ffa13cc1bd8191086605fe147814482c3221c06ecbd701ba2f2c009849302190376552800d147e03740188b3f00d61cac39886790d3e35bc623893a81bb00c439e8b3e80d7271c0bf80dd092601aa06ec06b1796271c2488b9d00622cfc0068a3f17ae0cd42a8888720062a942c382b506ba14bc29883b903ea301c4138cb70e5219ec06e829909aa0582018c19b138e00c40bfc55b179d00c60d5893b02fe003451f8031194215442c38d0b0a5e14c45ce83b903ea0b4a0d5c0310bce0d140d58601179d06ae2fd819b835e00c20bfc00d147e0adc57c403180d62f3c0188bcb0ab6081c4e3406b821a00340358a3e80630c9408681ab179e066c018817f0b7906ae086855b0026271c13e8087068606e45ce800d147e06ac49d80950e6a15cc2bd861b20d106e6192855b138e0d0c1518bd715f2004c13e87150d1a021c2ad89c70e1233cc06c81f5050213040328253051224ec891812d025e0b145e141ab90ca0432035c06b154a066e13e817f8e2a19e4177817983ea420457c406b8a6e20aa029c06b166a2cdc029801104722caa035cb33166e169c029801102f201ac2b882be80d700344438a7700d607d4507899703f244945984179966e014c00884d3165501ae0298011166e2cac5078de7194d014e59980c71662124c59a800d141e014c17a82b7158d014e2498b35018e2cc400980c71662003450781f703f605e458d82a71666124c59a85430b42142440c82e704fa1c5438d86790dfa014c4888ac7166e1a2411a853d01b60d8c1ea806a82f3031c455416f818e125202dc05b17e5056e17d8aec82a70ca44c3406b82a6056a001c00300d5059e001866282c3000c19b4155800618720a9c0030be505160019056821f25942c58cf3130d03ae7b2848b1ed9) (ReplayFast.packedGroup 6 0x2d22040c04d001a284c03882ef03ea0c0c565407580e201d45ef81730b7a003403a818112820e2c09a407580ea2c0c03a8071120a06b47ff871d0dde4594579407580ea251c03881ad0c422f1203ac07100e70d5c655405f809a00640ba8aac80b30cb40ba404d80e6013402c89cd0ab60e745ed404d814a013202cc04d00be016413e87131f5e01c410a834f0eed01ce0018073068613ac026805f00b209f438a867900e20034040863f00ea450c26086b48103013402f805900e2021c0c5407386ca017c02c8071009a003403980811972270422f8de1069e06a44904081809a017c02c827d0e3a1bbc38a868d00e2021c2ad8b0112862f0415b870919e645940a58265067d01ce039896880eb05e42698dcd15e501be7b18d2907de3daa02fc8870099016602c804d001a292c4a38b03055617ac1a18319088a10041a781a900be17145d3405f81c6055a02cccd306ca2f92026c36500b2013402f806f128e2ac45f28ba7056a003c1df87cc80df017c1b2805902ea01d2035c8651749017e1b2805900be05d4556806b006700cc5f1406b80e219c4846806f03ea1c5470d868d04a601aa037c9cf00e219c4846871504ca1a34035ce251601017e1b2804d17ca017c033c34300c5017e0268cd280b300340268a4b02ea0d94523404d8926003c0068491009a016451c8a2f0052291c52483bf050a01ba02cc02900b2017c5e08aad0112250a02fc49100522e9202cc49100b2156c0d789b880b30134038800f077e01643e68c37056a29aa02cc935050a2512026c491001a06944a08aab002202245df4019801a0b9c0ba8019167a246450b860500a601345a78fad08d61c54389871d0dba1bbc0e58b47159e078c5ad404d85ce00640ba8919142e18140874019801a006438a8faa80330064173817514b6255c2d286790d1a2144589831305423722020c00d14b500661ae868905ce01040ed81f50032003a020c2e702ea01040068a56808300cc1ae86888067151c00740199c2205d42a38313157611e45ab4003806601ac2cc8595010630640078003182e0fac02c8c1c8007165c2cc80330106306402f80811822000c00c841f009a106460e83cf1c8202dc60d842f010230442c0804103fe1562020c0810ba6096c1528281028a05f468c4019800600cc60185970b32020460885d10abe10a41d58c1f181601041458557181d000e01985990b2e174400c80831832017c0408c1100d6172c2b784110892306c32d8435182a000c6098129181100ce041800f00d616542cc803300ce0fe41f7805918cd019e007859900d61654084805989ee1252019c0810b2e16642cd8033189e016420f8c2503ba096c1338417187d01662cc8595092a02042cc85970ba20064007806b09f630e402c8c65075610640748c1f017e309461680bb0cb60544051405989d6319c2cb8599080610bc7e283df0d860e7c2b640338b2e16642e8801900b2003c03583f309fe111c27d806707be31ac1cf8435006603346204033806630ec0408c5100d6165c2cd8db90392000c32d8c5c819b0334824406798760204628806b0b2e16641d5841901d2307c61480bf1862310432d815100ce3172035c0f9001e0fa4098806b0ba2172c2ca8599023904c62e885cb0b2a1664609811d892a04a4282410998be31841f98c16816f0a3405b8c0c81ff0c3c54d40bb9c9a310205bc23d1825028e0408c4f18b630e41868c248103003c04080a3016e087460b8565017502de0408c1901461594040800f07e23072051c0a301030204041c5d1046638cc1d880f908490206040824518ae0204122800f07e631642b580818102003c04180b71c8e107c0ee8c2a816f020400783fd07ea319c20f81dd1849020e041811c8103003c2cb85990b36096c040801f183e09041f280b68103020407cc5990b2a083205bc1310107020c1388c1881070fb41fa8c168103020c04080b7001e03e460e8c6707ea31b41228c588107020405b800f01f2397411d808281f317441d88e33084902de00785d1185208cc61283f31805020604080b681770fec1fb8c1c810302042e885651a9d028e0518c20816f020400785d1046602dc07c83f5017503e607c8263189a091462440f99886091461e40bb9816098c60740b7987e098c62540a3848a304a041c241048a17441268c130ad6316400783f907e6315462b83b11c6610a2035cc5907e6315a027c4cd009d003e05b8083151e003c592806b01760034513855b1362020c5c980f90145003e03580bb01062a3c07f808316d2034c513800f0212249c2ad80e3136209541de8b7e8213195c00740ff8922003a041c083016f221c0074083816e2a4c0848b290106003c0068a2b01fe0d2c0c6892b057e1244249843b16da07f45c540ff816e16bc07f80bb0a120034515800f0b2a178c8a684c51fd61304495807107c62db2084c0b70106034c515800f0686195c1de8e31125601c45b680e319822b9207fc083228a003a05bc0ff03ea003c2f180830b2a00340d78553110e1dac084829b232a1cac3468fbf04da0534470818113d627ec0db80b71441053634681db1516299447981ef056e35cc13d8a88821303fc0fa800f010606bc4438a75001a283414d8cb5232903fe04180a3801e221c1538553014603fc1418fa3066a092207fc2bf0aa6178c13c84150c3e)))) (q (q (q (ReplayFast.packedGroup 6 0x29642da8731056e113418a857c81f303e42478bb481df2ffc5e88b110b52043c5ac800d14b20d5c15b81150bba1cac398868d0d3e0cec1bb81a901dd04560068a59056e043c5ac83570972131c08a868d067604b441d4115821e2d641ab85a90e56176a087c4b9021102a60548b5882130d1406f40f981c639b2077cb110cf2421c84084b901b204b40c489dd0d1a0adc1328ba317fd01d60068a5880e32d0c012888714f2003450885530bc601d459e855b133209b405d803116761dac489850901de19dc6fe807081df16ac7d788b70bb211348aa8c8480eb00a4012c00d14222d040268087168600943848ac8804b03e459e80250a1200c2012c0ef01b2116c5a18b4103660034508804d04fa1c5407c8b3d0ab626643898faf0d1a207c08482cd0e0e0c74226848f03462cec09980351592045c6b1812d1bf2448c1a782531b3a009403a410996820034508804d04fa1c5433c9081159103e6077881f042d03be0068a1101f2244c0778b4081f303e46788b3c81f3042438a868d0cf20034508855b01f22662084cb4101ff09f402640f9959200b6840908703ea00b2077c86500a5000e001852081d3000c0f440df8006450a069c0030551033e0018922819b000c0f840bf8006454205dc0031f7d02be0018d06815b000c86b40a18006175a04cc0030b2501de715806b896e00ca026c0450a1e0ea4022854f008a16dc0358cf1001a0b8410f8c93224e07d487983b9018e012c2de80330e2a1c4c3658faf00ed012e026804a80ef088c0088e2b0eb901ae1c4804480af000c06f4045802600860108077001a01ac04c8a5b0b4a015c415846b0e2a1c4c38f80450d1a1a0c34f80af1625026623c806b801a01ac55f897f13ea02d4537406b80420034035801911f627d455f8a6f07163ffa035c0030042015c3898faf00d62afc551809901be2ad204cc851210501ae035831308de015a041cfaf0e7901ae0358c930696130c00685bb0e2a020c6e481a90d12296c1ad8b1281070084428406b804200340358019107101ae035807796b62144655406b80d627d423c8a5a80d701ac02b87150e261c7c33c868d0d061a7c0f28817008a01dc55f861714dd01de2d280af08f22c4a035c34b10a2015c38a87130e3e19e43468faf0d3e07941ba81f5052e0a0412990dd14de1cf458940579ffe398a010c057091e0084242805781a60a44706806b00ee015c04186810e3e3ffc4494083902e045423f838480af131c01085eb0562015a03bc0d3052238340b0806a80af12dc206813f095a06740de4021852201ac0418e0d0042224c03b8033099a06d2010c1d31c1a0a44041803301a600840358c9300ae0e1407f882b0b7a1c5438986790d1a3ebc08a90751c4a1f3c0978265076d015e25e80330522111c25184c71a92015c2018e5508d62a6a041c48f052200cc706806b1926020c47d8abf14de0d24551408389c600cc007846b0b7a1c54389871d0dba1b54377808308a6121c7f987530396067a041cbd308fe2bda010ce0d00d60a441978067112600840af844480ef0a4455a894b0c0a0042035c0d3052227d40078a5b14ae151c03540759c5600ca035d1cd140901362e6850f01de449c3c482ff081a00940f38035015a34642c68d1c806700cc0148075009a00cc03580718922014a035c03300ea01345a3807100d629ec2498b451596028459c404d86e200cc03b807101060b9c1ae804d0ab60da419a849309c2273443489c0809b013426280330c1a0132041c033110e01dc019807101062aac248800f155e026454b407780ee12440194077806600a40388077174a020c5ed800f11462f02041c493006501de0358083006501ae443803380e201ac026807719e202ec019908c80ef01dc009806a80ef01ac03a8077017e266c01d898c817f01ac13e804d19e2156c05dc7150cf201d45a3800d1602291c05bd081056e028a03bc04d00ee022604a84c30696054a03bc003009a01dc06f891716020034035827d0e2a1b2c33c86f5010e01345008135019e2ba203bc089001a01da044c04d00d609f438a80818cf2420484381f501b2068203bc06b010e01d402684fd142501d6706804c80d701340358cf117c901ae001804d098a1fe4581807116960d5c026855b13a20c1c0068a4a809b013403a800d00d6292c58182b700ee2f945e2810d0b5a1424007854507b61c142478c3480d7124c03a405f877e003a026c0b700be0224026827d00e202ec1c5807700d609f40408714817701dc02f804d00e2250c4a285e1120901360438089016e013448a81f300a5017e03a80c700bd022603a800d011200340268a1300e201d40ba827d0e261c7c7d7869f088e12f45008d470c5a1e8a05bc48f00e9028e38f869f0e2a1a3484b8725174502260638a46810700a4556408186d62ba203bc0c700eb003403a808113e201c4041818111ca184451c4075810601d4014807712862f6c4438aad00e2138c2fc407780ea221c03b86790d3219dc7d7807101061cf40388083155623dc6378a6a80ef01d4038808911ee01dc2918a6b1b9a028a044c07500e221e429180891bfa028e2488553066a35445cc8f76811301d42a983351aa205e47bb408380ea12440268053009a020453d804d122a003450980e308d22ce2040c88700eb013403a8b4b01022d1c59c800f044a) (ReplayFast.packedGroup 6 0xd2c022827d0e2a19e4346804b006e036404a87e5005a06a40e280750c9a2bda025c01700ae008a00bc021009601140048865010e002c00680230152005c484404b80420024005805900ca09f4034891900962422034c08703e60022032c0190012002c41940598012002c42f40218046245c0058bb700420164733842c80b3008c103850c80471434063804504fa008c005805916622edc004804b02b5016628680a50089008e02280230a1a016418b8da480b3008c28681c7001e0164038800b16ae09f438986d51b3247da02cc0230a1a003c0e3800b04fa1c4c36a805909462c3c26391f715ed016600480230a1a003c0e3827d0e2a19e484080510016277c13e87130daa021c13482b909460be40a78bfc80a309f438a867921021c7c34f8087212e1c94388404b8e2a19e405b404180162cf405a8af680470024006800b008202a401b80e31296011402c8022808300dc004800b01c6011402080a512310106005800901c600341c288d5016a242201bc6bf001300240208037001612ec025800d001e008413e871d00a206043538a3c80a3003406680a50699012e0058037001a00244748045001a014201bc917009a0d94287827d0e3a1bbc38a86cb0082002400680c70a9e215c0c0804b077200dc0658c8b1ffa238a020c00b0082143c0068a3710ae0ee41c78a428013002c00480c7008212fc0068109142e01cc50240099c1a00340058009030a2812004c5b7001a0524005806500120102032c00d001601940c28a1680cb00340c0800b06ae1fa40c28a3c80c3025405580ba80b3021c64040518016296c13e871f0d3e28f40288033027a07ac502818118de285a028c27d0e2a1b7400584db1fe604bc50240378446119c019844d020d008e49c80e31735006e2668032802f423438a868d001600344748cf303ea06c2009c27d0e361bf404383db0a79002e00b801304fa1c54043801b00b207d43cb80d90e7e0ee4099820f002a041400783bf0cf2420416587131f5e096c2db82cf0aea240c6748023019a002c03b8036804707d41a183c704fe10341e280508017200c13e871f0d3e1c7437780870b6e033406f8037158e19647fa8023001605fa00ac4c11b7a005202dc06d0982102c0a080f10126106400a4059801e004c00b8519054e0c7402c8447019a05041f4809304f2123c18283cf0ce9016600980170b6e125418e82a700da01940998055117a0164078851701c9016645e84c108b600d408b8d630256064c12f814280a300cc165827d0e263ebc38a867901ba38ac03f401b80b20034009827d0e3a1bbc00b813300b60184034840d027a061c028801b0126098415d876f001e113421d847d09de28dc2698a2c80a3103425b87571262385c2548107220e40142c3805080d30164006801304fa1c4c36a8faf010e003c0348a5f044a290a034c03300f601a45038d0913fd01ee50c8d0900e101a63d18d55098e1f4431f406184fa1c4c7d7807b00fa46bc3ec87ad0f660c24160405b802e02541a584c5002604cc076808f020202ea02cc01301c2005e00b82910bd609f4087855b014a0ac42cf87131f5e11ec273813f01ce176201dc4a9006500962d18274802f003400b817504fa1c7c34f80690ab6016c01d8963004a25ba01dc01702ea016c2ad8059119200ec46d4059802e05d413e87150cf2016c84081f703f601a4007871d0dde156c389808701b6147c02c89a50f0a167c17b800b1bb201c4344845506c6059a02cc17504fa1c7c34f871d0dde156c2da81ad1fea3ff43d0837b00b20d541a984330289016e00b817504fa01a42ad8985118e06b438e86ef132645944c5402598de230a00bc55b004a1e9c4c98519002602bc2ad802500b603bc36e8061002e00cc4f1800d0a12168409d840d098a156c13e871d0dde1c4c28c896f1bb211340749155019e03d4263858f020644fc069401787a625bc15b89e3002e114c4e5406184fa1c4c36a80870b12161c08389cb13c600cc07387691f42114c8048e2908620f7472f4025815e156c0098087004a04d4640898a804b00342ad8013010e00940308962804b003c057855b002609f404380ef0cf20adc84080a3133a26842848025056e044a012c5b700a60ce40124113881e01c46b28032815f004c13e87131f5e02bc223810f0b3e05a48b184a2821f156c00789e3044a272a077c5190e2a09f4022406980d200341a680cc80d3156c469899d026a05d413e871f0d3e1c543468679001a01a408d89d881cf00cc68b84cd199d035622486748153224c52d4075969e06545f9402b80522fba013c02700ea00ac0544075821e123c013cb1117fe2f44013803301aa2fc4013803300ea2ed4015878d16b101d6588807500562d640898bfe81ab0d244aa402797e22f445ff8ca717e22f440778027157a2c444aa84b700ea19e46e69087176a0364206845904c21c3c25780d501ce139a013cb1117fe01d41b087f1004e1cac129868d1c0a0c22089c2031c1a2552015c07500560dc45ff8b1102260adc5e888410b52159c2ee82970e561cc433c868d0b6a42045d1895503ea094c12e824b13b9043e4aa800d14b22ed40718bd11be62c4207cd1a11bfd00ae1b88bff01de2c440898bd101f22fc4015862081f316a40778955001a29642da87310bba131c0878147025a03e2087c0ef12aa)) (q (ReplayFast.packedGroup 6 0x9a057c0af1ee901de03b802d099200d2030c06b00b60182007c3ff001d02ce1f8800e81630fbc00740af87e6003a056c3fd001d02ae1fa800e81530fec00740a387b6003a019c4ab00650186256803280b710340194059827200ca02ac4b9006500ae25a8032803713140b5400b80560232004c0ab0036002402d80550016156c01380c70302028c7fe86ef0d3a31bc02c40558036002402a813d0151015602d8009030206b400d80590c4201b2004c009003602b4013855b0016015c03f8095098a01840c08033009e054c02a40ad99e20022054c033015202ae04f800b0ab60d9401340a980b2016c1ab8d6b00d9029624e86e30dc21a4c3978cae8147134c0364085810a0142050c06509a601c204fc343237217ac1718535055e065c05840998ab6009a049c72b0bb9000e0018e36804f000c0134091800603f2024c0030091023e00180c4811b000c086408b80060862043c003023101fe001809e80fb000c1ac407b8006398203cc0031a7501de0018c7480eb000c5cf407380062bea037c003179901b60018a4080d3000c569406580062d4a031c003129d017600188d880b7000c50d40598006282202ac0031469014600189bc809b000c4d1404b80062792022c00316c100de0018b18806b000c5ec402d80062fe2012c0031779008e00189908043000c577401b8006298200cc0031235005e001890a802b000c4ae401380062722005c00312d9002600188ea800f000c49e40058a8a003a001c009000e0bac0048005000e01342608015002e003418e8003048e006412640038012004c1e583c30006013418e80ff0e361acc043800f0982002c117802501e21012009c009000a013418e8087001e130400a8017001a0fa433a801301d500662b4834d0141000e00c8009000a130400a8017001a0d34001401980120014003804d063a005400c83cb0166021c6cb81271f72360200cc3e9001213046de804d063a003c06a8125017209ca009c34d0159001e010802d008a00b40fa8023048608dc007827d0e2a19e40058005001a00d413e8715000e19e4005801b059e15e42ba803700322fbc0098bc8806f005400589db0026271200cc27d0e2a19e40f0871f0d3e1c743778645010e001400b8019001600dc5ab801300e100de7fa8659035a3ff413584f30866189488e401b810e005c005800500120034611816d14ae377452d840f0035008e0168015000a008c043802d00160c7427084e31eed00b61c48008802b0024247804d002a08440fa800f04b600b201ac8e921022422016c00b0182003413e87150cf2037438f869f0e3a1bbc043802d21020b3c57b8b0f0af2004a016c0170016001400687c9142e308c502837b23b213cc1478355087a051200ac0090982245c026827d0e361acc043800f0016009402a8014804b36f4438874303da22a200ac009009a0fa448b825b006a08bc01b8015004a08ec01640378012123c026831d04fa1c5433c800f000a005c006800b01b211d409280f105b219d454082d10876308c0198327210e2c4a012c009006a123c004845b009a08bc45e80250892023402d87b8806b013418e8294805b0134043800f063a1ed420f8126804b0c740028017048e08bc07b8034800b002402583c3000a16242c383e5004a002c083818509c613840268087063a3ddc2af804d063a11dc00740258012130c05f8005004a14040b440258b120094251858709ee17fc0c140258b9e111c8db84c7044e00cc0c2800b001e013413e87130daa0094016857717a640245fe40058012012c238800901120024026804b07960f0c006818501d236e402c8ad10132141c028813b0066005c0058037133e009400240378012013402583cb078600340c280e91b72016456880990a0e014409d80330016009400289d513be29fc4c7400580120f2c02680e9078600340c28db900b20144568825907ca04ec079800f0986002c0028037026e1394271831d08ed00de0c2804d00161384271831d04420d040b28dbe804b0614004804d04fa1c4c261800b017e00b401b8b13004a2f4a002c00d030a36e40268087083e09640024059830a002402680870986002c03e80790f2a1d0c002c5650abe0012028c0e901e9012e010800900ba130c025842b0806002402e8459006611340c2800b009a09f438a86dd09c6126a025c009098636f42c88589009a024404588bd045e0c747fd90e90615010622c8032806f0614026827d0e263ebc00b800d0016285c51e8a5b05e62812016c009009a003c1a585cf04fa1c4c36a871b0d66021c025804100a20f6c6848033237a00dc1dc802d08760ffa01bc5cf001211648de8037005901460268017001a002c5ab805114ad010600b800d001628f402089c480970024026800f0016173c13e87130daa1c6c3598087101a2bdc5878d0900661164016843b1f3e0ee401bc37909ee058c0a3402d809a09f43898faf002e16dc3f085de802f383400b803300121164010845c8047002422c800d08ae0aea00bc021009a0c5c00b8365092e002c00784e309c20fa423b841f00dd005e016801700160d9401188d4805b0084026827d0e2a1b7400b800b00460d944c789d51bfe2712011c365009a0c5c15884970042002c27184e11e9209ac6df4021891e002200bc34300c6002601189170042008c004800b002e) (ReplayFast.packedGroup 6 0x1ac00180850075002601e800b00be01040238023009a013c7e786cf0d92156c359808312fa2adc3b68009000a10ec007404f80be2a842ad82b513861f3405d8936809b0104005803d0026017c6658031000a156c03c8587000602142ac8fa3009a1aec4bc404d9f4600f4020835d1c5e13a483f8060801700f40208027004600640058aa315762ad405184d31c4e378c36c872f00ea420a005c03d0082009c011800d0016060452b8a3d0146134c63b90891bc5002e020835d00f216240098023010201245e4800b01460fa40368f588093131c266806b00b600ea01ec023003201040088053002600a401c84bb009a2e6a01cc053001a0d7401c80490876002466840398026014c04084d3007200f2026c4d301010106031804117a6011c00c804597422aa402f82b50ab6272c05d87cd127d010600c804f014616b40118041157e2a7402f805080830104031804d004611a407182b5009e028c03c8589016e22cc4ab808700aa0fa400180450066057402c806d11120caa043c44b00860fa47b54063809e008c0068a5b13ee16bc00c8a371486017c05180519c4e131c021805b00f201ac2c4803a809f00345618bfd14be00645dd8031089e017c234846706361b4c340804710fa02ec4f1404d80de0034028804d00c6013c15a85090032014c02f82dc81030ad41ae8cb722ae0e64176407f9eca3d7c0558d208087132426d804280eb01d402f80768043008447f40039ab6000a03ec021014d01ee010822a80f3400c00140778042214203ac02105c901ce010809c80e300845a8406f804201c2029c02100a501b6010836880d300845a7406780422862032c021142d018e0108a1c80bb00845ab4057804229f2028c0211505013e0108b5a809b00845af403d8006156c2f189b7017624b2014c003007a178c0148a9b0ab602ec4bb403d807a23d2025c3350005012616b8a2c808f178c0014045a29a000a021c00300522fcc021800517ed010e0108003110e154c053836902b100f601e802300860084008805306021ba47d78c048087000c19a803d000e01065db80030aa60fa45dd803f814600147b6403d800600f42498010807b2e8401cc0030072221c54a40398042014c0d6886f01061a5a01bc2b50b5e017c284869a806b221c001402f808e0042016cc951c1602ac707402b9aae37a2000c0011b1202c490040278b4e16a401840258a7202ca011c4930005008601f8002803700bc22b82de803312440014017815e348c0578f6d015a3da200ac0a91a45004e2a9800280130afc00140078052000e00383890005001e00980070012006c00c801506ae005a00dc03506ae01ca00cc0410012001c027802300ee004c00d8453003200b401b808f01f100661ab85a9026a18c41804009809e008c03b8013003601040388019008a019403484530b52026c24340078082008c009800700e200640228d6b00d1001e009800d0012013c0118077000e009c0128073004201ba013c041006e023c097889a804b35ac2d48135004a229a003c013001a0024027802300ee009c0038015002e018c22985a9056e0bf4483872b0a3a146c28f873e8047000c027802a8027004c001802b007a2b841f280130036112c03b8f6b0292000c23180fb1c42048c6a28e710072030c3144013804e015c009855b0095004e021802300ae026400985a906ae006c013808d016a142437885da8047009c02b802280870104013803d0ab6013201ec0890005006e020803d0172010c024804f01021cac00d8071008a3014032401b807a02e402180490036022a027c48f0005010e013855b0086004a024c0730087028c046403d811a021c051804900e601b4020807106ae032401e40418006123c00180670712009c02783e5011a00ac03b844b00820b9c18b8f6b0146156c03e404180061e340158091011a028c2258077009e0f941978f6a80571304020805b0086016c015404f8006102c03380d6805701040154025818a04d2010c12f0125000e028802102de009c0068009056e000c012805f0f9a301c03f801501b2131404a82da8007013c001808c809f00840068009056e014404f805d02de009c03c835700be0194027807b180d000e2d3800d0012014404f805d004205bc013855b000601d42ee872b0e6219e434680810d3e030484390dd00f60dd40fb866680eb04b426380a100c2006c266812f00c5000e010800d00120adc028809f00ba0cec8368e6d0d1e1a4c0fa80d91fba1cc40d08003210601d2028c02102de009c2ad80510096017c04685090b4e029434d8012814b0adc05c4085880619f402d405d804205bc013855b010a01440258ae1076a100c02d8451004e017c2ad808d0a12169c32f870b025e0adc004866900b902160b78027019a00842ad809f068e01fc046800901920adc0528085004a01e401ec03d0bb5029602f87cd001100860b78027011a02d401080730a120324051805f1f9e1bdc29e40238ab6008a027c04f0176025402d8563014901d60378073000e01d401a889900e1030684080c105a9000e00182d8818b06b400b40b38062136c1d740af815e02ac0598d26815f02bc69540a580d610a2049c4cd014a0bc42b980928183005c0718020817f0154019406d801a01b205cc00d001102de02f8846805700ac01d4091812201ba05ac08d000a))) (q (q (ReplayFast.packedGroup 4 0x1e42ce8589009217d2007c3e90026005c21d80230032001c029801100520d7401c82d717350016001811f024203440b880130032001c0068cb105be1f941dd400180be004c00180d10242047c011801907d2001c085800d004e06040078005049e093415381f520c6007c60f800102221ca447c4005801e004c0018121023e008c00c83e90d52034400382a7056600841188005003a32c44a680970001003e0098003004600641f48007001e08c40398cb100fa3de469680ab1efd003e001811f024203440b880790b12004c011801907d2001c006824d001e006c00f8073098a0e0c60f807d00663df47bc8f1d004a3dfa013c05f0026000c06880190242047c003810b001a00240188005004e05c401b824d001e007c0398c1f005500de00180130032001c1188073196200ae03d8f7e804f004c00180d10032048408f83e9004e1aa4010c01301a2001c15382b3046201cc00e8cb1012e00847bf40278026001c006824f049a0a9c00f9063183e00ac2ad82e8801f080412740098b52113c26987e28007001c01e8041004e008c001806f0012002c0388069006e015a005c4d31996017c02e80a31bc61b64397807721050026006818100ce019426980a300be389a001c0790b1200f40208023001a002c02f80090302332c05e835d09d2) (ReplayFast.packedGroup 2 0xe1405180051eda348c054807e8003004c011800307d2001c085800f0002002c0088aa315762ad40518009002a3db2005c00f000201e42ce8023000e01bc00580688023001c011800f0002004c001811f07d200b403c858901a20064006801103022f24040802f098e010c05f401186ba0fa400980170876)) (q (ReplayFast.packedGroup 1 0xc01f80451485000e00380010026000c08f83e9005a00640068a5f17760c6c02f800500fd001e00080130006047c1f4802d0032001c0068bd317fa) (ReplayFast.packedGroup 0 0x9600d4023800d07d200640098001000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27573 : (runProg 6 (evenMask 217) (s27573,get4 s27573 0) p27573).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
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
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h46 h54 h64 h68 h76 h84 h93 h100 h102 h107 h108 h117 h119 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s27573 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4376 u93 93) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z891 84),(R Z5332 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1842 u44 44),(R (R Z5868 u115 115) u127 127),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z3333,(R Z7118 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z247,Z4622,Z247,Z247⟩,⟨(R Z1124 u118 118),(R Z5438 u115 115),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2207,(R Z6724 u68 68),Z2207,Z2207⟩,⟨Z3570,Z7299,Z3570,Z3570⟩⟩,⟨⟨(R u76 Z482 76),(R (R Z4967 u93 93) u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1384,(R Z5560 u93 93),Z1384,Z1384⟩,⟨(R u108 Z2498 108),(R Z6812 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3823,Z7534,Z3823,Z3823⟩⟩,⟨⟨(R u7 Z710 7),(R Z5217 u115 115),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R Z5685 u100 100),Z1637,Z1637⟩,⟨(R u121 Z2951 121),Z6914,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4199 u93 93),Z7777,(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4442,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z5355 u100 100),Z917,Z917⟩,⟨(R u102 Z1965 102),(R Z6022 u68 68),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z3385,Z7155,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z315 7),(R Z4671 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R Z5474 u107 107),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6746 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3620,(R Z7359 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4994 u100 100),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u76 Z1430 76),(R Z5591 u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u54 Z2572 54),(R (R Z6840 u28 28) u68 68),(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3866,Z7605,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z748 71),(R Z5242 u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R (R Z5760 u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3020 57),(R Z6961 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4494 u100 100) u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1009 84),(R Z5388 u107 107),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R (R Z2053 u8 8) u38 38) u56 56),Z6382,(R (R (R Z2053 u8 8) u38 38) u56 56),(R (R (R Z2053 u8 8) u38 38) u56 56)⟩,⟨Z3446,Z7199,Z3446,Z3446⟩⟩,⟨⟨Z387,(R Z4731 u127 127),Z387,Z387⟩,⟨(R u121 Z1265 121),(R Z5501 u115 115),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6769 u28 28) u68 68),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3689,Z7416,Z3689,Z3689⟩⟩,⟨⟨Z647,Z5029,Z647,Z647⟩,⟨(R u126 Z1539 126),(R Z5623 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2666,(R Z6863 u68 68),Z2666,Z2666⟩,⟨Z4055,Z7660,Z4055,Z4055⟩⟩,⟨⟨Z794,(R Z5277 u107 107),Z794,Z794⟩,⟨(R Z1734 u38 38),(R Z5790 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u108 Z3105 108),(R Z6999 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩,Z4282⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4583,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5417 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2128 121),Z6610,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3501,Z7258,Z3501,Z3501⟩⟩,⟨⟨Z458,(R Z4940 u100 100),Z458,Z458⟩,⟨Z1338,(R (R (R Z5527 u93 93) u100 100) u115 115),Z1338,Z1338⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R Z6788 u68 68),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3739,Z7466,Z3739,Z3739⟩⟩,⟨⟨Z683,(R Z5194 u93 93),Z683,Z683⟩,⟨Z1566,(R Z5652 u127 127),Z1566,Z1566⟩,⟨(R u120 (R u119 Z2911 119) 120),Z6890,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩,⟨Z4096,(R Z7743 u28 28),Z4096,Z4096⟩⟩,⟨⟨(R u1 Z825 1),(R Z5305 u115 115),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1788,(R Z5822 u127 127),Z1788,Z1788⟩,⟨(R (R Z3237 u55 55) u61 61),Z7048,(R (R Z3237 u55 55) u61 61),(R (R Z3237 u55 55) u61 61)⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4391 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R Z5338 u93 93),Z897,Z897⟩,⟨(R u102 Z1902 102),(R Z5970 u68 68),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z3351,Z7126,Z3351,Z3351⟩⟩,⟨⟨Z287,(R Z4631 u115 115),Z287,Z287⟩,⟨(R Z1128 u118 118),(R Z5446 u100 100),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2212 u44 44),(R Z6729 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3579,(R Z7322 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z491,(R Z4973 u93 93),Z491,Z491⟩,⟨Z1390,(R (R Z5567 u93 93) u115 115),Z1390,Z1390⟩,⟨(R u57 Z2509 57),(R Z6818 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3837,(R Z7578 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u7 Z719 7),(R Z5225 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1643,(R Z5691 u100 100),Z1643,Z1643⟩,⟨(R u121 Z2956 121),Z6925,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4216,Z7789,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4451 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R Z5361 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u102 Z1974 102) u118 118),Z6082,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z3413,Z7165,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z319 71),(R Z4676 u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,(R (R Z5480 u107 107) u127 127),Z1222,Z1222⟩,⟨(R Z2342 u125 125),(R Z6751 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3645,Z7378,Z3645,Z3645⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5000 u100 100),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5597 u100 100) u127 127),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2589,(R (R Z6845 u28 28) u68 68),Z2589,Z2589⟩,⟨Z3881,Z7615,Z3881,Z3881⟩⟩,⟨⟨Z758,(R (R Z5249 u100 100) u107 107),Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5767 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z3030 57),(R Z6972 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4507 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1018 84),(R Z5392 u115 115),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u120 (R u102 Z2072 102) 120),(R Z6454 u28 28),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z3456,(R Z7217 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z415 65),Z4924,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R Z5512 u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2402,(R Z6774 u68 68),Z2402,Z2402⟩,⟨Z3707,Z7432,Z3707,Z3707⟩⟩,⟨⟨Z652,(R Z5035 u127 127),Z652,Z652⟩,⟨(R u126 Z1545 126),(R Z5627 u115 115),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2680,(R Z6869 u68 68),Z2680,Z2680⟩,⟨(R Z4067 u93 93),(R Z7694 u28 28),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩,⟨⟨Z798,(R Z5283 u107 107),Z798,Z798⟩,⟨(R u102 Z1755 102),(R Z5796 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z3119,Z7009,Z3119,Z3119⟩,Z4289⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4592 u107 107),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u54 Z1089 54),(R (R Z5422 u93 93) u107 107),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6646,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3521,Z7267,Z3521,Z3521⟩⟩,⟨⟨(R Z462 u12 12),Z4946,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1355,(R Z5543 u93 93),Z1355,Z1355⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6794 u68 68),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3758,Z7472,Z3758,Z3758⟩⟩,⟨⟨Z692,Z5200,Z692,Z692⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5667 u100 100) u115 115),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u120 Z2922 120),Z6894,(R u120 Z2922 120),(R u120 Z2922 120)⟩,⟨(R Z4102 u115 115),(R Z7749 u28 28),(R Z4102 u115 115),(R Z4102 u115 115)⟩⟩,⟨⟨(R u65 Z845 65),Z5314,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115),(R Z5830 u115 115),(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115),(R (R (R (R Z1816 u100 100) u103 103) u107 107) u115 115)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7066,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4403 u93 93) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z903 84),(R Z5343 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u102 Z1951 102),(R Z5986 u68 68),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z3357,Z7138,Z3357,Z3357⟩⟩,⟨⟨(R u102 Z291 102),(R Z4648 u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1141 7),(R Z5452 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6735 u68 68),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3595,Z7336,Z3595,Z3595⟩⟩,⟨⟨(R Z518 u12 12),Z4981,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1421,(R Z5575 u93 93),Z1421,Z1421⟩,⟨(R u121 Z2541 121),(R Z6824 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3854,(R Z7589 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z725 7),(R Z5233 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1652,(R (R Z5700 u100 100) u115 115),Z1652,Z1652⟩,⟨(R u121 Z2963 121),Z6935,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4227,Z7810,Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4474 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z969 u87 87) u115 115),Z5375,(R (R Z969 u87 87) u115 115),(R (R Z969 u87 87) u115 115)⟩,⟨(R u7 Z1984 7),Z6150,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3424,Z7183,Z3424,Z3424⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z4691 u127 127),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5486,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2347 u125 125),(R Z6756 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3654,Z7400,Z3654,Z3654⟩⟩,⟨⟨Z620,Z5019,Z620,Z620⟩,⟨(R u84 Z1438 84),Z5611,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2608 u118 118),(R Z6851 u68 68),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3886,Z7624,Z3886,Z3886⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R (R Z5253 u100 100) u115 115),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u65 Z1698 65),(R Z5773 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z3034 57),Z6985,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4512 u100 100) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R Z5398 u115 115),(R u84 (R Z1022 u68 68) 84),(R u84 (R Z1022 u68 68) 84)⟩,⟨(R u57 Z2089 57),Z6514,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3471,Z7224,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z424 65),Z4929,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5516 u93 93) u115 115),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2406,(R Z6780 u68 68),Z2406,Z2406⟩,⟨Z3713,(R Z7445 u28 28),Z3713,Z3713⟩⟩,⟨⟨Z663,(R Z5041 u127 127),Z663,Z663⟩,⟨Z1554,(R Z5633 u115 115),Z1554,Z1554⟩,⟨(R u84 Z2707 84),(R Z6876 u68 68),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z4083,Z7709,Z4083,Z4083⟩⟩,⟨⟨(R u76 Z802 76),Z5290,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1765,(R Z5805 u107 107),Z1765,Z1765⟩,⟨(R u126 Z3205 126),Z7020,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4306⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4600 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1104,(R (R Z5426 u93 93) u115 115),Z1104,Z1104⟩,⟨(R u108 Z2164 108),(R Z6714 u68 68),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3546,Z7275,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z470 76),Z4953,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1368,(R (R Z5550 u93 93) u127 127),Z1368,Z1368⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6799 u68 68),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3763,Z7494,Z3763,Z3763⟩⟩,⟨⟨Z699,(R Z5208 u93 93),Z699,Z699⟩,⟨Z1606,(R (R Z5673 u100 100) u107 107),Z1606,Z1606⟩,⟨(R u57 Z2939 57),Z6899,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4115,(R Z7757 u28 28),Z4115,Z4115⟩⟩,⟨⟨(R u65 Z856 65),Z5319,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,Z5841,Z1824,Z1824⟩,⟨Z3318,Z7080,Z3318,Z3318⟩,(R Z4350 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4429,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z907,(R Z5347 u115 115),Z907,Z907⟩,⟨(R u102 Z1957 102),(R Z6002 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3375,Z7147,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z308 7),(R Z4655 u115 115),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1184,Z5466,Z1184,Z1184⟩,⟨Z2310,(R Z6741 u68 68),Z2310,Z2310⟩,⟨Z3615,(R Z7353 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u76 Z525 76),Z4985,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u76 Z1426 76),(R (R Z5586 u93 93) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2560,(R Z6832 u68 68),Z2560,Z2560⟩,⟨Z3861,(R Z7594 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u71 Z740 71),(R Z5238 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1656,(R Z5754 u107 107),Z1656,Z1656⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6941,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4235 u115 115),Z7830,(R Z4235 u115 115),(R Z4235 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4489 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),(R Z5382 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1995 7),Z6322,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3430,Z7193,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z368 71),(R Z4704 u115 115),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1244 57),(R Z5493 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2384 126),(R Z6761 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3663,Z7406,Z3663,Z3663⟩⟩,⟨⟨Z629,(R Z5023 u107 107),Z629,Z629⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5617 u107 107),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2623,(R Z6857 u68 68),Z2623,Z2623⟩,⟨(R Z3939 u107 107),(R Z7647 u28 28),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨Z787,Z5269,Z787,Z787⟩,⟨Z1712,(R Z5781 u115 115),Z1712,Z1712⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6994 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4559,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5406,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u121 Z2115 121),(R Z6550 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3489,(R Z7250 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z440,Z4935,Z440,Z440⟩,⟨Z1320,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1320,Z1320⟩,⟨Z2412,(R Z6784 u68 68),Z2412,Z2412⟩,⟨Z3722,(R Z7451 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z679,(R Z5049 u115 115),Z679,Z679⟩,⟨Z1558,Z5641,Z1558,Z1558⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6886,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z4090,(R Z7734 u28 28),Z4090,Z4090⟩⟩,⟨⟨Z811,(R Z5297 u127 127),Z811,Z811⟩,⟨Z1771,(R (R Z5816 u107 107) u127 127),Z1771,Z1771⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z7034,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,(R Z4312 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1110,(R Z5434 u107 107),Z1110,Z1110⟩,⟨Z2200,(R Z6719 u68 68),Z2200,Z2200⟩,⟨Z3564,Z7285,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z478 76),Z4959,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1375,(R (R (R Z5554 u93 93) u107 107) u115 115),Z1375,Z1375⟩,⟨(R u108 Z2486 108),(R (R Z6808 u28 28) u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3786,(R Z7524 u28 28),Z3786,Z3786⟩⟩,⟨⟨Z703,(R Z5213 u107 107),Z703,Z703⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5679 u100 100) u107 107) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2946 57),Z6909,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4191,Z7769,Z4191,Z4191⟩⟩,⟨⟨Z882,(R Z5327 u93 93),Z882,Z882⟩,⟨Z1831,(R Z5852 u127 127),Z1831,Z1831⟩,⟨Z3322,Z7099,Z3322,Z3322⟩,(R Z4370 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4381 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z892 84),(R Z5333 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,(R Z5954 u68 68),Z1871,Z1871⟩,⟨Z3337,Z7120,Z3337,Z3337⟩⟩,⟨⟨(R Z268 u8 8),Z4623,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1125 u118 118),(R Z5442 u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2208,(R Z6725 u68 68),Z2208,Z2208⟩,⟨Z3572,Z7300,Z3572,Z3572⟩⟩,⟨⟨Z484,(R Z4969 u93 93),Z484,Z484⟩,⟨Z1385,(R Z5564 u93 93),Z1385,Z1385⟩,⟨(R u108 Z2499 108),(R Z6813 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3830,Z7541,Z3830,Z3830⟩⟩,⟨⟨(R u7 Z713 7),(R Z5221 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1639,(R (R Z5686 u100 100) u127 127),Z1639,Z1639⟩,⟨(R u121 Z2952 121),Z6915,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4200 u93 93),Z7779,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z928,(R Z5356 u100 100),Z928,Z928⟩,⟨(R u102 Z1968 102),Z6030,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3386,Z7156,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z316 7),(R Z4672 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R Z5475 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2325,(R Z6748 u68 68),Z2325,Z2325⟩,⟨Z3633,Z7364,Z3633,Z3633⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z4995 u100 100),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u84 Z1431 84),(R Z5592 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u54 Z2573 54),(R (R Z6841 u28 28) u68 68),(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3868,Z7607,Z3868,Z3868⟩⟩,⟨⟨(R u71 Z749 71),Z5245,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),Z5761,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z3021 57),Z6964,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4495 u100 100) u115 115),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1011 84),(R (R Z5389 u107 107) u127 127),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R (R Z2054 u8 8) u38 38) u56 56),Z6394,(R (R (R Z2054 u8 8) u38 38) u56 56),(R (R (R Z2054 u8 8) u38 38) u56 56)⟩,⟨Z3451,Z7200,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z389 1),Z4921,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R (R Z5502 u115 115) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2393 126),(R Z6771 u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3690,Z7418,Z3690,Z3690⟩⟩,⟨⟨(R Z649 u93 93),Z5030,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u126 Z1541 126),(R (R Z5624 u107 107) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2668,(R Z6864 u68 68),Z2668,Z2668⟩,⟨Z4056,Z7671,Z4056,Z4056⟩⟩,⟨⟨(R u76 Z795 76),(R Z5278 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u102 Z1743 102),(R (R Z5791 u107 107) u115 115),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u108 Z3114 108),Z7002,(R u108 Z3114 108),(R u108 Z3114 108)⟩,Z4283⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4587 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R Z5418 u93 93),Z1082,Z1082⟩,⟨Z2136,Z6622,Z2136,Z2136⟩,⟨Z3503,Z7262,Z3503,Z3503⟩⟩,⟨⟨Z459,Z4942,Z459,Z459⟩,⟨Z1339,(R (R Z5530 u93 93) u100 100),Z1339,Z1339⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z6790 u68 68),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3741,Z7468,Z3741,Z3741⟩⟩,⟨⟨Z684,Z5195,Z684,Z684⟩,⟨Z1568,(R Z5664 u100 100),Z1568,Z1568⟩,⟨(R u120 (R u119 Z2912 119) 120),(R Z6891 u28 28),(R u120 (R u119 Z2912 119) 120),(R u120 (R u119 Z2912 119) 120)⟩,⟨Z4098,(R Z7745 u28 28),Z4098,Z4098⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5306 u115 115) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1791,(R Z5823 u115 115),Z1791,Z1791⟩,⟨(R u126 (R u120 Z3301 120) 126),Z7051,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4399 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z899,(R (R Z5339 u93 93) u127 127),Z899,Z899⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5974 u68 68),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨Z3352,(R Z7130 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u102 Z288 102),Z4642,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1132 7),(R Z5447 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2213 u44 44),(R Z6731 u68 68),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3589,Z7325,Z3589,Z3589⟩⟩,⟨⟨Z493,(R Z4977 u93 93),Z493,Z493⟩,⟨Z1391,(R Z5570 u93 93),Z1391,Z1391⟩,⟨(R u57 Z2521 57),(R Z6821 u68 68),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3839,Z7581,Z3839,Z3839⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5226 u93 93) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1644,(R (R Z5692 u100 100) u127 127),Z1644,Z1644⟩,⟨(R u121 Z2957 121),Z6930,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4220 u107 107),Z7794,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R (R Z5362 u100 100) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6094,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3415,Z7170,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z320 71),Z4686,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1223 120),Z5481,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2344 u125 125),(R Z6752 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3647,Z7380,Z3647,Z3647⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5001 u100 100) u127 127),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u84 Z1435 84),(R Z5608 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2596,(R (R Z6846 u28 28) u68 68),Z2596,Z2596⟩,⟨Z3882,Z7616,Z3882,Z3882⟩⟩,⟨⟨Z762,(R Z5250 u100 100),Z762,Z762⟩,⟨(R u65 Z1692 65),Z5768,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z3031 57),Z6973,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4508 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 (R Z1019 u68 68) 84),Z5395,(R u84 (R Z1019 u68 68) 84),(R u84 (R Z1019 u68 68) 84)⟩,⟨(R u120 Z2076 120),Z6466,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3458,Z7219,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z418 65),(R Z4925 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1288,(R Z5513 u93 93),Z1288,Z1288⟩,⟨Z2403,(R Z6776 u68 68),Z2403,Z2403⟩,⟨Z3708,Z7437,Z3708,Z3708⟩⟩,⟨⟨Z653,Z5036,Z653,Z653⟩,⟨(R u126 Z1546 126),Z5630,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6871 u68 68),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z4071,(R Z7695 u28 28),Z4071,Z4071⟩⟩,⟨⟨Z799,(R (R Z5284 u107 107) u127 127),Z799,Z799⟩,⟨(R u102 Z1756 102),(R (R Z5797 u107 107) u115 115),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u126 Z3200 126),Z7014,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4291⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4594 u107 107),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u54 Z1092 54),(R Z5423 u93 93),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6654,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3522,Z7269,Z3522,Z3522⟩⟩,⟨⟨(R Z464 u12 12),Z4950,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1358,(R Z5544 u93 93),Z1358,Z1358⟩,⟨Z2454,(R Z6795 u68 68),Z2454,Z2454⟩,⟨Z3759,Z7474,Z3759,Z3759⟩⟩,⟨⟨Z693,Z5201,Z693,Z693⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5670 u100 100),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u120 Z2923 120),Z6895,(R u120 Z2923 120),(R u120 Z2923 120)⟩,⟨(R Z4103 u115 115),(R Z7751 u28 28),(R Z4103 u115 115),(R Z4103 u115 115)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5315 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,(R (R Z5831 u115 115) u127 127),Z1819,Z1819⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7074,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4415 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z904 84),Z5344,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1952 102),(R (R Z5990 u28 28) u68 68),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z3359,Z7140,Z3359,Z3359⟩⟩,⟨⟨(R u102 Z292 102),Z4650,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1143 7),(R (R Z5453 u100 100) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6737 u68 68),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3596,Z7338,Z3596,Z3596⟩⟩,⟨⟨Z519,(R Z4982 u107 107),Z519,Z519⟩,⟨(R u84 Z1422 84),(R (R Z5576 u93 93) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2542 121),(R (R Z6829 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3858,(R Z7590 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5234 u93 93) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1653,(R (R (R Z5701 u100 100) u115 115) u127 127),Z1653,Z1653⟩,⟨(R (R u121 Z2964 121) u125 125),Z6938,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨Z4228,Z7815,Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4478 u100 100) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),Z5376,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),Z6202,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3425,Z7188,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z362 71),(R Z4692 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5487 u127 127),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u126 Z2377 126),(R Z6757 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3656,Z7402,Z3656,Z3656⟩⟩,⟨⟨Z621,(R Z5020 u127 127),Z621,Z621⟩,⟨(R u76 Z1439 76),(R Z5612 u115 115),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2611 u118 118),(R Z6853 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3915,Z7625,Z3915,Z3915⟩⟩,⟨⟨(R Z782 u8 8),(R Z5256 u100 100),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u65 Z1700 65),(R Z5774 u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z3048 121),Z6987,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4554 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,Z5401,Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z6534 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3472,Z7240,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),Z4930,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5519 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2407,(R Z6781 u68 68),Z2407,Z2407⟩,⟨Z3715,(R Z7446 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5042 u115 115),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1555,Z5636,Z1555,Z1555⟩,⟨(R u120 (R u84 Z2710 84) 120),(R Z6881 u68 68),(R u120 (R u84 Z2710 84) 120),(R u120 (R u84 Z2710 84) 120)⟩,⟨(R Z4086 u107 107),Z7710,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩,⟨⟨(R u76 Z803 76),(R Z5291 u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1767,(R (R Z5806 u107 107) u127 127),Z1767,Z1767⟩,⟨(R u126 Z3206 126),Z7025,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4601 u107 107) u115 115),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,(R (R Z5430 u93 93) u127 127),Z1105,Z1105⟩,⟨(R u108 Z2173 108),(R Z6715 u68 68),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3547,Z7276,Z3547,Z3547⟩⟩,⟨⟨Z473,(R Z4954 u100 100),Z473,Z473⟩,⟨Z1369,(R (R Z5551 u93 93) u107 107),Z1369,Z1369⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6800 u68 68),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3764,Z7510,Z3764,Z3764⟩⟩,⟨⟨Z700,Z5209,Z700,Z700⟩,⟨Z1614,(R (R Z5674 u100 100) u107 107),Z1614,Z1614⟩,⟨(R u57 Z2940 57),Z6902,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4118 u127 127),(R Z7760 u28 28),(R Z4118 u127 127),(R Z4118 u127 127)⟩⟩,⟨⟨Z859,Z5320,Z859,Z859⟩,⟨Z1825,(R Z5842 u127 127),Z1825,Z1825⟩,⟨Z3319,Z7088,Z3319,Z3319⟩,(R Z4351 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4431,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5350,Z909,Z909⟩,⟨(R u102 Z1959 102),(R Z6006 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z3376,Z7150,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z309 7),Z4666,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1203 u8 8) u20 20),Z5467,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6742 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3616,(R Z7355 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z545 u107 107),Z4989,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1427,(R Z5588 u100 100),Z1427,Z1427⟩,⟨(R u54 Z2561 54),(R Z6833 u68 68),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3862,(R Z7595 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R u71 Z742 71),Z5239,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1657,(R Z5755 u107 107),Z1657,Z1657⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6944,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,⟨Z4246,Z7835,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4490 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1003 84),(R Z5383 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2030,Z6330,Z2030,Z2030⟩,⟨Z3441,Z7194,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4706 u115 115) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),(R Z5494 u115 115),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2386 126),(R Z6762 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3665,Z7409,Z3665,Z3665⟩⟩,⟨⟨Z632,(R (R Z5024 u107 107) u115 115),Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5618 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2633,(R Z6858 u68 68),Z2633,Z2633⟩,⟨Z3947,(R Z7649 u28 28),Z3947,Z3947⟩⟩,⟨⟨Z788,Z5270,Z788,Z788⟩,⟨Z1714,(R (R Z5782 u115 115) u127 127),Z1714,Z1714⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6995 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4275⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4562,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5407 u127 127),Z1076,Z1076⟩,⟨(R u121 Z2117 121),Z6574,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3491,(R Z7252 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z446,(R Z4936 u127 127),Z446,Z446⟩,⟨Z1331,(R (R Z5524 u93 93) u100 100),Z1331,Z1331⟩,⟨Z2413,(R Z6785 u68 68),Z2413,Z2413⟩,⟨Z3733,Z7456,Z3733,Z3733⟩⟩,⟨⟨Z680,(R (R Z5050 u115 115) u127 127),Z680,Z680⟩,⟨Z1559,(R Z5642 u127 127),Z1559,Z1559⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6887,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z4091,(R Z7738 u28 28),Z4091,Z4091⟩⟩,⟨⟨(R u1 Z814 1),(R Z5298 u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z5817,Z1773,Z1773⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),(R Z7043 u28 28),(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4615 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5435,Z1114,Z1114⟩,⟨Z2202,(R Z6720 u68 68),Z2202,Z2202⟩,⟨Z3566,Z7290,Z3566,Z3566⟩⟩,⟨⟨(R u76 Z479 76),Z4960,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1376,(R (R Z5557 u93 93) u107 107),Z1376,Z1376⟩,⟨(R u108 Z2487 108),(R Z6809 u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3787,(R Z7526 u28 28),Z3787,Z3787⟩⟩,⟨⟨Z704,Z5214,Z704,Z704⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5680 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2947 57),Z6910,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4195,Z7771,Z4195,Z4195⟩⟩,⟨⟨Z884,(R (R Z5328 u93 93) u100 100),Z884,Z884⟩,⟨Z1834,(R Z5855 u115 115),Z1834,Z1834⟩,⟨Z3323,Z7100,Z3323,Z3323⟩,(R Z4371 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4383 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),(R Z5334 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5962 u68 68),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z3339,Z7121,Z3339,Z3339⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4624,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1126 u118 118),(R Z5444 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2209,(R Z6726 u68 68),Z2209,Z2209⟩,⟨Z3574,Z7305,Z3574,Z3574⟩⟩,⟨⟨Z485,(R Z4971 u93 93),Z485,Z485⟩,⟨Z1388,(R (R Z5565 u93 93) u127 127),Z1388,Z1388⟩,⟨Z2504,(R Z6815 u68 68),Z2504,Z2504⟩,⟨Z3833,Z7559,Z3833,Z3833⟩⟩,⟨⟨(R u7 Z714 7),(R Z5222 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1640,(R Z5687 u100 100),Z1640,Z1640⟩,⟨(R u121 Z2953 121),Z6920,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4201,Z7780,Z4201,Z4201⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4447,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z5357 u100 100),Z935,Z935⟩,⟨(R (R u102 Z1971 102) u118 118),Z6074,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z3388,Z7158,Z3388,Z3388⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4674 u115 115),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u84 Z1220 84),(R (R Z5476 u107 107) u115 115),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2330,(R Z6749 u68 68),Z2330,Z2330⟩,⟨Z3642,Z7370,Z3642,Z3642⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z4996 u100 100),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u76 Z1432 76),(R (R Z5593 u100 100) u115 115),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u54 Z2579 54),(R (R Z6842 u28 28) u68 68),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3875,Z7610,Z3875,Z3875⟩⟩,⟨⟨(R u71 Z751 71),(R Z5246 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z5762,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z3022 57),Z6966,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4496 u100 100) u115 115),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1014 84),Z5390,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z6410 u28 28),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3452,Z7210,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z392 1),Z4922,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R (R Z5509 u93 93) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6772 u68 68),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3691,Z7421,Z3691,Z3691⟩⟩,⟨⟨(R Z650 u93 93),(R Z5031 u115 115),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u126 Z1542 126),Z5625,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2669,(R Z6866 u68 68),Z2669,Z2669⟩,⟨Z4059,Z7680,Z4059,Z4059⟩⟩,⟨⟨(R u76 Z796 76),(R Z5279 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1744 102),(R Z5794 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u108 Z3116 108),Z7003,(R u108 Z3116 108),(R u108 Z3116 108)⟩,Z4286⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u54 Z1083 54),(R (R Z5419 u93 93) u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2145,Z6630,Z2145,Z2145⟩,⟨Z3505,Z7265,Z3505,Z3505⟩⟩,⟨⟨Z460,Z4944,Z460,Z460⟩,⟨Z1340,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1340,Z1340⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6791 u68 68),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3756,Z7469,Z3756,Z3756⟩⟩,⟨⟨Z686,(R Z5196 u100 100),Z686,Z686⟩,⟨Z1585,(R Z5665 u100 100),Z1585,Z1585⟩,⟨(R u120 (R u119 Z2914 119) 120),Z6892,(R u120 (R u119 Z2914 119) 120),(R u120 (R u119 Z2914 119) 120)⟩,⟨Z4099,(R Z7746 u28 28),Z4099,Z4099⟩⟩,⟨⟨(R u65 Z840 65),(R Z5312 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5826,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u126 Z3302 126),Z7060,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4400 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z901 84),(R Z5340 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5978 u68 68),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨Z3353,(R Z7132 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u102 Z289 102),Z4643,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1135 7),(R Z5448 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 Z2280 108),(R Z6732 u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3591,Z7327,Z3591,Z3591⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4978 u93 93) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1392,(R (R Z5571 u93 93) u127 127),Z1392,Z1392⟩,⟨(R u57 Z2522 57),(R Z6822 u68 68),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3840,Z7583,Z3840,Z3840⟩⟩,⟨⟨(R u7 Z722 7),(R Z5227 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1646,(R Z5696 u100 100),Z1646,Z1646⟩,⟨(R u121 Z2961 121),Z6932,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4224,Z7797,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4463,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R Z5373 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u102 Z1976 102) u118 118),Z6142,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z3417,Z7180,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z324 71),Z4687,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),Z5482,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2345 u125 125),(R Z6753 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3649,Z7381,Z3649,Z3649⟩⟩,⟨⟨Z599,(R Z5012 u107 107),Z599,Z599⟩,⟨(R u76 Z1436 76),Z5609,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2602,(R Z6848 u68 68),Z2602,Z2602⟩,⟨Z3883,Z7618,Z3883,Z3883⟩⟩,⟨⟨Z774,(R Z5251 u100 100),Z774,Z774⟩,⟨(R u65 Z1694 65),(R Z5769 u115 115),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z3032 57),Z6975,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4260 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4509 u100 100) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R Z5396 u127 127),(R u84 (R Z1020 u68 68) 84),(R u84 (R Z1020 u68 68) 84)⟩,⟨Z2083,Z6486,Z2083,Z2083⟩,⟨Z3469,Z7220,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z421 65),Z4927,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,(R Z5514 u93 93),Z1296,Z1296⟩,⟨Z2404,(R Z6777 u68 68),Z2404,Z2404⟩,⟨Z3710,Z7439,Z3710,Z3710⟩⟩,⟨⟨Z654,(R Z5037 u115 115),Z654,Z654⟩,⟨(R Z1547 u93 93),(R Z5631 u127 127),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u120 Z2703 120),(R Z6872 u68 68),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨(R Z4074 u100 100),Z7705,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩,⟨⟨Z800,Z5285,Z800,Z800⟩,⟨(R u102 Z1757 102),(R Z5800 u107 107),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z3202 126),Z7016,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4294 u115 115)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4595 u107 107),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R Z1097 u30 30),(R Z5424 u93 93),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6682,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3531,Z7270,Z3531,Z3531⟩⟩,⟨⟨(R u76 Z467 76),(R Z4951 u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1363 u28 28),(R Z5545 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2463,(R (R Z6796 u28 28) u68 68),Z2463,Z2463⟩,⟨Z3760,Z7481,Z3760,Z3760⟩⟩,⟨⟨Z695,Z5206,Z695,Z695⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5671 u100 100) u127 127),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u120 Z2924 120),Z6896,(R u120 Z2924 120),(R u120 Z2924 120)⟩,⟨Z4113,(R Z7752 u28 28),Z4113,Z4113⟩⟩,⟨⟨(R u65 Z849 65),Z5317,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1821,(R Z5837 u127 127),Z1821,Z1821⟩,⟨(R u126 Z3306 126),Z7075,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4347⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4419 u93 93) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z905 84),Z5345,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u102 Z1954 102),(R Z5994 u68 68),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z3372,Z7142,Z3372,Z3372⟩⟩,⟨⟨(R u102 Z293 102),Z4651,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1146 7),(R Z5464 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R (R Z6738 u28 28) u68 68),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3613,Z7340,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z520 76),Z4983,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u76 Z1423 76),(R (R Z5579 u93 93) u115 115),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6830 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3859,(R Z7591 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u71 Z736 71),(R Z5235 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1654,(R (R Z5707 u100 100) u127 127),Z1654,Z1654⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6939,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4232,Z7821,Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4483 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z998 84),Z5380,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),Z6206,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3427,Z7189,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z363 71),(R Z4702 u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z5488,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2380 126),(R Z6758 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3658,Z7403,Z3658,Z3658⟩⟩,⟨⟨Z625,(R Z5021 u107 107),Z625,Z625⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5615,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R Z2612 u118 118),(R Z6854 u68 68),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3923,Z7641,Z3923,Z3923⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R Z5257 u100 100) u127 127),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u65 Z1701 65),Z5777,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z3069 u107 107) u115 115) u127 127),Z6989,(R (R (R Z3069 u107 107) u115 115) u127 127),(R (R (R Z3069 u107 107) u115 115) u127 127)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4555 u107 107),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1046 u53 53),(R Z5402 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2097 57),(R Z6538 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3473,Z7243,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5520 u93 93) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2409,(R Z6782 u68 68),Z2409,Z2409⟩,⟨Z3716,(R Z7448 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5045,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1556,(R Z5637 u127 127),Z1556,Z1556⟩,⟨(R u119 (R u117 Z2757 117) 119),Z6884,(R u119 (R u117 Z2757 117) 119),(R u119 (R u117 Z2757 117) 119)⟩,⟨(R Z4087 u107 107),Z7718,(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩,⟨⟨Z804,Z5292,Z804,Z804⟩,⟨Z1768,(R (R Z5809 u107 107) u115 115),Z1768,Z1768⟩,⟨(R u126 Z3209 126),Z7028,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4309 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4602 u107 107) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1107,(R Z5431 u100 100),Z1107,Z1107⟩,⟨(R u108 Z2177 108),(R Z6716 u68 68),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3550,Z7278,Z3550,Z3550⟩⟩,⟨⟨Z476,Z4956,Z476,Z476⟩,⟨Z1372,(R (R Z5552 u93 93) u107 107),Z1372,Z1372⟩,⟨(R u108 Z2481 108),(R Z6801 u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3776,Z7517,Z3776,Z3776⟩⟩,⟨⟨Z701,(R Z5210 u100 100),Z701,Z701⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5675 u100 100) u107 107) u115 115),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2941 57),Z6904,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4120 u127 127),(R Z7761 u28 28),(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩,⟨⟨Z864,Z5321,Z864,Z864⟩,⟨Z1828,(R Z5845 u115 115),Z1828,Z1828⟩,⟨Z3320,Z7090,Z3320,Z3320⟩,Z4363⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4435 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R Z5351 u127 127),Z910,Z910⟩,⟨(R u102 Z1961 102),(R Z6010 u68 68),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z3382,Z7152,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z310 7),Z4667,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),(R Z5472 u127 127),(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6743 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3618,(R Z7356 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u76 Z573 76),(R Z4990 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5589 u100 100) u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u54 Z2566 54),(R Z6834 u68 68),(R u54 Z2566 54),(R u54 Z2566 54)⟩,⟨Z3863,Z7597,Z3863,Z3863⟩⟩,⟨⟨(R u71 Z745 71),Z5240,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1658,(R (R Z5756 u107 107) u115 115),Z1658,Z1658⟩,⟨Z3018,Z6954,Z3018,Z3018⟩,⟨Z4247,Z7846,Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4491 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1005 84),(R Z5384 u107 107),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2035,(R Z6362 u28 28),Z2035,Z2035⟩,⟨Z3443,Z7195,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4707 u115 115) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),Z5497,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6764 u68 68),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3666,Z7412,Z3666,Z3666⟩⟩,⟨⟨Z638,(R Z5027 u107 107),Z638,Z638⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5619 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2634 u55 55),(R Z6860 u68 68),(R Z2634 u55 55),(R Z2634 u55 55)⟩,⟨(R Z3955 u115 115),(R Z7650 u28 28),(R Z3955 u115 115),(R Z3955 u115 115)⟩⟩,⟨⟨(R u76 Z790 76),Z5275,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1715,(R Z5788 u127 127),Z1715,Z1715⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6996 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4570 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5410 u115 115),Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z6582,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3498,(R Z7254 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z450,Z4937,Z450,Z450⟩,⟨Z1336,(R (R Z5525 u93 93) u100 100),Z1336,Z1336⟩,⟨Z2423,(R Z6786 u68 68),Z2423,Z2423⟩,⟨Z3735,Z7461,Z3735,Z3735⟩⟩,⟨⟨Z681,(R Z5056 u127 127),Z681,Z681⟩,⟨Z1560,(R Z5645 u115 115),Z1560,Z1560⟩,⟨(R u120 (R u119 Z2909 119) 120),Z6888,(R u120 (R u119 Z2909 119) 120),(R u120 (R u119 Z2909 119) 120)⟩,⟨Z4094,(R Z7739 u28 28),Z4094,Z4094⟩⟩,⟨⟨(R u1 Z817 1),Z5301,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,(R Z5818 u115 115),Z1779,Z1779⟩,⟨(R (R Z3234 u61 61) u64 64),Z7045,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4318⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4618 u107 107) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,Z5436,Z1116,Z1116⟩,⟨Z2204,(R (R Z6721 u28 28) u68 68),Z2204,Z2204⟩,⟨Z3568,Z7293,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z480 76),(R Z4965 u127 127),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1378,(R (R (R Z5558 u93 93) u107 107) u127 127),Z1378,Z1378⟩,⟨(R u108 Z2491 108),(R Z6810 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3789,(R Z7528 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z705,Z5215,Z705,Z705⟩,⟨Z1633,(R Z5681 u100 100),Z1633,Z1633⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6911,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4196,Z7773,Z4196,Z4196⟩⟩,⟨⟨(R Z887 u20 20),(R Z5330 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1837,(R (R Z5856 u115 115) u127 127),Z1837,Z1837⟩,⟨Z3326,Z7102,Z3326,Z3326⟩,(R (R Z4374 u93 93) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4387 u93 93) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,(R (R Z5335 u93 93) u115 115),Z895,Z895⟩,⟨(R Z1897 u53 53),(R Z5966 u68 68),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z3341,Z7123,Z3341,Z3341⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4626,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1127 u118 118),(R (R Z5445 u100 100) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2210 u44 44),(R Z6728 u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3575,Z7313,Z3575,Z3575⟩⟩,⟨⟨Z486,(R Z4972 u93 93),Z486,Z486⟩,⟨Z1389,(R Z5566 u93 93),Z1389,Z1389⟩,⟨Z2507,(R Z6816 u68 68),Z2507,Z2507⟩,⟨Z3835,(R Z7568 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5223 u93 93) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1642,(R (R Z5688 u100 100) u115 115),Z1642,Z1642⟩,⟨(R u121 Z2955 121),Z6924,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4215,Z7788,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4450 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u20 20),(R (R Z5358 u100 100) u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R u102 Z1973 102) u118 118),Z6078,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z3412,Z7161,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z318 71),(R Z4675 u115 115),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5479 u107 107),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2336,(R Z6750 u68 68),Z2336,Z2336⟩,⟨Z3644,Z7377,Z3644,Z3644⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z4997 u100 100) u115 115),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1433,(R Z5596 u100 100),Z1433,Z1433⟩,⟨(R Z2584 u58 58),(R (R Z6843 u28 28) u68 68),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3880,Z7613,Z3880,Z3880⟩⟩,⟨⟨Z754,(R Z5248 u100 100),Z754,Z754⟩,⟨(R u1 Z1678 1),Z5766,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z3029 57),Z6969,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4506 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5391,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6422,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z3454,Z7212,Z3454,Z3454⟩⟩,⟨⟨(R u1 Z398 1),(R Z4923 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5511 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R Z6773 u68 68),Z2401,Z2401⟩,⟨Z3696,Z7427,Z3696,Z3696⟩⟩,⟨⟨(R Z651 u93 93),Z5034,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 Z1544 126),Z5626,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2674,(R Z6867 u68 68),Z2674,Z2674⟩,⟨Z4063,(R Z7690 u28 28),Z4063,Z4063⟩⟩,⟨⟨(R u76 Z797 76),(R (R Z5280 u107 107) u115 115),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1746,(R (R Z5795 u107 107) u127 127),Z1746,Z1746⟩,⟨(R u108 Z3117 108),Z7006,(R u108 Z3117 108),(R u108 Z3117 108)⟩,Z4288⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4591 u107 107),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1088,(R Z5421 u93 93),Z1088,Z1088⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6634,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3519,Z7266,Z3519,Z3519⟩⟩,⟨⟨(R Z461 u12 12),Z4945,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,(R (R Z5542 u93 93) u107 107),Z1341,Z1341⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z6793 u68 68),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3757,Z7471,Z3757,Z3757⟩⟩,⟨⟨Z687,Z5198,Z687,Z687⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5666 u100 100),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u120 Z2921 120),Z6893,(R u120 Z2921 120),(R u120 Z2921 120)⟩,⟨Z4100,(R Z7748 u28 28),Z4100,Z4100⟩⟩,⟨⟨(R u65 Z843 65),(R Z5313 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R Z5827 u127 127),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨(R u126 Z3303 126),Z7061,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4402 u93 93) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z902 84),Z5342,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u117 Z1914 117),(R Z5982 u68 68),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z3355,(R Z7135 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z290,(R Z4647 u127 127),Z290,Z290⟩,⟨(R u7 Z1137 7),(R (R Z5449 u100 100) u115 115),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6733 u68 68),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3593,(R Z7333 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R Z515 u12 12),(R Z4979 u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1393,(R (R Z5572 u93 93) u115 115),Z1393,Z1393⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6823 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3841,(R Z7588 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R u7 Z723 7),(R Z5229 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1650,(R (R Z5697 u100 100) u127 127),Z1650,Z1650⟩,⟨(R u121 Z2962 121),Z6933,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4226,Z7800,Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4467 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z945 84),Z5374,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),Z6146,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3422,Z7181,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z327 71),Z4688,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1225 84),(R Z5483 u115 115),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2346 u125 125),(R (R Z6754 u28 28) u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3651,Z7398,Z3651,Z3651⟩⟩,⟨⟨Z609,Z5014,Z609,Z609⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5610,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2607 u118 118),(R Z6849 u68 68),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3885,Z7621,Z3885,Z3885⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5252 u100 100),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u65 Z1695 65),Z5772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z3033 57),Z6980,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4510 u100 100) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z5397,(R u84 (R Z1021 u68 68) 84),(R u84 (R Z1021 u68 68) 84)⟩,⟨(R u57 Z2086 57),Z6506,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3470,Z7222,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z422 65),(R Z4928 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5515 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2405,(R Z6779 u68 68),Z2405,Z2405⟩,⟨Z3712,Z7442,Z3712,Z3712⟩⟩,⟨⟨Z657,Z5040,Z657,Z657⟩,⟨Z1553,Z5632,Z1553,Z1553⟩,⟨(R u120 (R u84 Z2705 84) 120),(R Z6875 u68 68),(R u120 (R u84 Z2705 84) 120),(R u120 (R u84 Z2705 84) 120)⟩,⟨Z4082,Z7707,Z4082,Z4082⟩⟩,⟨⟨(R u76 Z801 76),Z5286,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1762 u100 100),(R (R Z5802 u107 107) u115 115),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z3203 126),Z7019,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4295 u115 115)⟩⟩,⟨⟨⟨Z194,(R Z4596 u107 107),Z194,Z194⟩,⟨Z1103,(R Z5425 u93 93),Z1103,Z1103⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6713 u68 68),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3545,Z7273,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z469 76),(R Z4952 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1364 u28 28),(R Z5549 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6797 u68 68),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3762,(R Z7491 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z696,(R Z5207 u127 127),Z696,Z696⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5672 u100 100) u107 107),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u120 (R Z2930 u118 118) 120),Z6898,(R u120 (R Z2930 u118 118) 120),(R u120 (R Z2930 u118 118) 120)⟩,⟨Z4114,(R Z7754 u28 28),Z4114,Z4114⟩⟩,⟨⟨(R u65 Z854 65),(R Z5318 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,(R Z5838 u115 115),Z1822,Z1822⟩,⟨Z3317,Z7077,Z3317,Z3317⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4422 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z906 84),Z5346,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u102 Z1955 102),(R Z5998 u68 68),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3373,Z7145,Z3373,Z3373⟩⟩,⟨⟨Z294,(R Z4654 u115 115),Z294,Z294⟩,⟨Z1182,Z5465,Z1182,Z1182⟩,⟨Z2295,(R Z6740 u68 68),Z2295,Z2295⟩,⟨Z3614,Z7346,Z3614,Z3614⟩⟩,⟨⟨(R u76 Z522 76),Z4984,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u84 Z1425 84),(R (R (R Z5580 u93 93) u115 115) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6831 u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3860,(R Z7592 u28 28),Z3860,Z3860⟩⟩,⟨⟨(R u71 Z739 71),Z5237,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1655,(R Z5753 u107 107),Z1655,Z1655⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6940,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4234 u115 115),Z7824,(R Z4234 u115 115),(R Z4234 u115 115)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4486 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1000 84),(R Z5381 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1992 7),Z6266,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3428,Z7191,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z364 71),(R Z4703 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z5489 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6759 u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3661,Z7404,Z3661,Z3661⟩⟩,⟨⟨Z626,(R Z5022 u107 107),Z626,Z626⟩,⟨Z1464,(R Z5616 u127 127),Z1464,Z1464⟩,⟨Z2616,(R Z6856 u68 68),Z2616,Z2616⟩,⟨(R Z3927 u100 100),(R Z7645 u28 28),(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩,⟨⟨(R u76 Z785 76),(R Z5268 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1706,(R Z5778 u127 127),Z1706,Z1706⟩,⟨Z3071,Z6990,Z3071,Z3071⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨Z88,Z4558,Z88,Z88⟩,⟨(R u117 Z1056 117),(R Z5403 u115 115),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2099 57),(R Z6542 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3475,(R Z7249 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z436,(R Z4932 u115 115),Z436,Z436⟩,⟨Z1319,(R (R Z5522 u93 93) u100 100),Z1319,Z1319⟩,⟨Z2411,(R (R Z6783 u28 28) u68 68),Z2411,Z2411⟩,⟨Z3719,(R Z7450 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5046 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1557,(R Z5638 u115 115),Z1557,Z1557⟩,⟨(R u119 (R u117 Z2761 117) 119),Z6885,(R u119 (R u117 Z2761 117) 119),(R u119 (R u117 Z2761 117) 119)⟩,⟨(R Z4088 u107 107),Z7725,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨Z808,(R Z5293 u115 115),Z808,Z808⟩,⟨Z1770,(R (R (R Z5810 u107 107) u115 115) u127 127),Z1770,Z1770⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),Z7029,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4603 u107 107) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5433,Z1108,Z1108⟩,⟨Z2187,(R Z6718 u68 68),Z2187,Z2187⟩,⟨Z3563,Z7284,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z477 76),Z4958,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1374,(R (R Z5553 u93 93) u107 107),Z1374,Z1374⟩,⟨(R u108 Z2485 108),(R Z6807 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3784,Z7520,Z3784,Z3784⟩⟩,⟨⟨Z702,Z5212,Z702,Z702⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5678 u100 100) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2945 57),Z6906,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4190,(R Z7766 u28 28),Z4190,Z4190⟩⟩,⟨⟨Z873,(R Z5326 u127 127),Z873,Z873⟩,⟨Z1830,(R (R Z5846 u115 115) u127 127),Z1830,Z1830⟩,⟨Z3321,(R Z7097 u28 28),Z3321,Z3321⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4436 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z915,(R (R Z5354 u100 100) u107 107),Z915,Z915⟩,⟨(R u102 Z1963 102),(R Z6018 u68 68),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z3384,Z7153,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z314 7),(R Z4670 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z5473 u107 107),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6745 u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3619,(R Z7357 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z4993 u100 100) u107 107),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u84 Z1429 84),(R Z5590 u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u54 Z2567 54),(R Z6837 u68 68),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3864,Z7602,Z3864,Z3864⟩⟩,⟨⟨(R u71 Z746 71),Z5241,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R Z5759 u107 107),Z1659,Z1659⟩,⟨(R u57 Z3019 57),Z6957,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4492 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),(R (R Z5385 u107 107) u115 115),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z2052 u8 8) u38 38),Z6374,(R (R Z2052 u8 8) u38 38),(R (R Z2052 u8 8) u38 38)⟩,⟨Z3445,Z7197,Z3445,Z3445⟩⟩,⟨⟨(R Z386 u68 68),(R Z4730 u127 127),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1250 57),(R Z5498 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2390 126),(R Z6766 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3670,(R Z7413 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5028 u107 107) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5620 u107 107) u115 115),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2635 u55 55),(R Z6861 u68 68),(R Z2635 u55 55),(R Z2635 u55 55)⟩,⟨Z4054,Z7657,Z4054,Z4054⟩⟩,⟨⟨(R u76 Z791 76),(R Z5276 u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1726,(R Z5789 u107 107),Z1726,Z1726⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6998 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4571 u115 115),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R (R Z5411 u115 115) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z6602,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3500,(R Z7255 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z457,Z4939,Z457,Z457⟩,⟨Z1337,(R (R Z5526 u93 93) u100 100),Z1337,Z1337⟩,⟨Z2431,(R Z6787 u68 68),Z2431,Z2431⟩,⟨Z3737,Z7463,Z3737,Z3737⟩⟩,⟨⟨Z682,Z5193,Z682,Z682⟩,⟨Z1564,(R (R Z5646 u115 115) u127 127),Z1564,Z1564⟩,⟨(R u120 (R u119 Z2910 119) 120),Z6889,(R u120 (R u119 Z2910 119) 120),(R u120 (R u119 Z2910 119) 120)⟩,⟨Z4095,(R Z7741 u28 28),Z4095,Z4095⟩⟩,⟨⟨(R u1 Z823 1),(R Z5302 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1787,Z5821,Z1787,Z1787⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z7046,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,Z4319⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4620 u107 107) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,Z5437,Z1119,Z1119⟩,⟨Z2206,(R Z6723 u68 68),Z2206,Z2206⟩,⟨Z3569,Z7295,Z3569,Z3569⟩⟩,⟨⟨(R u76 Z481 76),(R Z4966 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1379,(R Z5559 u93 93),Z1379,Z1379⟩,⟨(R u108 Z2497 108),(R Z6811 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3800,(R Z7529 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u7 Z707 7),Z5216,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1635,(R (R Z5682 u100 100) u115 115),Z1635,Z1635⟩,⟨(R u121 Z2949 121),Z6912,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4198 u93 93),Z7774,(R Z4198 u93 93),(R Z4198 u93 93)⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z5331 u93 93) u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1839 u44 44),(R Z5862 u127 127),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z3327,Z7105,Z3327,Z3327⟩,(R (R Z4375 u93 93) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27573 ok27573)
