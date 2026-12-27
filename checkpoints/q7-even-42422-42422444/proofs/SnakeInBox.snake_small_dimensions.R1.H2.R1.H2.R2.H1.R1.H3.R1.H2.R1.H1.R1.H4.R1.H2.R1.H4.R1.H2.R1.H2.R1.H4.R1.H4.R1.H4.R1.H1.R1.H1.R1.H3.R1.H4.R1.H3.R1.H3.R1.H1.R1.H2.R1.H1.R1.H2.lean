import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s26555 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774704904257503260) (lf 155653) (lf 155653)) (node (lf 8707655931444491223180) (lf 131948912263226) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586587) (lf 1130534361910591562) (lf 6107586587) (lf 6107586587)) (lf 3309861)) (node (node (lf 2214731789) (lf 8855464061865049227292) (lf 2214731789) (lf 2214731789)) (node (lf 1107986125593821334) (lf 1035945568885227606) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076870068535266394310) (lf 12751192084) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211615)) (node (node (lf 103914386186381) (lf 1026915280154820652) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543875) (lf 1130534357481406472) (lf 15369543875) (lf 15369543875)) (node (lf 132507192074417) (lf 114360618450986) (lf 132507192074417) (lf 132507192074417)) (lf 94565113888779)) (node (node (lf 15369347237) (lf 1080963973643714614) (lf 15369347237) (lf 15369347237)) (node (lf 129756332376260) (lf 1130534359092019232) (lf 129756332376260) (lf 129756332376260)) (lf 7986864191) (lf 7084360455804573614104))) (node (node (node (lf 1409359877) (lf 7084369465202851627036) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446959) (lf 900825485033406528) (lf 62126769446959) (lf 62126769446959)) (node (lf 1827030) (lf 7674566185375712411656) (lf 1827030) (lf 1827030)) (lf 3309873)) (node (node (lf 12013723795) (lf 7379517379178834346028) (lf 12013723795) (lf 12013723795)) (node (lf 35738356244535) (lf 126450683084890) (lf 35738356244535) (lf 35738356244535)) (node (lf 132506789388489) (lf 96767089967126) (lf 132506789388489) (lf 132506789388489)) (lf 3391851)) (node (node (lf 1827007) (lf 963869282075623476) (lf 1827007) (lf 1827007)) (node (lf 98531217785703672605851654) (lf 137999446966292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 114362363281476) (lf 811059) (lf 811059)) (lf 6040272907)) (node (node (lf 12282290339) (lf 9150485880549023481910) (lf 12282290339) (lf 12282290339)) (node (lf 62127843434569) (lf 1130511269750145062) (lf 62127843434569) (lf 62127843434569)) (lf 3260675) (lf 8486322012608304431128))) (node (node (node (lf 73735) (lf 1080949679992553500) (lf 73735) (lf 73735)) (node (lf 3691421747) (lf 1035933474257371200) (lf 3691421747) (lf 3691421747)) (node (lf 15369789603) (lf 9395404812) (lf 15369789603) (lf 15369789603)) (lf 3522875)) (node (node (lf 100615582834835) (lf 1116987273641410604) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115691421857) (lf 1080989262411497568) (lf 106115691421857) (lf 106115691421857)) (node (lf 1974509) (lf 108861986488346) (lf 1974509) (lf 1974509)) (lf 3408249)) (node (node (lf 1335331) (lf 8486403092794760036404) (lf 1335331) (lf 1335331)) (node (lf 1477220814650114056) (lf 1130512368188047382) (lf 1477220814650114056) (lf 1477220814650114056)) (lf 8121147495) (lf 6443188235)) (node (node (lf 1044931881714614408) (lf 1080963973644025910) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728707) (lf 16845766704) (lf 1728707) (lf 1728707)) (lf 3244301) (lf 900803494398197784))) (node (node (node (lf 352267) (lf 8412679153700431380508) (lf 352267) (lf 352267)) (node (lf 103915996995749) (lf 1026930672914874440) (lf 103915996995749) (lf 103915996995749)) (node (lf 1062975421309026468) (lf 15570403340) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457353)) (node (node (lf 1269787) (lf 8486466138791496826924) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1130480481410842632) (lf 13356277955) (lf 13356277955)) (node (lf 7449960527) (lf 108862657576996) (lf 7449960527) (lf 7449960527)) (lf 810731499300257799)) (node (node (lf 1351717) (lf 98963160825908) (lf 1351717) (lf 1351717)) (node (lf 15638012041) (lf 1130517866014703642) (lf 15638012041) (lf 15638012041)) (lf 2039929) (lf 702645111196188696)) (node (node (lf 1400994) (lf 1080969471201902650) (lf 1400994) (lf 1400994)) (node (lf 14967038103) (lf 1130512370872401982) (lf 14967038103) (lf 14967038103)) (lf 3277079) (lf 1026904284635856920)))) (node (node (node (node (lf 286739) (lf 8855211860285916020764) (lf 286739) (lf 286739)) (node (lf 3288719403) (lf 7114326074) (lf 3288719403) (lf 3288719403)) (node (lf 794715) (lf 138004280361054) (lf 794715) (lf 794715)) (lf 3260711)) (node (node (lf 3288473609) (lf 810742494819418156) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814629418) (lf 1026938369496318038) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 9076870068535266164902) (lf 14898937876) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795)) (node (node (lf 846764701413228684) (lf 1080958476085968940) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 13490495621) (lf 1130493675819008012) (lf 13490495621) (lf 13490495621)) (node (lf 141303419314385) (lf 108863462883376) (lf 141303419314385) (lf 141303419314385)) (lf 900818886352863239)) (node (node (lf 99517413499013) (lf 864791190053584950) (lf 99517413499013) (lf 99517413499013)) (node (lf 129756332327052) (lf 16845668388) (lf 129756332327052) (lf 129756332327052)) (lf 210014640521278) (lf 810731502253277208))) (node (node (node (lf 2483134469) (lf 819740900531290140) (lf 2483134469) (lf 2483134469)) (node (lf 62126769446929) (lf 963875879414054976) (lf 62126769446929) (lf 62126769446929)) (node (lf 6510223393) (lf 91268592222216) (lf 6510223393) (lf 6510223393)) (lf 3473717)) (node (node (lf 15944596496403) (lf 8412535047308448284716) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362592311) (lf 1035953265466703962) (lf 4362592311) (lf 4362592311)) (node (lf 136905372803273) (lf 114359276273686) (lf 136905372803273) (lf 136905372803273)) (lf 3375473)) (node (node (lf 53328528777241) (lf 1035926877187293236) (lf 53328528777241) (lf 53328528777241)) (node (lf 117661167575234) (lf 138000520839188) (lf 117661167575234) (lf 117661167575234)) (node (lf 2023651) (lf 111063962566726) (lf 2023651) (lf 2023651)) (lf 7114014731)) (node (node (lf 126456052375714) (lf 8486466144289054965814) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396716465226540187664) (lf 1130525563401519142) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3449251) (lf 900803493190123544))) (node (node (node (lf 1122313) (lf 864776896805077020) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 8486529200181396406336) (lf 3959873587) (lf 3959873587)) (node (lf 1876069) (lf 6272568601973985820684) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 963870386017198226) (lf 8412580083304722071596) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 869299194305052832) (lf 131948912394336) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1941677) (lf 90170691190816) (lf 1941677) (lf 1941677)) (lf 3506553)) (node (node (lf 3422871587) (lf 8412679166894570913844) (lf 3422871587) (lf 3422871587)) (node (lf 110514274869385) (lf 138004279771158) (lf 110514274869385) (lf 110514274869385)) (lf 974935) (lf 125351037239303)) (node (node (lf 1400875) (lf 8855464076158700388406) (lf 1400875) (lf 1400875)) (node (lf 1720516) (lf 1130517867491098672) (lf 1720516) (lf 1720516)) (lf 3162383) (lf 963853889181499416))) (node (node (node (lf 9887580933094851559428) (lf 85768350154780) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103366241173668) (lf 1026930672914923592) (lf 103366241173668) (lf 103366241173668)) (node (lf 13208400242012121219142) (lf 855768595756695572) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3260747)) (node (node (lf 10404368996933625331722) (lf 94564443177004) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13624729795) (lf 1130491476527284232) (lf 13624729795) (lf 13624729795)) (node (lf 16108085478) (lf 96768163708966) (lf 16108085478) (lf 16108085478)) (lf 85765799510027)) (node (node (lf 55528894341157) (lf 8855464075059188760628) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 1130493677161185312) (lf 58829979607107) (lf 58829979607107)) (lf 3080313) (lf 8855139800492854706200)) (node (node (lf 24741897609229) (lf 1035937872303685690) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761481) (lf 138004280098878) (lf 1761481) (lf 1761481)) (lf 3490073) (lf 1116976278525444120)))) (node (node (node (node (lf 1335429) (lf 7379508363183486566428) (lf 1335429) (lf 1335429)) (node (lf 3154468903) (lf 125351439925306) (lf 3154468903) (lf 3154468903)) (node (lf 1826911) (lf 6272523563778688778248) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 5436219409) (lf 810742496966901804) (lf 5436219409) (lf 5436219409)) (node (lf 11584834533905444192282) (lf 1117010363385905238) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 128108608659657) (lf 1071978764487606292) (lf 128108608659657) (lf 128108608659657)) (lf 3457381)) (node (node (lf 1319063) (lf 7379517383576880857140) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 16845471756) (lf 1630279) (lf 1630279)) (node (lf 9445818464107210014896) (lf 107764890763326) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1026919677798285319)) (node (node (lf 1368103) (lf 864791191127326774) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 1130514568150859812) (lf 7449747535) (lf 7449747535)) (lf 17248952513) (lf 9150395792063801491480))) (node (node (node (lf 4630814725) (lf 8855256896282189807644) (lf 4630814725) (lf 4630814725)) (node (lf 91882494649641645491191824) (lf 963875880487796800) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 7181475939) (lf 104462731952136) (lf 7181475939) (lf 7181475939)) (lf 3424567)) (node (node (lf 29139004465157) (lf 864785690750566444) (lf 29139004465157) (lf 29139004465157)) (node (lf 11732417495893935570990) (lf 126450951569498) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 9150666052579048063176) (lf 7453376400973216923670) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3482023)) (node (node (lf 10625612834976674545680) (lf 7896071253637961613364) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 126458200121538) (lf 1130491477466808342) (lf 126458200121538) (lf 126458200121538)) (node (lf 2056403) (lf 130855172161606) (lf 2056403) (lf 2056403)) (lf 1026926274868150283)) (node (node (lf 11879637129) (lf 1026920777310224438) (lf 11879637129) (lf 11879637129)) (node (lf 16107839688) (lf 16845717546) (lf 16107839688) (lf 16107839688)) (lf 3383707) (lf 83569997725720))) (node (node (node (lf 79791760533807327459983364) (lf 8855301932278463594524) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388643) (lf 1035933474525855808) (lf 12282388643) (lf 12282388643)) (node (lf 1603336999258325028) (lf 7305604284502109274124) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3547567)) (node (node (lf 18143619768329) (lf 900814489514475564) (lf 18143619768329) (lf 18143619768329)) (node (lf 1153027620231053472) (lf 8855473108646722584676) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 62129856929871) (lf 108862389141536) (lf 62129856929871) (lf 62129856929871)) (lf 3416479)) (node (node (lf 12013838499) (lf 98962489688116) (lf 12013838499) (lf 12013838499)) (node (lf 13490512009) (lf 1130494776270176282) (lf 13490512009) (lf 13490512009)) (lf 7986667575) (lf 125351439925259)) (node (node (lf 58827831861283) (lf 1080963973644107830) (lf 58827831861283) (lf 58827831861283)) (node (lf 52232641372183) (lf 16845881406) (lf 52232641372183) (lf 52232641372183)) (lf 3293455) (lf 963853890255241240))) (node (node (node (lf 11611119757) (lf 1080949679992815644) (lf 11611119757) (lf 11611119757)) (node (lf 34638307581975) (lf 1117002666804510792) (lf 34638307581975) (lf 34638307581975)) (node (lf 128108608643239) (lf 891800691847462932) (lf 128108608643239) (lf 128108608643239)) (lf 3244369)) (node (node (lf 1286173) (lf 1080958476085837868) (lf 1286173) (lf 1286173)) (node (lf 15235375299) (lf 1130500272620437512) (lf 15235375299) (lf 15235375299)) (node (lf 16108085478) (lf 111061815083046) (lf 16108085478) (lf 16108085478)) (lf 810742494416699403)) (node (node (lf 11611185315) (lf 864791188308705334) (lf 11611185315) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 16845635616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140754200477928) (lf 7379472332187444281368)) (node (node (lf 1351104630041640972) (lf 117654187327546) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 2040009) (lf 1130514570432561222) (lf 2040009) (lf 2040009)) (lf 3277083) (lf 1035911484293300248)))) (node (node (node (node (lf 1597603) (lf 8412526031313100505116) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 131948912394298) (lf 7449468967) (lf 7449468967)) (node (lf 6510338127) (lf 82472499068936) (lf 6510338127) (lf 6510338127)) (lf 3457325)) (node (node (lf 5570207763) (lf 8855247897879028072492) (lf 5570207763) (lf 5570207763)) (node (lf 12685058221) (lf 1035945569153761366) (lf 12685058221) (lf 12685058221)) (node (lf 16175145191) (lf 6493992586751244533782) (lf 16175145191) (lf 16175145191)) (lf 3408231)) (node (node (lf 1564827) (lf 8412535051706494795828) (lf 1564827) (lf 1564827)) (node (lf 56630687899719) (lf 1130525561656688652) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445818463007429755056) (lf 122058542137406) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 100062001020935)) (node (node (lf 10847144907794593103878) (lf 900819987475267638) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 1130496976098770982) (lf 6375989319) (lf 6375989319)) (lf 3195139) (lf 7896026202248525037592))) (node (node (node (lf 11074117765) (lf 85767947239452) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607917) (lf 105560230543424) (lf 132504104607917) (lf 132504104607917)) (node (lf 6913024035) (lf 114358336749576) (lf 6913024035) (lf 6913024035)) (lf 3391803)) (node (node (lf 10256632912558071889926) (lf 1026915279751823404) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35738356162593) (lf 136347495776346) (lf 35738356162593) (lf 35738356162593)) (node (lf 1630363545428901930) (lf 7305631313796454940698) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424627)) (node (node (lf 12953329821) (lf 8486367063997741006900) (lf 12953329821) (lf 12953329821)) (node (lf 44535120453641) (lf 1130500273559961622) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 15571075166) (lf 1728691) (lf 1728691)) (lf 1080969471201902603)) (node (node (lf 15637717129) (lf 1116992771199811638) (lf 15637717129) (lf 15637717129)) (node (lf 5839151123) (lf 1130517867088445482) (lf 5839151123) (lf 5839151123)) (lf 3260681) (lf 8412580072309605793816))) (node (node (node (lf 13490004101) (lf 900805694495195164) (lf 13490004101) (lf 13490004101)) (node (lf 29140480991253) (lf 9150666030031676768320) (lf 29140480991253) (lf 29140480991253)) (node (lf 130307766132933) (lf 96766418878476) (lf 130307766132933) (lf 130307766132933)) (lf 3162439)) (node (node (lf 88520954929289) (lf 8855337969871575646252) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033730115) (lf 1080990361923174502) (lf 5033730115) (lf 5033730115)) (node (lf 7584210991) (lf 1044939577892519968) (lf 7584210991) (lf 7584210991)) (lf 3441023)) (node (node (lf 15235080355) (lf 1080962874132348980) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1130507970409906202) (lf 13490495625) (lf 13490495625)) (lf 16577781975) (lf 702645108646051864)) (node (node (lf 90068884532267569981440010) (lf 105559559241786) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14967038163) (lf 16846143582) (lf 14967038163) (lf 14967038163)) (lf 3277077) (lf 1035911484024766488))) (node (node (node (lf 385035) (lf 85769021292572) (lf 385035) (lf 385035)) (node (lf 105015642742935) (lf 1080973869248757832) (lf 105015642742935) (lf 105015642742935)) (node (lf 131407143526567) (lf 11140382740) (lf 131407143526567) (lf 131407143526567)) (lf 3424599)) (node (node (lf 15944730714125) (lf 94565114314796) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459205866317692932) (lf 1130514566271811592) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 202317723713616) (lf 130853024677926) (lf 202317723713616) (lf 202317723713616)) (lf 963864884028997639)) (node (node (lf 125905692565667) (lf 100062001053750) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713357) (lf 1130514567882424352) (lf 13624713357) (lf 13624713357)) (lf 2105581) (lf 8486276976612030644248)) (node (node (lf 103915460059277) (lf 6443188282) (lf 103915460059277) (lf 103915460059277)) (node (lf 136353804779672) (lf 1130534361642156102) (lf 136353804779672) (lf 136353804779672)) (lf 3211553) (lf 7084324429206577840156))))) (node (node (node (node (node (lf 286725) (lf 8412490002516081475612) (lf 286725) (lf 286725)) (node (lf 8707709976289488486540) (lf 136347495645242) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107521051) (lf 1130525566220091472) (lf 6107521051) (lf 6107521051)) (lf 3162407)) (node (node (lf 3288473613) (lf 1035913683316555804) (lf 3288473613) (lf 3288473613)) (node (lf 1107989974220062870) (lf 117654858448982) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076870068535266394278) (lf 13153894420) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277151)) (node (node (lf 103914654638221) (lf 8855464070661142249516) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646789) (lf 1130485979237498892) (lf 1646789) (lf 1646789)) (node (lf 132507191877809) (lf 122057199960106) (lf 132507191877809) (lf 132507191877809)) (lf 819754091852234763)) (node (node (lf 12148056197) (lf 1116992771199549494) (lf 12148056197) (lf 12148056197)) (node (lf 114362766885004) (lf 1130494776941264932) (lf 114362766885004) (lf 114362766885004)) (lf 7449862207) (lf 7379508360984463310872))) (node (node (node (lf 2483101701) (lf 7379517370382741323804) (lf 2483101701) (lf 2483101701)) (node (lf 35737416605713) (lf 8486403099391829803072) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510338129) (lf 6272631650169745866760) (lf 6510338129) (lf 6510338129)) (lf 3375413)) (node (node (lf 14161207443) (lf 7896026213243641315372) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244527) (lf 7114326106) (lf 35738356244527) (lf 35738356244527)) (node (lf 16175145189) (lf 104463671476246) (lf 16175145189) (lf 16175145189)) (lf 3441003)) (node (node (lf 999903581619568790) (lf 98962086772788) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 98531217821735768159698950) (lf 137999715434516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 679987) (lf 122058944790596) (lf 679987) (lf 679987)) (lf 6442926087)) (node (node (lf 15503515811) (lf 963870381855916086) (lf 15503515811) (lf 15503515811)) (node (lf 62128917192777) (lf 1130512369261789222) (lf 62128917192777) (lf 62128917192777)) (lf 3293443) (lf 819738702179123224))) (node (node (node (lf 188423) (lf 7379562406379015110684) (lf 188423) (lf 188423)) (node (lf 3959857203) (lf 105560230592576) (lf 3959857203) (lf 3959857203)) (node (lf 15504007363) (lf 855760899175251980) (lf 15504007363) (lf 15504007363)) (lf 3309887)) (node (node (lf 12282175639) (lf 7379562415175108132908) (lf 12282175639) (lf 12282175639)) (node (lf 106115691323553) (lf 1117018059967332448) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175177901) (lf 114359544709146) (lf 16175177901) (lf 16175177901)) (lf 3424633)) (node (node (lf 2617548835) (lf 8855337974269622157364) (lf 2617548835) (lf 2617548835)) (node (lf 114912455614661) (lf 1130514567211335702) (lf 114912455614661) (lf 114912455614661)) (lf 8121147479) (lf 125351037190155)) (node (node (lf 127554490237064) (lf 1116992771199860790) (lf 127554490237064) (lf 127554490237064)) (node (lf 1728659) (lf 1130507971886301232) (lf 1728659) (lf 1728659)) (lf 3260685) (lf 900803494800850968))) (node (node (node (lf 614411) (lf 8486466129995403804700) (lf 614411) (lf 614411)) (node (lf 103366241173668) (lf 109958277054536) (lf 103366241173668) (lf 103366241173668)) (node (lf 1062977070777794724) (lf 8191210129628363997196) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3490121)) (node (node (lf 50031738724379) (lf 963864885371519020) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624713411) (lf 137997836255240) (lf 13624713411) (lf 13624713411)) (node (lf 7449960495) (lf 114360215797796) (lf 7449960495) (lf 7449960495)) (lf 810731499300257803)) (node (node (lf 55528357404707) (lf 1080962874132398132) (lf 55528357404707) (lf 55528357404707)) (node (lf 8560226109437932765320) (lf 1130525562596212762) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 25233924214) (lf 8412417942723020161048)) (node (node (lf 1417261) (lf 1116998268757737530) (lf 1417261) (lf 1417261)) (node (lf 14430036119) (lf 1130514569895690302) (lf 14430036119) (lf 14430036119)) (lf 3293463) (lf 1035911484024815640)))) (node (node (node (node (lf 548883) (lf 6715425576528734748700) (lf 548883) (lf 548883)) (node (lf 3288719399) (lf 131948912312378) (lf 3288719399) (lf 3288719399)) (node (lf 745501) (lf 1130534363252768862) (lf 745501) (lf 745501)) (lf 3309863)) (node (node (lf 5435957257) (lf 7084360466799689891884) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814629402) (lf 1035945568885276758) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9076870067985174806694) (lf 1900564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)) (node (node (lf 103364630364300) (lf 9150666019036560490540) (lf 103364630364300) (lf 103364630364300)) (node (lf 1876165) (lf 1130494775330652172) (lf 1876165) (lf 1876165)) (node (lf 132506789224625) (lf 114361021104176) (lf 132506789224625) (lf 132506789224625)) (lf 98962086723595)) (node (node (lf 125906229502117) (lf 864791190456238134) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465227) (lf 1130507971080994852) (lf 5436465227) (lf 5436465227)) (lf 1720439936224313406) (lf 8412526029114077249560))) (node (node (node (lf 4630618117) (lf 8412535038512355262492) (lf 4630618117) (lf 4630618117)) (node (lf 11215908654132681342992) (lf 963875879816708160) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1585320401457250336) (lf 6494019600652427411464) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522869)) (node (node (lf 29138736029715) (lf 8486322023603420708908) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228341815) (lf 125351439925338) (lf 4228341815) (lf 4228341815)) (node (lf 16712081641) (lf 122055857782806) (lf 16712081641) (lf 16712081641)) (lf 3408241)) (node (node (lf 53330676293661) (lf 1080962874132086836) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457260597442) (lf 138001460477972) (lf 126457260597442) (lf 126457260597442)) (node (lf 2023635) (lf 114362497499206) (lf 2023635) (lf 2023635)) (lf 131948912001035)) (node (node (lf 11879637157) (lf 963870382929657910) (lf 11879637157) (lf 11879637157)) (node (lf 12396716473473078771728) (lf 138004279902246) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3482023) (lf 83568923983896))) (node (node (node (lf 13745036271621) (lf 8412580074508629049372) (lf 13745036271621) (lf 13745036271621)) (node (lf 12282405043) (lf 1026926275271098432) (lf 12282405043) (lf 12282405043)) (node (lf 55531981545509) (lf 6493929530858903093260) (lf 55531981545509) (lf 55531981545509)) (lf 3440961)) (node (node (lf 1253401) (lf 864785693569187884) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151792) (lf 136347495776352) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1957999) (lf 91270202834976) (lf 1957999) (lf 1957999)) (lf 3539321)) (node (node (lf 6644129827) (lf 8486466143189543338036) (lf 6644129827) (lf 6644129827)) (node (lf 14027399367) (lf 1130534358420930582) (lf 14027399367) (lf 14027399367)) (lf 974903) (lf 126450683084811)) (node (node (lf 58827026571307) (lf 1035927976967716918) (lf 58827026571307) (lf 58827026571307)) (node (lf 1761367) (lf 1130525564072607792) (lf 1761367) (lf 1761367)) (lf 3211535) (lf 963853889584152600))) (node (node (node (lf 9887652990688889487364) (lf 1026906483659063324) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12617949348) (lf 1035937872303882312) (lf 12617949348) (lf 12617949348)) (node (lf 13208400242012121219110) (lf 891797393312530452) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342667)) (node (node (lf 10404369013426299748362) (lf 1026915279752085548) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14161600707) (lf 1130493675550572552) (lf 14161600707) (lf 14161600707)) (node (lf 16108085478) (lf 104464745218086) (lf 16108085478) (lf 16108085478)) (lf 85768349646855)) (node (node (lf 55528357404677) (lf 8855473082258443518004) (lf 55528357404677) (lf 55528357404677)) (node (lf 12175256455500754599946) (lf 1130494776672829472) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 17249018103) (lf 6641602569237720039448)) (node (node (lf 26941055082509) (lf 109958276907066) (lf 26941055082509) (lf 26941055082509)) (node (lf 2040023) (lf 1130534361105285182) (lf 2040023) (lf 2040023)) (lf 3162395) (lf 8486529178191163850776)))) (node (node (node (node (lf 1597573) (lf 7896017197248293535772) (lf 1597573) (lf 1597573)) (node (lf 4228243499) (lf 1080989262411497530) (lf 4228243499) (lf 4228243499)) (node (lf 53332690034775) (lf 6493884492663606050824) (lf 53332690034775) (lf 53332690034775)) (lf 3260715)) (node (node (lf 1204243) (lf 810742497369554988) (lf 1204243) (lf 1204243)) (node (lf 12953559221) (lf 8486529212276024311894) (lf 12953559221) (lf 12953559221)) (node (lf 15638257893) (lf 84672461881366) (lf 15638257893) (lf 15638257893)) (lf 3506533)) (node (node (lf 1564833) (lf 7896026217641687826484) (lf 1564833) (lf 1564833)) (node (lf 47833655337027) (lf 1130507969470382092) (lf 47833655337027) (lf 47833655337027)) (node (lf 8892402629997261095088) (lf 108864402407486) (lf 8892402629997261095088) (lf 8892402629997261095088)) (lf 1026919677798285323)) (node (node (lf 56628540137507) (lf 8855301946572114755638) (lf 56628540137507) (lf 56628540137507)) (node (lf 5302214727) (lf 1130525563267301412) (lf 5302214727) (lf 5302214727)) (lf 141303889133760) (lf 819738698957897752))) (node (node (node (lf 9463472261) (lf 864776894657544220) (lf 9463472261) (lf 9463472261)) (node (lf 11216124835161333678096) (lf 105559559454784) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6778806339) (lf 107761266884616) (lf 6778806339) (lf 6778806339)) (lf 3506487)) (node (node (lf 10182728842672787832836) (lf 900814488306401324) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953575607) (lf 1080990361923141722) (lf 12953575607) (lf 12953575607)) (node (lf 61030076604459) (lf 8191246163922941165590) (lf 61030076604459) (lf 61030076604459)) (lf 3539313)) (node (node (lf 10625756950164750401552) (lf 864790090541957172) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1646665) (lf 1130493676490096662) (lf 1646665) (lf 1646665)) (node (lf 2056371) (lf 114362765934666) (lf 2056371) (lf 2056371)) (lf 1035933474257108999)) (node (node (lf 15637815463) (lf 1035927976699183158) (lf 15637815463) (lf 15637815463)) (node (lf 1728595) (lf 1130507971483648042) (lf 1728595) (lf 1728595)) (lf 3178761) (lf 7896071238244798824472))) (node (node (node (lf 9740205138888510980100) (lf 900805693421453340) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 8855473088855513284672) (lf 12282388627) (lf 12282388627)) (node (lf 1603336999258325028) (lf 7010483400919983849484) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178821)) (node (node (lf 18143619751945) (lf 900814489917128748) (lf 18143619751945) (lf 18143619751945)) (node (lf 1153027620096835744) (lf 1080989262411546724) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 7584211047) (lf 114359947362336) (lf 7584211047) (lf 7584211047)) (lf 3359103)) (node (node (lf 15235063971) (lf 1026919677798596660) (lf 15235063971) (lf 15235063971)) (node (lf 14027399365) (lf 1130496975293464602) (lf 14027399365) (lf 14027399365)) (lf 16712130791) (lf 6346382606463792283672)) (node (node (lf 90067113590792198824411146) (lf 900825483422728250) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12618104422856248672326) (lf 16845946950) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326223) (lf 8855401009271242670104))) (node (node (node (lf 94568470126724) (lf 1116978477548650524) (lf 94568470126724) (lf 94568470126724)) (node (lf 11437512784544503578662) (lf 8855464086054305038408) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 131407277777095) (lf 765702099425329172) (lf 131407277777095) (lf 131407277777095)) (lf 3260753)) (node (node (lf 18143888236565) (lf 1116987273641672748) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 16845438984) (lf 1613893) (lf 1613893)) (node (lf 1958118) (lf 114360350015526) (lf 1958118) (lf 1958118)) (lf 94561892663303)) (node (node (lf 12148056227) (lf 900819985864540214) (lf 12148056227) (lf 12148056227)) (node (lf 1663170) (lf 1130507970812559392) (lf 1663170) (lf 1663170)) (lf 2105595) (lf 774702704831594520)) (node (node (lf 97318390292645) (lf 1026938369496236090) (lf 97318390292645) (lf 97318390292645)) (node (lf 1646745) (lf 1130517868967493702) (lf 1646745) (lf 1646745)) (lf 3293467) (lf 8855473066865280729112)))) (node (node (node (node (lf 106663500726404) (lf 8486313007608072929308) (lf 106663500726404) (lf 106663500726404)) (node (lf 7449600047) (lf 136347495776314) (lf 7449600047) (lf 7449600047)) (node (lf 6376087639) (lf 7305586267904576503816) (lf 6376087639) (lf 6376087639)) (lf 3178801)) (node (node (lf 1812127763) (lf 9150395803058917769260) (lf 1812127763) (lf 1812127763)) (node (lf 12685058205) (lf 8855473100950141190230) (lf 12685058205) (lf 12685058205)) (node (lf 16712016103) (lf 90170020102166) (lf 16712016103) (lf 16712016103)) (lf 3424615)) (node (node (lf 1826971) (lf 8855256909476329340980) (lf 1826971) (lf 1826971)) (node (lf 56630687883331) (lf 1130534357749841932) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 15570812990) (lf 974947) (lf 974947)) (lf 1026920777309929483)) (node (node (lf 10847144912192639614982) (lf 8486403093894271664182) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731143) (lf 1130500274633703462) (lf 7449731143) (lf 7449731143)) (lf 3219847) (lf 819738701105381400))) (node (node (node (lf 13221601413) (lf 85768349892636) (lf 13221601413) (lf 13221601413)) (node (lf 16174817457) (lf 1080969471202115648) (lf 16174817457) (lf 16174817457)) (node (lf 7181459523) (lf 122054918258696) (lf 7181459523) (lf 7181459523)) (lf 3440955)) (node (node (lf 10256777027746147745798) (lf 1035922479140782124) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 175926223028272) (lf 1117024657037197402) (lf 175926223028272) (lf 175926223028272)) (node (lf 1630361895557480490) (lf 91269800181786) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539315)) (node (node (lf 12953329817) (lf 8855301945472603127860) (lf 12953329817) (lf 12953329817)) (node (lf 44535120437257) (lf 16845553686) (lf 44535120437257) (lf 44535120437257)) (node (lf 1126035161941164210) (lf 130856782774366) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 109957605818375)) (node (node (lf 15637815433) (lf 1026920777310273590) (lf 15637815433) (lf 15637815433)) (node (lf 6107586627) (lf 1130525563669954602) (lf 6107586627) (lf 6107586627)) (lf 3293449) (lf 8486367048604578218008))) (node (node (node (lf 109961364447364) (lf 8855337961075482624028) (lf 109961364447364) (lf 109961364447364)) (node (lf 169328347856932) (lf 963880277460566088) (lf 169328347856932) (lf 169328347856932)) (node (lf 1062977070778040516) (lf 108861046964236) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3211591)) (node (node (lf 10268893321) (lf 963864884297777196) (lf 10268893321) (lf 10268893321)) (node (lf 5570601027) (lf 1117019159479009382) (lf 5570601027) (lf 5570601027)) (node (lf 7449960551) (lf 8781650066171335786528) (lf 7449960551) (lf 7449960551)) (lf 3473791)) (node (node (lf 12013887651) (lf 1116991671688183860) (lf 12013887651) (lf 12013887651)) (node (lf 128106595131529) (lf 1130511268944838682) (lf 128106595131529) (lf 128106595131529)) (lf 16577781943) (lf 7379400274593406222360)) (node (node (lf 11544125602) (lf 1026926274868150330) (lf 11544125602) (lf 11544125602)) (node (lf 14430134423) (lf 2056424) (lf 14430134423) (lf 14430134423)) (lf 3162391) (lf 83569997987864))) (node (node (node (lf 385031) (lf 1080949679992864796) (lf 385031) (lf 385031)) (node (lf 855784546461073558) (lf 9150666034429723279432) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 127008828350631) (lf 792726996127137812) (lf 127008828350631) (lf 127008828350631)) (lf 3490135)) (node (node (lf 18143888187405) (lf 1080958476085887020) (lf 18143888187405) (lf 18143888187405)) (node (lf 13490495683) (lf 1130517864806744072) (lf 13490495683) (lf 13490495683)) (node (lf 202317723713584) (lf 96768432144426) (lf 202317723713584) (lf 202317723713584)) (lf 94564040146951)) (node (node (lf 125906229436579) (lf 1026920777309962294) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906513093) (lf 1130517866417356832) (lf 15906513093) (lf 15906513093)) (lf 2105533) (lf 774702705905336344)) (node (node (lf 97318390243469) (lf 125351037190202) (lf 97318390243469) (lf 97318390243469)) (node (lf 6376087635) (lf 1130517869235929162) (lf 6376087635) (lf 6376087635)) (lf 3244321) (lf 7379472334386467536924))))) (node (node (node (node (node (lf 548869) (lf 8486276978811053899804) (lf 548869) (lf 548869)) (node (lf 8707709974640019669132) (lf 125351037239354) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232909840411) (lf 138004280246352) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 5435957261) (lf 1080949679992946716) (lf 5435957261) (lf 5435957261)) (node (lf 9076653868811560468630) (lf 1080981565830021206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8781695141208057757862) (lf 13288128532) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3318163)) (node (node (lf 87971467575436) (lf 1035922479409578028) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369576645) (lf 1130488178260787212) (lf 15369576645) (lf 15369576645)) (node (lf 132507057856721) (lf 15570649130) (lf 132507057856721) (lf 132507057856721)) (lf 98959939239947)) (node (node (lf 15369412773) (lf 7379562420672666271798) (lf 15369412773) (lf 15369412773)) (node (lf 129756332376204) (lf 1130496975964553252) (lf 129756332376204) (lf 129756332376204)) (lf 210014640652382) (lf 7896017195049270280216))) (node (node (node (lf 4630585349) (lf 7896026204447548293148) (lf 4630585349) (lf 4630585349)) (node (lf 62126769446957) (lf 900825485704495168) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510338081) (lf 6493992579054663139336) (lf 6510338081) (lf 6510338081)) (lf 3391797)) (node (node (lf 12013756563) (lf 819749696221659180) (lf 12013756563) (lf 12013756563)) (node (lf 4362592315) (lf 131948912312410) (lf 4362592315) (lf 4362592315)) (node (lf 16712016101) (lf 107762206408726) (lf 16712016101) (lf 16712016101)) (lf 3457387)) (node (node (lf 1318945) (lf 98962489425972) (lf 1318945) (lf 1318945)) (node (lf 127007083520195) (lf 137999849668628) (lf 127007083520195) (lf 127007083520195)) (node (lf 1666396739890462770) (lf 15570862148) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 6442926091)) (node (node (lf 15503646887) (lf 963870382258569270) (lf 15503646887) (lf 15503646887)) (node (lf 62128917192721) (lf 1130514568285077542) (lf 62128917192721) (lf 62128917192721)) (lf 3318163) (lf 8855256894083166552088))) (node (node (node (lf 319495) (lf 7896071240443822080028) (lf 319495) (lf 319495)) (node (lf 3557187619) (lf 1080969471202164800) (lf 3557187619) (lf 3557187619)) (node (lf 15504007331) (lf 891789696731086860) (lf 15504007331) (lf 15504007331)) (lf 3350935)) (node (node (lf 118209782145171) (lf 864785692495446060) (lf 118209782145171) (lf 118209782145171)) (node (lf 141300197744817) (lf 1080990361923141728) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941733) (lf 122056126218266) (lf 1941733) (lf 1941733)) (lf 3449251)) (node (node (lf 2885984291) (lf 963869282344288308) (lf 2885984291) (lf 2885984291)) (node (lf 13490512069) (lf 1130517865746268182) (lf 13490512069) (lf 13490512069)) (lf 8121147447) (lf 126450683035659)) (node (node (lf 127555161342088) (lf 8486529194683838267446) (lf 127555161342088) (lf 127555161342088)) (node (lf 14430134419) (lf 1130512369932877872) (lf 14430134419) (lf 14430134419)) (lf 3293453) (lf 900803495471939608))) (node (node (node (lf 1155085) (lf 963856089278496796) (lf 1155085) (lf 1155085)) (node (lf 12617949362) (lf 1080973869248626760) (lf 12617949362) (lf 12617949362)) (node (lf 1892455) (lf 1044939576550342668) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 50031738707987) (lf 8855401020266358947884) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 1130485978969063432) (lf 14161584323) (lf 14161584323)) (node (lf 7449927759) (lf 15570599972) (lf 7449927759) (lf 7449927759)) (lf 83569326358535)) (node (node (lf 55528894275619) (lf 1116991671688233012) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 138004279803930) (lf 1663051) (lf 1663051)) (lf 25233924214) (lf 8486204919017992585240)) (node (node (lf 26941055131685) (lf 109957203165242) (lf 26941055131685) (lf 26941055131685)) (node (lf 16577650839) (lf 1130517868430622782) (lf 16577650839) (lf 16577650839)) (lf 3326231) (lf 83569998037016)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810733698726395932) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228259887) (lf 136347495694394) (lf 4228259887) (lf 4228259887)) (node (lf 794653) (lf 138004683096174) (lf 794653) (lf 794653)) (lf 3326247)) (node (node (lf 3288604689) (lf 7379508371979579588652) (lf 3288604689) (lf 3288604689)) (node (lf 1414164371814563866) (lf 117654858498134) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 132506789404901) (lf 999903577189629972) (lf 132506789404901) (lf 132506789404901)) (lf 3391845)) (node (node (lf 103364831715468) (lf 819754092120686644) (lf 103364831715468) (lf 103364831715468)) (node (lf 1613957) (lf 1130496974353940492) (lf 1613957) (lf 1613957)) (node (lf 141303419117745) (lf 122057602613296) (lf 141303419117745) (lf 141303419117745)) (lf 98962489376775)) (node (node (lf 125906229436549) (lf 8412580088802280210486) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465223) (lf 1130511269615927332) (lf 5436465223) (lf 5436465223)) (lf 17249018097) (lf 8486313005409049673752))) (node (node (node (lf 2483200005) (lf 8486322014807327686684) (lf 2483200005) (lf 2483200005)) (node (lf 11216124835161333678124) (lf 8412679173491640680512) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1859683) (lf 93467615510536) (lf 1859683) (lf 1859683)) (lf 3359031)) (node (node (lf 29139004465171) (lf 819749697295401004) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228341807) (lf 1080989262411497562) (lf 4228341807) (lf 4228341807)) (node (lf 16175145161) (lf 15570485270) (lf 16175145161) (lf 16175145161)) (lf 3441009)) (node (node (lf 35736342700049) (lf 1116991671687921716) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035945575462789314) (lf 138002668584980) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 2023603) (lf 122059079008326) (lf 2023603) (lf 2023603)) (lf 105559156588555)) (node (node (lf 11208532105) (lf 9150548930943806783542) (lf 11208532105) (lf 11208532105)) (node (lf 101553901350691461298454544) (lf 1130534359494672422) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3514795) (lf 83569326637080))) (node (node (node (lf 40133852274697) (lf 8486367050803601473564) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148170915) (lf 8855464081656258527296) (lf 12148170915) (lf 12148170915)) (node (lf 195719848542276) (lf 6272586616372495335436) (lf 195719848542276) (lf 195719848542276)) (lf 3473729)) (node (node (lf 18143619768341) (lf 9150449846254446313516) (lf 18143619768341) (lf 18143619768341)) (node (lf 1153027620231151776) (lf 1117024657037197408) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 62129856929895) (lf 104464342564896) (lf 62129856929895) (lf 62129856929895)) (lf 3187075)) (node (node (lf 11208532131) (lf 8855401024664405458996) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614601) (lf 1130491477735243802) (lf 114912455614601) (lf 114912455614601)) (lf 7986798679) (lf 136347495694343)) (node (node (lf 58827831877675) (lf 8855473083357955145782) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232641470535) (lf 138004279984176) (lf 52232641470535) (lf 52232641470535)) (lf 3244303) (lf 8412679151501408124952))) (node (node (node (lf 10537246853) (lf 1035913683048022044) (lf 10537246853) (lf 10537246853)) (node (lf 1499191) (lf 109958277103688) (lf 1499191) (lf 1499191)) (node (lf 13208400238163494748198) (lf 10737680404) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3178833)) (node (node (lf 10537361555) (lf 1035922479141044268) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 1130494775062216712) (lf 15235342531) (lf 15235342531)) (node (lf 16108085478) (lf 107763280150566) (lf 16108085478) (lf 16108085478)) (lf 85768349646859)) (node (node (lf 55528894275589) (lf 1116991671688314932) (lf 55528894275589) (lf 55528894275589)) (node (lf 12175328513094792527882) (lf 1130496975696117792) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16712130793) (lf 6715389545532692463640)) (node (node (lf 1351106279510458404) (lf 1080973869248479290) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1761433) (lf 1130525565414785092) (lf 1761433) (lf 1761433)) (lf 3195163) (lf 1026904285038542872)))) (node (node (node (node (lf 1335443) (lf 810733700873879580) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 126450951569466) (lf 7449468971) (lf 7449468971)) (node (lf 6510338139) (lf 76974940848136) (lf 6510338139) (lf 6510338139)) (lf 3309867)) (node (node (lf 1543675923) (lf 8412526040109193527340) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 1026938369899003990) (lf 12953559213) (lf 12953559213)) (node (lf 136905372803303) (lf 87970996813846) (lf 136905372803303) (lf 136905372803303)) (lf 3539301)) (node (node (lf 1826977) (lf 819754094268170292) (lf 1826977) (lf 1826977)) (node (lf 47834058006599) (lf 1130512367516958732) (lf 47834058006599) (lf 47834058006599)) (node (lf 9445818464107209818288) (lf 111063425695806) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 864791188308672519)) (node (node (lf 56628540203047) (lf 9150449851752004452406) (lf 56628540203047) (lf 56628540203047)) (node (lf 6375989323) (lf 138004279885860) (lf 6375989323) (lf 6375989323)) (lf 3162371) (lf 7084369463003828371480))) (node (node (node (lf 11074084997) (lf 900805692213379100) (lf 11074084997) (lf 11074084997)) (node (lf 12953460909) (lf 1026926274868363328) (lf 12953460909) (lf 12953460909)) (node (lf 7181492323) (lf 108860778528776) (lf 7181492323) (lf 7181492323)) (lf 3522871)) (node (node (lf 1237015) (lf 94564040261676) (lf 1237015) (lf 1237015)) (node (lf 12886466742) (lf 1117019159478976602) (lf 12886466742) (lf 12886466742)) (node (lf 1630363545429098570) (lf 8191264178321450680342) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359091)) (node (node (lf 10625756967207516176400) (lf 864790090944610356) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 44535120453701) (lf 1130494776001740822) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859795) (lf 122059750096976) (lf 1859795) (lf 1859795)) (lf 105560230330375)) (node (node (lf 15637733513) (lf 100062672404534) (lf 15637733513) (lf 15637733513)) (node (lf 6107619411) (lf 1130512369530224682) (lf 6107619411) (lf 6107619411)) (lf 3211529) (lf 864774697379168280))) (node (node (node (lf 9740205143286557491204) (lf 900805693824106524) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 819754100241744018) (lf 1080969471202246720) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 195719848296484) (lf 7305631306099873546252) (lf 195719848296484) (lf 195719848296484)) (lf 3195205)) (node (node (lf 1261025489527685140) (lf 8486403088396713525292) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1597507) (lf 1117018059967381604) (lf 1597507) (lf 1597507)) (node (lf 62129856897071) (lf 15570567200) (lf 62129856897071) (lf 62129856897071)) (lf 3383707)) (node (node (lf 11476983971) (lf 1035926877187555380) (lf 11476983971) (lf 11476983971)) (node (lf 114912455598217) (lf 1130500273828397082) (lf 114912455598217) (lf 114912455598217)) (lf 16712130775) (lf 6641530511643681980440)) (node (node (lf 90068884478223274941366282) (lf 963875879145439290) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12618104422856248672278) (lf 16845979722) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3178773) (lf 83569326899224))) (node (node (node (lf 139271) (lf 1026906483659112476) (lf 139271) (lf 139271)) (node (lf 11437512784544503578646) (lf 1035937872572366920) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 131407277777063) (lf 792723697592205332) (lf 131407277777063) (lf 131407277777063)) (lf 3342673)) (node (node (lf 18143888236557) (lf 1026915279752134700) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715075) (lf 1130507969201946632) (lf 55530236715075) (lf 55530236715075)) (node (lf 1974385) (lf 122056931524646) (lf 1974385) (lf 1974385)) (lf 94561892663307)) (node (node (lf 15369281699) (lf 963870381587251254) (lf 15369281699) (lf 15369281699)) (node (lf 14027415749) (lf 1130511269347491872) (lf 14027415749) (lf 14027415749)) (lf 2056429) (lf 774702705234247704)) (node (node (lf 97318390292621) (lf 1035945568885194810) (lf 97318390292621) (lf 97318390292621)) (node (lf 2039961) (lf 1130525565549002822) (lf 2039961) (lf 2039961)) (lf 3391773) (lf 6715389547731715719196)))) (node (node (node (node (lf 1089541) (lf 8855247889082935050268) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 1117024657037197370) (lf 1450033) (lf 1450033)) (node (lf 6376054863) (lf 84671522357256) (lf 6376054863) (lf 6376054863)) (lf 3211569)) (node (node (lf 5570224147) (lf 819749694074175532) (lf 5570224147) (lf 5570224147)) (node (lf 12684992669) (lf 9150621006130030886998) (lf 12684992669) (lf 12684992669)) (node (lf 15638257865) (lf 91269531746326) (lf 15638257865) (lf 15638257865)) (lf 3457383)) (node (node (lf 1564823) (lf 864790088797077556) (lf 1564823) (lf 1564823)) (node (lf 56630687948871) (lf 137998775795732) (lf 56630687948871) (lf 56630687948871)) (node (lf 974899) (lf 130854635290686) (lf 974899) (lf 974899)) (lf 105557411708939)) (node (node (lf 10847144912193109417990) (lf 900819988146356278) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449862223) (lf 16845684774) (lf 7449862223) (lf 7449862223)) (lf 3227907) (lf 819738701508034584))) (node (node (node (lf 13221798021) (lf 1026906483658801180) (lf 13221798021) (lf 13221798021)) (node (lf 131954281685164) (lf 1116998268757950528) (lf 131954281685164) (lf 131954281685164)) (node (lf 15504023779) (lf 15570370568) (lf 15504023779) (lf 15504023779)) (lf 3473723)) (node (node (lf 10256777044238889312262) (lf 94565114003500) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 175926223028256) (lf 1035953265466703968) (lf 175926223028256) (lf 175926223028256)) (node (lf 13355938164155175485482) (lf 93468823470106) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3252619)) (node (node (lf 106113677893785) (lf 9150449850652492824628) (lf 106113677893785) (lf 106113677893785)) (node (lf 1477224663142154308) (lf 1130507970141470742) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2023543) (lf 15973810286) (lf 2023543) (lf 2023543)) (lf 117654187327499)) (node (node (lf 96768164659336) (lf 1035927976699232310) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107586579) (lf 138004279935018) (lf 6107586579) (lf 6107586579)) (lf 3178765) (lf 864774698452910104))) (node (node (node (lf 106507) (lf 963856088204754972) (lf 106507) (lf 106507)) (node (lf 169328347856916) (lf 963880277863219272) (lf 169328347856916) (lf 169328347856916)) (node (lf 1062977070778040484) (lf 111060070252556) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3227975)) (node (node (lf 10805780617) (lf 963864884700430380) (lf 10805780617) (lf 10805780617)) (node (lf 5033746499) (lf 9150666050922397696102) (lf 5033746499) (lf 5033746499)) (node (lf 61030076833871) (lf 91270471270436) (lf 61030076833871) (lf 61030076833871)) (lf 3506559)) (node (node (lf 15235113123) (lf 1026919677798645812) (lf 15235113123) (lf 15235113123)) (node (lf 15638077641) (lf 1130512368456482842) (lf 15638077641) (lf 15638077641)) (lf 16577650871) (lf 7895909108658213191704)) (node (node (lf 1409195) (lf 1035933474257109050) (lf 1409195) (lf 1409195)) (node (lf 14967038151) (lf 16846274670) (lf 14967038151) (lf 14967038151)) (lf 3211543) (lf 1080947480969560088))) (node (node (node (lf 9961593105863934033926) (lf 1116978477548699676) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1107989974220161190) (lf 117654187360342) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135805726941351) (lf 11408850964) (lf 135805726941351) (lf 135805726941351)) (lf 3490139)) (node (node (lf 2214830101) (lf 1116987273641721900) (lf 2214830101) (lf 2214830101)) (node (lf 13490495683) (lf 1130525561388253192) (lf 13490495683) (lf 13490495683)) (node (lf 202317723467824) (lf 107763548586026) (lf 202317723467824) (lf 202317723467824)) (lf 94564442800135)) (node (node (lf 12148121765) (lf 1035927976698921014) (lf 12148121765) (lf 12148121765)) (node (lf 14027366541) (lf 1130525562998865952) (lf 14027366541) (lf 14027366541)) (lf 1941693) (lf 8855211858086892765208)) (node (node (lf 6936768500368374268044) (lf 126450683035706) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6376087627) (lf 1130525565817438282) (lf 6376087627) (lf 6376087627)) (lf 3277089) (lf 7895981168451274506268))))) (node (node (node (node (node (lf 286731) (lf 774704904928591900) (lf 286731) (lf 286731)) (node (lf 8707709976289488437388) (lf 126450683084858) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12765570287405265141786) (lf 1130534362313244752) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227943)) (node (node (lf 2214731785) (lf 6715425585324827770924) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 1117010363385856086) (lf 34638576050203) (lf 34638576050203)) (node (lf 9076843046387410583718) (lf 13959299092) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490145)) (node (node (lf 103364831715482) (lf 8855473077860397006892) (lf 103364831715482) (lf 103364831715482)) (node (lf 15369576645) (lf 1130491476795719692) (lf 15369576645) (lf 15369576645)) (node (lf 132507057660081) (lf 8781505956480817807402) (lf 132507057660081) (lf 132507057660081)) (lf 864790088797028359)) (node (node (lf 15369281669) (lf 7896071254737473241142) (lf 15369281669) (lf 15369281669)) (node (lf 129755929673868) (lf 1130500274499485732) (lf 129755929673868) (lf 129755929673868)) (lf 210014640652350) (lf 810731501850624024))) (node (node (node (lf 1409392645) (lf 819740900128636956) (lf 1409392645) (lf 1409392645)) (node (lf 62125695672337) (lf 8855337980866691924032) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332689952801) (lf 90169080578056) (lf 53332689952801) (lf 53332689952801)) (lf 3424565)) (node (node (lf 945853788618670227) (lf 819749696624312364) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738356211759) (lf 136347495694426) (lf 35738356211759) (lf 35738356211759)) (node (lf 15638241481) (lf 108861718052886) (lf 15638241481) (lf 15638241481)) (lf 3285391)) (node (node (lf 35736342732825) (lf 1026919677798334516) (lf 35736342732825) (lf 35736342732825)) (node (lf 127008023044291) (lf 138000118136852) (lf 127008023044291) (lf 127008023044291)) (node (lf 2056439) (lf 130855037943876) (lf 2056439) (lf 2056439)) (lf 125351036928011)) (node (node (lf 127005875298467) (lf 8412679167994082541622) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396644407632502259728) (lf 1130517866820010022) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3350935) (lf 864774695634288664))) (node (node (node (lf 581639) (lf 864776896402423836) (lf 581639) (lf 581639)) (node (lf 3557187603) (lf 1116998268757999680) (lf 3557187603) (lf 3557187603)) (node (lf 1035953273856082082) (lf 6051207673089068548108) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3375425)) (node (node (lf 14429905047) (lf 864785692898099244) (lf 14429905047) (lf 14429905047)) (node (lf 141300197630113) (lf 1117019159478976608) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676909) (lf 15570518042) (lf 15906676909) (lf 15906676909)) (lf 3473785)) (node (node (lf 2886000675) (lf 963869282746941492) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 1130525562327777302) (lf 128106595147973) (lf 128106595147973)) (lf 974951) (lf 7114276875)) (node (node (lf 127555161325704) (lf 1026920777712959542) (lf 127555161325704) (lf 127555161325704)) (node (lf 1728709) (lf 1130514568956166192) (lf 1728709) (lf 1728709)) (lf 3326221) (lf 8855337958876459368472))) (node (node (node (lf 80999653353768227677749252) (lf 8855401011470265925660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148162724) (lf 1117002666804461640) (lf 12148162724) (lf 12148162724)) (node (lf 61029808136231) (lf 10066509844) (lf 61029808136231) (lf 61029808136231)) (lf 3244363)) (node (node (lf 10404224881745549475850) (lf 9150548925446248644652) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 15235326147) (lf 1130488177992351752) (lf 15235326147) (lf 15235326147)) (node (lf 7449927727) (lf 93469628776486) (lf 7449927727) (lf 7449927727)) (lf 83569326358539)) (node (node (lf 29140078338053) (lf 8486529193584326639668) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979639883) (lf 1130534358689366042) (lf 58829979639883) (lf 58829979639883)) (lf 25233924214) (lf 702645111867277336)) (node (node (lf 26941055131661) (lf 109957605818426) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076798001593970114710) (lf 1130525565012131902) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408153) (lf 1080947480969609240)))) (node (node (node (node (lf 1204357) (lf 7084360458003596869660) (lf 1204357) (lf 1204357)) (node (lf 7449485359) (lf 1035953265466703930) (lf 7449485359) (lf 7449485359)) (node (lf 191321466421276) (lf 6051162634893771505672) (lf 191321466421276) (lf 191321466421276)) (lf 3195179)) (node (node (lf 5436088337) (lf 7896017206044386557996) (lf 5436088337) (lf 5436088337)) (node (lf 1414162721943142426) (lf 1080981565830070358) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904835916005) (lf 127556100014100) (lf 136904835916005) (lf 136904835916005)) (lf 3424613)) (node (node (lf 1319067) (lf 7084369478396991160372) (lf 1319067) (lf 1319067)) (node (lf 15369543813) (lf 1130500272888872972) (lf 15369543813) (lf 15369543813)) (node (lf 9445818464107210014928) (lf 15570698288) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 98962489376779)) (node (node (lf 8412526040113556504708) (lf 8486367065097252634678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6376005711) (lf 1130512369127571492) (lf 6376005711) (lf 6376005711)) (lf 17249018049) (lf 8855247886883911794712))) (node (node (node (lf 4630683653) (lf 819740901202378780) (lf 4630683653) (lf 4630683653)) (node (lf 11216124826914795126800) (lf 8486466149786613104704) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6913040483) (lf 96766150443016) (lf 6913040483) (lf 6913040483)) (lf 3408183)) (node (node (lf 29139004497941) (lf 8855256905078282829868) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309039) (lf 1117018059967332442) (lf 4228309039) (lf 4228309039)) (node (lf 16712016073) (lf 130851950936086) (lf 16712016073) (lf 16712016073)) (lf 3457393)) (node (node (lf 53330676293657) (lf 7379562419573154644020) (lf 53330676293657) (lf 53330676293657)) (node (lf 126458200129735) (lf 1130488178931875862) (lf 126458200129735) (lf 126458200129735)) (node (lf 2056419) (lf 15570878534) (lf 2056419) (lf 2056419)) (lf 105559559241739)) (node (node (lf 15637733541) (lf 100062001315894) (lf 15637733541) (lf 15637733541)) (node (lf 16174948553) (lf 1130500274902138922) (lf 16174948553) (lf 16174948553)) (lf 3547567) (lf 1026904284635545624))) (node (node (node (lf 9739988966106397196292) (lf 864776897476165660) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148170899) (lf 9150611986836148224064) (lf 12148170899) (lf 12148170899)) (node (lf 195719848542244) (lf 7010456379322219577356) (lf 195719848542244) (lf 195719848542244)) (lf 3522881)) (node (node (lf 13745439023113) (lf 7896107278036934131756) (lf 13745439023113) (lf 13745439023113)) (node (lf 9445602264933595480224) (lf 1035953265735155812) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7584211051) (lf 107762877497376) (lf 7584211051) (lf 7584211051)) (lf 3219847)) (node (node (lf 11476967587) (lf 9150548929844295155764) (lf 11476967587) (lf 11476967587)) (node (lf 15638012103) (lf 1130493676758532122) (lf 15638012103) (lf 15638012103)) (lf 7986798647) (lf 136347495694347)) (node (node (lf 58827831894059) (lf 9150620988537844842550) (lf 58827831894059) (lf 58827831894059)) (node (lf 52232641470487) (lf 1130534360165761072) (lf 52232641470487) (lf 52232641470487)) (lf 3260687) (lf 8486466127796380549144))) (node (node (node (lf 11610988677) (lf 85769021243420) (lf 11610988677) (lf 11610988677)) (node (lf 34638307680295) (lf 1080973869248675912) (lf 34638307680295) (lf 34638307680295)) (node (lf 108203214782563297027211302) (lf 855771894291628052) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211601)) (node (node (lf 10470252690) (lf 94565114265644) (lf 10470252690) (lf 10470252690)) (node (lf 14161633475) (lf 1130496974085505032) (lf 14161633475) (lf 14161633475)) (node (lf 1966319) (lf 108862791794726) (lf 1966319) (lf 1966319)) (lf 810742494416699399)) (node (node (lf 10773348923200854310916) (lf 9150666023434607001652) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519692063694858) (lf 1130500274231050272) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 17249018089) (lf 774702702684110872)) (node (node (lf 1351106279510458380) (lf 117653784674362) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16711868617) (lf 1130534361507938372) (lf 16711868617) (lf 16711868617)) (lf 3244315) (lf 8855464059666025971736)))) (node (node (node (node (lf 1597587) (lf 810733701276532764) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 1080990361923141690) (lf 4228243495) (lf 4228243495)) (node (lf 6510338135) (lf 9126969352) (lf 6510338135) (lf 6510338135)) (lf 3391789)) (node (node (lf 1812111379) (lf 8486313016404165951532) (lf 1812111379) (lf 1812111379)) (node (lf 12953559197) (lf 8855464093750886432854) (lf 12953559197) (lf 12953559197)) (node (lf 132506789404873) (lf 6272631657866327261206) (lf 132506789404873) (lf 132506789404873)) (lf 3359079)) (node (node (lf 1269911) (lf 819754094670823476) (lf 1269911) (lf 1269911)) (node (lf 56630151028807) (lf 1130514566540247052) (lf 56630151028807) (lf 56630151028807)) (node (lf 9445818464106941382832) (lf 114361960628286) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 864791188308672523)) (node (node (lf 10846928735012479320070) (lf 900819987072614454) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 1130534359360454692) (lf 7449731147) (lf 7449731147)) (lf 3187075) (lf 7379517368183718068248))) (node (node (node (lf 13221568645) (lf 963856087936090140) (lf 13221568645) (lf 13221568645)) (node (lf 16174686381) (lf 1035933474257322048) (lf 16174686381) (lf 16174686381)) (node (lf 6913024067) (lf 111059801817096) (lf 6913024067) (lf 6913024067)) (lf 3359035)) (node (node (lf 47832447000599) (lf 94564442914860) (lf 47832447000599) (lf 47832447000599)) (node (lf 1581121) (lf 131948912394330) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098538) (lf 7010483408616565243930) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391859)) (node (node (lf 10805813401) (lf 8412580087702768582708) (lf 10805813401) (lf 10805813401)) (node (lf 40136939708425) (lf 1130496975025029142) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 15570960464) (lf 1859763) (lf 1859763)) (lf 105560230330379)) (node (node (lf 11879620745) (lf 1080963973643976758) (lf 11879620745) (lf 11879620745)) (node (lf 5839151171) (lf 1130514568553513002) (lf 5839151171) (lf 5839151171)) (lf 3227913) (lf 864774697781821464))) (node (node (node (lf 9740205143287027277830) (lf 8486403079600620503068) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1482805) (lf 1116998268758081600) (lf 1482805) (lf 1482805)) (node (lf 125909316706469) (lf 91268860657676) (lf 125909316706469) (lf 125909316706469)) (lf 3227973)) (node (node (lf 1261025489527668744) (lf 900814490588217388) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 4765294659) (lf 9150666049822886068324) (lf 4765294659) (lf 4765294659)) (node (lf 7584211023) (lf 8191210140623480274976) (lf 7584211023) (lf 7584211023)) (lf 3408255)) (node (node (lf 12013854883) (lf 98963160776756) (lf 12013854883) (lf 12013854883)) (node (lf 15638012101) (lf 16845586458) (lf 15638012101) (lf 15638012101)) (lf 16712130743) (lf 6715317487938654404632)) (node (node (lf 90068884532267570048622602) (lf 105559156588602) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12618104422856248573974) (lf 16846028880) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3227925) (lf 1026904284635807768))) (node (node (node (lf 385041) (lf 1035913683048071196) (lf 385041) (lf 385041)) (node (lf 11437512780695877238806) (lf 8855473093253559795784) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135805324288199) (lf 11006148628) (lf 135805324288199) (lf 135805324288199)) (lf 3359063)) (node (node (lf 2214830107) (lf 1035922479141093420) (lf 2214830107) (lf 2214830107)) (node (lf 55530236715013) (lf 1130512367248523272) (lf 55530236715013) (lf 55530236715013)) (node (lf 62129856716849) (lf 15570616358) (lf 62129856716849) (lf 62129856716849)) (lf 900814488306286599)) (node (node (lf 99517413499043) (lf 100061598400566) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027415693) (lf 1130512368859136032) (lf 14027415693) (lf 14027415693)) (lf 2056381) (lf 8412490000317058220056)) (node (node (lf 95119232770189) (lf 117654858416186) (lf 95119232770189) (lf 95119232770189)) (node (lf 16711753881) (lf 138004280164422) (lf 16711753881) (lf 16711753881)) (lf 3178785) (lf 774704901707366428)))) (node (node (node (node (lf 872488965) (lf 819740897981153308) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 900825484630753344) (lf 35737416622125) (lf 35737416622125)) (node (lf 12913153249393756520526) (lf 87970057289736) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3244337)) (node (node (lf 5570256915) (lf 7084369473998944649260) (lf 5570256915) (lf 5570256915)) (node (lf 1564735) (lf 125351037239386) (lf 1564735) (lf 1564735)) (node (lf 136905372803301) (lf 6494019608349008805910) (lf 136905372803301) (lf 136905372803301)) (lf 3359083)) (node (node (lf 1826967) (lf 900818886352912436) (lf 1826967) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 137999044263956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 108864805060676) (lf 811091) (lf 811091)) (lf 109955995090951)) (node (node (lf 88859811120685952352403462) (lf 8855337975369133785142) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 1130507971215212582) (lf 1712209) (lf 1712209)) (lf 3252619) (lf 8412535036313332006936))) (node (node (node (lf 882795696314450053) (lf 85769020981276) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1466419) (lf 1026926274868412480) (lf 1466419) (lf 1466419)) (node (lf 15369789635) (lf 130851011411976) (lf 15369789635) (lf 15369789635)) (lf 3506491)) (node (node (lf 10256777044238822162438) (lf 1080958476085575724) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 175926222913568) (lf 125351439925344) (lf 175926222913568) (lf 175926222913568)) (node (lf 16175177957) (lf 104463939911706) (lf 16175177957) (lf 16175177957)) (lf 3375481)) (node (node (lf 105563922071704) (lf 900818887963639860) (lf 105563922071704) (lf 105563922071704)) (node (lf 12101424440460528091144) (lf 1130511268676403222) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 991351) (lf 1071984269562069086) (lf 991351) (lf 991351)) (lf 6443188231)) (node (node (lf 127555161342116) (lf 100062672453686) (lf 127555161342116) (lf 127555161342116)) (node (lf 1761491) (lf 1130534359763107882) (lf 1761491) (lf 1761491)) (lf 3195149) (lf 8855301930079440338968))) (node (node (node (lf 221195) (lf 963856088607408156) (lf 221195) (lf 221195)) (node (lf 169328347742228) (lf 109957605965896) (lf 169328347742228) (lf 169328347742228)) (node (lf 1044961022799544484) (lf 114358605185036) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3260743)) (node (node (lf 87971199107208) (lf 8412679162496524402732) (lf 87971199107208) (lf 87971199107208)) (node (lf 5570650179) (lf 1117024657037197418) (lf 5570650179) (lf 5570650179)) (node (lf 61030076833839) (lf 104464611000356) (lf 61030076833839) (lf 61030076833839)) (lf 3539327)) (node (node (lf 8338730055520019054755) (lf 1035926877187604532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399305) (lf 1130514567479771162) (lf 14027399305) (lf 14027399305)) (lf 1117028512710705334) (lf 702645110793535512)) (node (node (lf 11544125602) (lf 105560230330426) (lf 11544125602) (lf 11544125602)) (node (lf 16577716439) (lf 1130511271360757822) (lf 16577716439) (lf 16577716439)) (lf 3227927) (lf 1116976278525394968))) (node (node (node (lf 1140957193) (lf 8486529180390187106332) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220161174) (lf 1026938369496268886) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 131407143297191) (lf 11811553300) (lf 131407143297191) (lf 131407143297191)) (lf 3178845)) (node (node (lf 10477894764999764770828) (lf 8486529189186280128556) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1614019) (lf 138004279656456) (lf 1614019) (lf 1614019)) (node (lf 132507192074449) (lf 108863060230186) (lf 132507192074449) (lf 132507192074449)) (lf 1026915279751708683)) (node (node (lf 11611185285) (lf 100062672142390) (lf 11611185285) (lf 11611185285)) (node (lf 15906414733) (lf 138004279853088) (lf 15906414733) (lf 15906414733)) (lf 140754267504828) (lf 810731499703140376)) (node (node (lf 8707709976289488486564) (lf 7114276922) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6376087579) (lf 138004280197194) (lf 6376087579) (lf 6376087579)) (lf 3195173) (lf 774704903854850076))))))
set_option maxRecDepth 524288 in
private def p26555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2da40fd8b069d43019c0288e570b813a7e04d80b883a70a1c0e94e9d80c2074a74dc2a505753a6636b86398da218e274bc041010e04c405c8e010bf5184e35386129c6b034c59841fb83f638d274ac6c30c95169e2d386749d2718540068e918d0a168a747c117023613bc5a3858316953a3600780331d1704340774e898a0613ba361c6c50d853a1e2e8807c9d0b2d6408b8b3c8dbb19ec34486dc9d07033412e4e818486097273ec1e11765368615b8da11cf939fe6d089de9cf701146e481971c322d4a6d0c2ab054a264231bc2bb1b4218da736c4ef090526d673689b51cf62d5a73ec2a912fd39ee2998527022e09fc4bf8e7d1cf6277a73ec5770ae6043c1664e7382c239ca6d5cdab04b539ee1548bd0936b39b44da4e798a92105c2c449b5936a2f4273bc24304b539d671d8be2936b2d5c15589b49ce7096c31586510d9635224dac29f022e14cc293827f136a10244df4e71811e01f2737c021165539b608c8b569cd70924155828a9cd32d4c2598b5e9ac7358c5734e67823a0a02732c20904162e6272cc043177a08246e18c0907320e5457b8e6517e1394e1cc83951ca52c8e59180cd1665393e1218e4e963f02e404d8095163d37760ea807d1bba183a584ce5916122c32732cd791c762d0400f8e6381a2013a730cbb71af22ed272fce3b1cbb007c0344e5b8d7a181a72cc1eb03ce2e1272bc6bd0b6d39561cb839b1ca72e946bc8ba29ca3010c03e8dff017d393e12d8d970515393636a86369c97119c5fb4e4985c60e22723c05d03d601aa71dcd791c753916046808915d1294e52884d314a5390e12d8e419b56159270ac075023a044c70a4b0983ca2c2271fcba508ce2fc271ec6cf0b7d370e6e1822e9c772fcc1bb8b149c732d445af84671af22d7271bcd4d0d1538d601c80729c67018402281471c2e0754718c6051c5f1b3c3074dfd9bfa181a716c0f51c5701f40348e298b921b342de4e27806601ca402c805103605a443f4e25899e2852711c5771c46016c06c81069c4715dc019810a9c430e5c1cd8bf08b4f01f42d385d29c3f173403e4e1d8d7a197270dc045008e2e8a70cc14103c1385e0a3819886df12cc202836e9c2b15dc2b985330a4e0a0416982b49c270b741e883229be7119c190407597ba01d408985770ae60b4c15a826d04f2048408c8bc100c22cec6f981b517b538466bc8bf480eb01d46f281dd1761383e2ef80b89c1b2d746bc8b5e9c17013c00080b8846308c403e4e0980ce08ac703c5bf1c071b3c30e407580ea05545ee85770ae6048408e811902260b4c15a826d035a2cec7018bc09c0b37fc03e4e039bf237ca310c62100f9380635e85de94a7295426d8a529bff177c6fec6bd0b9937ce5798043041e02245b88b571be6034404d86218b9e35c405c42318ba208c42d2c5a50c4137ee0d78afe9bf3017c0308b529bef2e240f28bb09beb1b342ed407580ea2e226f8c0f3164501d603a8bc09b7f010c011808701a2166e027859780fa36fc2d9407597ba05545d881450226046408e81210aee15d40ff81e50b2e01d404680910b362dec1bb8b788b2f08540308df10c36165c2e48df396762f64021839d00f937c610a822f09ee2cec5eb80430b360ddc5ea4def8d4e17c22cdc21500c20e5c25988ef03aa183c2cd85cb00fa02345a6840516f937b608982d2971b2e345758337171d05560aa81e09bd711941914de99aea08aa6f3c6cf0bd937962bb85750406378e1038de1829e07826efc6cd0cb1377636785ca9bb717dc099459f8136010c2cf4dd98b2e16cc027459f8b92172c2e685970b36167c2fb85ed0bbe04cc07484130175375e0cb8dd58bc2374e35386089ba302e40278dcf8bb61b342d94b1b980e0ddc58d4dcd8dae1a8636886a09b97182c03e85a50ba137260a381969b8f129c22d4dc58456370e03e8dc18c3636fe36685c89b7b0244115861b0b2e172403e838b071a1aba6ddc399072a1abe5fc8d79180116ae2d586ae9b730c2c22d4db7834a120a6dac39f0701353e0c28d768c6b14fc6a745af8b5e18d26cbcd970c6d055e0ab81590a7536ce2d88d9e8da714fc6d785b18b621b4a6d8c5410ac536be29f85889b23364431b4dad8ace09746d5c6c10c4b1b4431245a98d8616a432582ba8cef19dc2d8c5b10d7e159a6d4c24b04c9369e2c68da5895615c26d1c53f0acd36862d886469b3f152c2c44d9d825e0af26cdc6470c5b1b5431646278c4e0af42d4864a9b331b4c6cbc6d50c453656120825c9b2702dc13a46b9881a200a2f4c6b90a4916b62d685e89b231b5435f4d8f8b5218c413a4d8d8daa19da6c5cd870a75362636286269b0f005400b84469b0b15446c1c0b707a93606114812d057d0ef61de8d7f85f2003432986cd0b2935f62c284f90da61b543544d7b8a960aa41394d7985d20dca6bbc29304c535d630186cd0c3535ce32f8d718d4e17826b7c15102a614ea6b6c0dd1ad70d7c02d4d6987160eaa6b3c0dd06b2016a6b2c1151ac72be42028afc9ac30d0c170832a9abf0d34195435586aa016a6aec34d0651356e2988d59852e15fa6abc565089e3556360868d8da21a326a9c4c90afd354629c852b022e046413f4d4f8aca161c35f8d4d8daa1b4a6a5c5430acd35262a285669a8f0f041e1801a9a8b089427e4d4384920a841444d4182aa06a219ec3190679) (q (ReplayFast.packedGroup 6 0xce40128050817b017c2998527080a2ea40908285173e3684151836700f901e62998527022e046408d810f00f2386415380bd050a3ab45cf8ba916d636fc72c8b9903ba07840f18015003203bc1b980f1174a018c0e582b91d8e2e6c75e8eb30d4e2c2c2e180668397034474b8eab164902f670c810f0236045c0aa8e6303962e3405e41cb8a4e14c4030805d00c62db45868bb71cc235e41bb83d107ce2ee4213873c817b398c0aa82a71c32043c08d8119022e010405e8bb316da021c06885bf00fa17340e586bd0002383a2dfc15516da149c298821b041a2efc5d784f309de140c23f8bb907ce2ed421383d1055a27c20e5ce19021e05545b680d1010e16fa05ece19021e02f40688b70817b072c1538e190232010405e80011cde02e41098e04817b072c1538e19008202f407780931ba1072e0878049010e391403f81cb16dd02f60878049017a38d408c80bd171e166e020859a971f084c1048bc2817b398c70c80e1136a043c08d8119022e01042938531017a072c2df807d042608540e78b7317d613cc277850308fe2f941f38be1084e0f444f845bf808237620e5c0e1136a043c043808b16f62c1c1bb8b8f16f102f607880e1136a010403f80bd0396166a05ec07f1cc60a9c70c81190082019c75085c10b7e0ccc35e86cf0bbe172c05e807d07960f44109821517c22fac23f832e9cc7046c5ec42a782360a9c5ec4b2b87260e5c5fa8c0b0bf311fc27942a79c3201e4087811900822cac7568b9f16d603447298dbf1cb22e640ee81e103c6005400c80ef06e603c45d28063054e1b3c2df806716163acc5cd82b9041a3712153c5cb0bf201f415381309cb301e46df8e531c32043c5b580d102322e7c756804100c2084c2cd4dbf80422c92595cb2b171b0e741cc8dbb1d9e13ca595ce19021e04640208b8d0cb21b342d98b2b004636fc72c8b729b7f2cac0118b8d0cb21b342d981551c32043c0208dbf16da39660438e629b7f2e3432e86bd0b9a043c0308dbe971f12cc7448b8096572e3432e86bd0b9a0554087811917622cac0308dbf17152cae08c8e1902aa2ec45c6865f0d4e178432e86bd0b9a196436685b304da03844da810f0236045c02485730aea05340d481ab035e2e3c5ea806309662f74277847f09ea14641cf8dbf16e62cac5e18087039639626dfc04104262dc4043807c97230ae41194b8f8a5e149c6bc848109de15cc2ba8519021e15dc1b98377002e3a2a5c6ce191d9636fc5c681af17b52e360208049172235e41b98b8f05aa0b8c1e88b8d063d36fe70c8041023209b47658deb02aa36fc5d84deb97c635e41b98be100320b541e88deb035136fe0308e19021e084c6df8b709d97055407089b51d9612cc5d84ecb84da38640208ecb1d9a11947098bdd1d9f11fc5e94ecd835213cc0a68b969d97018c0aa8e19021e046476684f300c6055402084651c2611fc5f08b771d962ed2766cbeb17022efc765c2131b7d3b0e19b83209c33045c59d4b1d96921c7623a84f280f3043c08d8119022e010403c871d16622cf45a38087042e3afc58e8ec300fa173435e86071b92065c70c8b36963b045c08c871d167a085c0878b31010e01e4299852703220a1402085770ae60b3c59c82b90e2e3a3a38ec10f00921c7458e8e35810e39145b74b1d80f2043c08b8b1d042e002471a80d1164137566e481971c322db2004c0410b761a1430581970012000c6e8471d80f2043c08d8041163a085c6ea871d16fa03442dd86850c1637240cb8e0b9c322eea2ddc0410b76178c7054dd5963a085c03c810f0082021c03f8b071d662c845b680cf012a37246ea80b88e3b2c7410b807900821c7435385cf0c12065c0ce800708ca01f4279839d1b751c7658e80790e3a3af47654dfd9bfa0672765c10f0b062e0476484ee8e3b17f42f08b1d00f2045c08c85330a4e0644142810f1d8e160c4c4871d047613bc5c04b1d80f20464087811b008239bc5b98be7010e034402785b30b6e1b3435e85db0bf602e405e8093082e2c72764cb7f0a022e02763c2a512ed3b165bc8d7916ed3af62fe85e10082034405c80bd0126104c58ec0ef01e204ca38ec04101a202e409880931d7901e603c810f0232045c02085770ae62cc459e8087042e2c741678ebb05723a3c155871c9d1f045c0878b3102322cf415c811b168e3afc03e85c90d9a186c11984f51d1d37666ec85c8963b045c08d8b471d7e046459e8217021e2cc404380411d8601f42e486cd0b662c7401080d3009d3b0e030805d166e3b067598b029d7f0e541cc8b431af22d0203cc10f023201041388e6f16e6021c068804f0b6616d436686cf0b92176c2df8b2b00f2082c1088bc31766077475981e103c62c4c00a80671d7b03c40774b2b8232043c5b980d1010e046c5f380411656025405d83d117c235e45f18063072a01f275dcbc304e22ce275ccda113bd185634286149d6f2e1c6f08bae9d6b3ad45b341f3829e07ca75ac287177d0ac602f82b08caf1af432b4eb383ea0772758ce55175a190e28084ee85630ac407386430d0a17ca714ce2900f93abe2e5807c9d5b021c0878b6a9d57025c04a8b51022e2cd2754cb1f0172024c0774ea7975e0a1c5e14ea59d2a0afa588c0f101ea07ec58841f383e6077a71ac0cf1c6939b629785271cd93a86020807f1d413a8e043807f16de) (ReplayFast.packedGroup 6 0x4740ce8d7906e60b541b882e3073e0ddc32c8b2f164a2c5407a8e5e965f017c5d08b0b004a03d40344b258082119c70b465980822dac5bb8b7508ce3b0a1b8c04b023a04441ce804100be01f42e586cf0bda19940ce837305aa35e42e686bd0cba0dc45b58b7b16ee0ce46f943718096044408e839d0082017c03e85cb0d9e17b4332819d1af21724366866d0b062f945f0842706720e9a0cec05f073a06742c18be3080a12cc1b8419d833a2dca329c4b313fd17ce0258111023a02f403c8087011201fc0458b4d16e62df45c08b6f160e2dec759837716da06765bc8287096610144ff404b817a000c03c8041165e2cd45a3805f00963afc0ce8b3703c200642f98b4b0432194c2cf808900fe3b0459c465388ca119c5a08b49069e0caa2f9c00300f22cbc05e8b47033a2cdc59a81dd1d7e012c02f804109e613bc23285970b3e082c11b8b388b3f372c0cc419d800602f45a38ebf166a012c03c8b2f00be0104108819d169613cc27784650332182c34285d100fa165e044808b1672140c5a2419d80062cd410880bd168e3afc03c8b2f00be01040ce8b43080a12cc2c18b3d02262cc4043807d0b961b3c2f6866506e30dc400580f701d106760208d7906e62d0416a82e308ce2cfc012833706421964366865305f102f6001811f1675012e0a0814703c22cda001c5330a4e02d40018b9d009617cc14f8271050a165c2cf8bd9013609c410b8041017a0a1c592819d032e11940a084f303c22f7e2c18bbe964b182c34285e3017e105c20d89ae8c070e5c1cd8ec48b3f09c42cf8597842e01e42cb8e7b0c061b3430d858316ce13bc27a8b2516aa02241194b2589de01e42808b64817b02f44bb45f38be62f42588c2190082022403e85c90b9a1b3435e861b0c0e08cc0cc84f5099a119452946b7841613cc277846509ea06646ba82328be7000c0898b70833707845b6404b800601e40cd85bb00962d640898b4c8b7704540908b728097000c0cd85bb056e012c5e845db86560ccc02945bf8da21adc292404b973a000c08982b504da012c105821104322dbc5b68b8103ba08dc277404b8082026c2df8b79080a0e5402f80491baa182c34285d10b46178c2f9807d1d3e02fc0748e450116012c1e583d101e22dec5bb8ea30696050c19482d5001916fe6bc837316ee00641e881e1017e2db42f082111ba637222ddcbe702262df20cdcb9d000602d403c85330a4e0a7c142819b0b2e2f642cfc271042e045404d804108420f2c05f85e10d4e18246ea459796c604545a6419b84e23b1c15280bd882a25e202bc2a91d8d00264c482ab13ad000e02b8009173a15cc001826d056a15dc09282d302420344043807900822d5c5ec805f0136066c5c48023028602f42d985b70d9a1af42ca85db0bf6003405d813505aa0f2c1e8842717a62f5c1a58328833701e45ab805f01a2021c02081f316222ec4098859f042217f403e86a7071e0e541cc85c31cbe2f5205ec0410b75002602b80d1010e01e402080bd0b2e16fc0048b591786026c74f8e970bb603c407a86cd03362c4c2d9805103f6008c5c54009817a165c0688087042e00222cbc0bd00f2015c0688b5101363a5c0798b24817b02f45ce42a78136017c6d080e6817b09c45e8405781a2021c05a807900820adc05e826d056a2e741388b5900be37440cd8e0f054e2f9470c801f004600945898b8b17be07ec1bc8ebb17c6082c1c5859700ad386603c8b590136017c0688087008201442d986cd0b2a176c00680bb05aa0f2c1b98be305b20b745ef8be11bb30d1419442a7833601e45ac809b024a02d409180d1010e01046ec80510b661b342ed82a69bb3007c0128dd91625383e0a081471cf9066e09280b500f2048c7078be503362f7c19b8be107ba1082707c3391c1e0f745f0419b80f22d6404d805f024a02d409180d1010e01040cd80bb0bb61b342de8e1906fa39745894e1981ea0df45894e0f86660ce419d8be117be381617083289ba315dc0928079021209b415a827116b2026c05a812301a2010421083cb0176176c36685b31ba20f745f0833706722f7c1be8be49bb30df45ef4dd181a2021c6dfc04100ad36862f786bd0bbe0a9e05d819b8796108205ec0d1010e02d403c8041017a000c5a8805f1d3e176c2f086cd0d4e16cc2e7819b00fa0a9c5c185bb8046013a153c0870082013c00e801f161607ec0398b9b03ee39920e5c01f1ba1066e299852f0a4e39547298bad175213cc0908285173e3b1c15c8da106ce2e6c5d28eb11af2121a001c0d1010e01e42df800316aa066c5a781f3054e2d4a0cdc0d1010e01e40208143001216ec10c868516ce182c0cd40038b7e072c068808700823a7c2ed86cd0b66000c587801f009d16fe068808704160022001c04101a23a7c2f086a70c12176c36685b3010e16fc004804f0432000c0118dbf0337066c23284f29ba303d40334dbf977e07cc5cb45bf81a2021c153c211001102f605e8577024a01e408481cb808203440e58e9f0bb61b342d985e10d4e1824068808700820024027820b0422086400180231d6e066c759846509e62efa0e5c0d1010e01e4004820b04222d547598b52817b15dc0928079021203c40688087016a01045a8805f01363a7c2ed85e10bbe1b3435386bd0b66173c2f780e701d202f45d28d7906ee0de45d18ba71742))) (q (q (ReplayFast.packedGroup 6 0x2fa20a5c04b00f2000c0aa8df9008201d40ce82a70296000c0aa8075033a012c03c8df9008215dc2b98bdd03ae01f41b785cd169a2db416786bd050e277c32e84b306e1075e1cb81d686df04545ee858317b1052e001815500ea067402580791bf201041b7814b16ce2e0475a8111022a2d2c605809b1b7601f42e585cd0d9e1af42f6865d01d610146008d7906e62fe416a82e307a20c7c19b8bee8297010403c8003009601d40aa819d06de37e40a585bb0966075c03e85cd0d7a19741b8c1d70082160c26d8371022a2de46bc837316ee0b541718321066e2dd21b8c04117fa35e41b98bf505aa0b8c1b841d78c060e740eb414b9bf226d40a585bb96da160608a85831775052e14385810b0616dc0a5860f0d9e172c03e860303af0e6c08a8658829715cc2ba81d903ae052c0a282251432144425584a31436355c50845b7880627fa1b7c1551bf20a9e2dd8b7316b22fac5d98be702222c9459e807d0136172c367866506de2c9403e85cd0d7a19745f18deb1af209b45f083d11ca1012e001804b09de01d42db804b000613bc03a85730aee049416782a713c205540ce80791bf201042ba8b1514a62d9c5df8eb5017a275c4ef82031b8a36f41b38c0706ee3002529c079000605546fc804114a52c5603c800302aa37e40208beb14a7135c6e249e197a20894277800302aa01e44f089df1cfe3ad40d28a5293c313bc2678bdc854f15cc2bb81250006012c2778075059e055403c82a70b6e28ec4f08a55039a2efc5a98bb30b06039407182ab1776047c59b80d11d2d16de15c8bd0854f000c0aa804b09de01d40ce85730aee04941678079008215d42db82b9054e2d6403280f50212080c40445b79bf208c44f08a5509c23ad45f542a785722fac1538391072e0e6c73a42a780f2000c0aa8df90082370a025c00302aa15cc2ba804b162a01d4288819d054d0eb67108bf907263002153c3ad09ea000c0aa82a70082008c02785b70d7a187c1178b9103ca2eca153c00302aa01e40208b1f023e2cbc5998b8b169e37c45c28287054d2cbe0d78002963f06bc5c94b1d8b9201f21d6c3ad023e2f6258ac0030e3a2f6a35bc37717c50eb60688b3a817b0ae414388b08097000c5c684f500f2000c0aa8df9008215cc2ba804b00ea14440ce8155035e02f2025c079000605546fc80410096067403e85c90d9a186c5c88bd0833b2e3c1068bb2817b01f46e185c90d9a186c5c88bb303ca2e2a025c003023a04940aa85770ae60b4c15a826d009608245d8404b80f2000c0aa8df9008201f42e686bd0bbe2c740688b1e800701e402080bd00960474088819d09de13d458a800316a22dac5cf8ba91ca6017c043807d0b921b3430d83ad17222e6a1d6c003033a190c5d54003962a067427984650096044405e80790082000c1d68b6316fa017c0438b6516f62f2c15c86b70282051c5974b7b89de13cc29785270c86140c2438c031af20e2c5fe4b6580fa173435e86070b3e385c7054b2f83c22eea1d6cb15033a13cc232804b022201e402083ad169a021c5978b3f03c200640a083730b3e018c5af4b3f9bf22d4c0a3859e965f0e541cc8e0c875b2c540ce84f308ca13bc02581110082017c1d6819b165e167c1ca83991d892cbe044808b16de140c5bd419b8282051c0cd43ad810e017c0018b15033a13cc23284ef00820eb40a1859f071e2cfc321850318090eb6043805f00062c540ce84ef09ea01045978b3f075a2d6e03e82b91b8208ca59fc4f3072a0e6459f82b90d6e05040a381e11cc12cfe5e6847317890eb603c819d16b6017c0258111099613bc59f8b150082169c1d64b5b96aa190c5b24b3f9d922dba1d6c19d09de13d42798b2f179a11cc27f8bc51792109c19c83ac965f13bc279852f0a4e190c2818487172a30146bc81f3084e2ffc5de8405050e27e2001cb15033a13cc232804b0222047405e800300823a145b98e0f17ce017c043859f164b0e541cc8be31af22f8258ac19d09de012c08e8b15042e082c1088bb30be62f0a58ac19d09de012c08e8b9f042608345cc8b9b0be708dc0ee419d809604740ce85db8bb6086410d8b9e8bb72eb410b8bea833b06745ee41cb84760b3a0cec5f30096047405e8079033a2ea45f38b6303962eec14385db072e0e6c32cce1117f9176e0e58bbb028e01e45b1805f008201f42e585cd0d9e1af4307865d03b212cc5fe8d7906e62fd416a82e308ce0dc67618bec839701e45b1805f0082078400c8141029e0dcc5c98bfd00460e5c2cf807d08ca119c2e48bf50d9a176a0cec5f3009604740e5819d0cb20dc458a811d0b06383a58ac39d0082017c03e85c90d9a186c08e859f0b062ecc5e181dd03c6134c1174b11880a2f1a32cc04b023a01e42c18b58833b15cc2bb804b023a04440e582cf073a01e4030819d16a22d645a68b55028e0ae458841cb873a17cc03c8041039626d45a886591bf22d4c734807d096635e41b985cd1c722d7416a82e30d7a2d6c32e8ec28cb301e402081e11d6600640a08b0500ba007c03e859f0b92119423386cd16ba176e2d985da8397012c088811d0396160c5b941cb873a17cc020805f00fa06742e486cd0b7a012c08e858300be2ecc0ee8eb303c6072c58943718b062e7a0cec39d0be6010402f807d0b9a1af4303865d0b961b3c33285ed0b921b342de804b0222) (ReplayFast.packedGroup 6 0x2cdc1c5808f008a09c45a4465d8a66149c32c82851d12000c2ba8123169619740048b9f1ac519762778e89027208e42dd465989de17cc08f8e8902220c8c188805f16ca2d5432c871d1752051c32e471d822215dc2b98405059a002232ec045023e044427984651d122dec5be8b95180519665dc8b6d0cb22eec21389af055627e2191c3230b03000c5c743238a4e180c297848b0a660c8c5d28c011c7e27343018c01023e1c72191c6030bb6149c297848b075a386c02f85770a662c7c1428581022a2f7419181c903e63acc0ee81e10212078c0a0883315ee2e8c59a8b6b16162e0c16e809b01ea00a4040800d0cba019a57bc27116822cc458184670102167a419c00310662bb40dd8baa90672bdc41981bb1c952bde4be89b301c620b2419c00315ee2b84574846701ea20b2191c5270a5e122c4d18b1b03760c8c5d545818a66149c58f82850c0616045d08b2f037620cc0ee4b1f8a4e15dc29985730222047c13e82cd171a00224e6c285168609c44be89cb050e0a942678bb7131e2d144e6432384e20c8c1438b3696372dcc1438b1a9347000c5778287163d20ce4d1883316a5268e293852f09162eac298852707ce100c4d989a31c962cf45fc4ba180062c042c18afc96a708d4004465d8cba17025a5c57507092786714806a8ca720cc329858317b920ce20289e104e22ea240fc81f055220ca191c27116822d2c5bb8322963f000c5768ae5163e2c022c0c58116a52dce2978527176a122c5b9840313652e7e1c080331acd2d4e2998527050a000c5768ae515ea358c5a9414b850e052a2c0c287173e12cc2c18580973f302c0dd8b9e943312cc50c4b9f8b0630325cac08f0b3d2e4e0018ae9011e2bea5b2cb65042608445cf4b6596ca2eca5c7caf503762fa25c6c40517b12e2e73684ea8bb31a9c2ec4b7796ee2d2a5c2cbc7175e12cc5e7419d971e06745d74b7f8c1237225bbc4b3166d2dd620b8a8096e72efc2338b9896cb085c5cc4b639bbe16ca359c6b316bb194432782be80af15dc2b9805716ab14cc293827c80af0b2c004c05700112d4e143827112ed11d62b9857508e9194e5fa8bbb181635e4143865317f92a0e551841715052d266fe807c968f08446e44b458472077232dc65b0ccb1b3c3324b0b97323acc5854b2580fa37fc05d466d8cda0e9a50bc4f509a6285a50cca1709a6286250bce25142d2c7e1388b1b896625fa301c52f0a4e180a23ac47509dd2c5e19d83a6962b0a7c2bb8573178a04545bb82cf16270ae44ef43a989ee0ea223ac4f308ea1462301c4ef09e61404243404b8c062fc45da838b00962fca301c31107260e345db804b17f5165e1068217173516065d48c0b0a5e149c5fa848b0647119c50a41d9803e01aa03ccb17040601360f380bc809714bc293815509de13cc27f8486800701e4025808900fe022c0018b55160a2d841bb8e890645000e025808b00fe02240018b1f022604540ec8e3b0b2e2c4c2c0804d17ce2ff460582870ca501362c08597009601fc04581d91c762c7c0898b1b13fe01342c18602809b165c58d804d13de105c4fc404d80f2000c0aa8df90b2e2c7c08881130b02012c044808b03b22c4c58a85ef0d7a177c5a5809b180e2fe402083cb01760d2c02689e496372c7c08980030096022404581d90b020a1c5f28be102aa3a9c1a583b10a162fa22c0c0030096022404581d9162605545df8b1f022616045d94b1389de17e45e2850317e5165e0ec804b011201fc0458e3b0b2e2fec5f88bc706960ec42858bfe8b2f076458f8115080a2fd4025808b022a300c0448bcb06960ec42858c0883b32c7c08a81130222012c045807f00060554293853106220f9c2cb81d9165e2c4c14389ff13de2cf42598b1b16492cf660583d116952c4e298852706220f9c5f38b3d17d62f9458983d106ee180c5414b2f97661ade5ef8bba83b3165c58f81150226012c045807f01121adc58d8b25080a07645e54b1b9636160c58c837718052c96600871d8b062ff20ecc00302aa012c03f808b163e045438e81130d6e0a1c0888b250136165c03b80791bf20b742028c0b096607640d58b928d6f2f9c5f28b13080a1ada592c9e116060ddc5a2471d97762c345dc840506ee2eda2cbc531163e0454293811106220f9c089804b01160224001815509de165c592871d168e140c7538b2f17952d1e5f28c03050e2cbe1e889ee8e3b012c04484ef163e045403f871d1623140c5878bcb06ee2c4238ec04b00061c740458c04964b2ebc2818bb8963f012c0438b7083b3010401181451d26076258acb4b17d6026c14380ea94a705545d845d38ba601f24f0cb47080a2d0a357cc0b080a1aba32ec6bd0b39196673084051775180e2598be28b7715d4039801300760dcc1c045b780fa172436685b300a50dc602080d10175012e001804b06df06cc5ed43238006055403c82a7936a39a45b341d79cae19c20a5c4b30b6d012e5e08079000605546fc80410ae615d40a584f309de1c74232847f09ea14641cf81d7041a012c0888115054e01f42e686bd0cba0dbc6048b491c260f445ff832305aa0dca1b7c079000605546fc820d008201f42e586cf0bda2d745fa8bb516820a1c04d80eb1b8610140f38e3b17e10a9e5fb83991811012e0a580030e3a012c5bf41d78296000c38e804b16fe052c001871d0226)) (q (ReplayFast.packedGroup 6 0x45c5988b39033e0ae40a54057809603842998527022e09fc4da8573009a15dc165800906ce018c03380790b2e015c05c8bc116e2378404682b91b8a01f44b885cd039a1af459385df024502e608b8b311672023474740578ae615dc167811700ce14cc29382850172018c07089b50b2e00241b38369033e015c5b58b6904e2066c6ea860b0d0a168c590809501cd015e2cb811700ce015c0f9808d057201f46e285c903c61b340ee8e270bee03c409840578b9e0c8c02b82b91612371202bcb0f170e2ebc0f4805684630034748860a826304c40668b2303ca2c9a0f9c06717362ca45c38ebb0286375c091419f822e2cc459c8b33011a0ae46e281e303ca077459b40b9800615dc2b98af515e2043c10682cf0171052e0aa80470e6a2d042fc8b768173018c08b800315e239145728ae900860ae45718095019a046c57e839500fa17242e686cd0d7a17dc2ef8135017202ec13684130011048e04a80cd01710136001804d03622bca073c02d00190136025810f009901e603c8b3a817b000c579404d80062e3c0258577009a3acc0f080151d150136025804d01ce06dc2ed80bd0246032c5ea811701c226d42bb853116ee01e45ce814b021a0df41e4414b822e019c754811b0bc21a9c5bf86b6824735ac2bb8e8c81cf012c0268e89036e06ec5c5823703ba02f62bb8573059a012c08b85330a4e0a145b28bd50a5e14cc0af8009022e019c07089b50aea018c1b3836917622cec03c8385070200cc5ce81471b92182c34285d10b4602f4065805b05f6006c049800d01ce2c840168b6881cf39c45eb40bd8ba2178c03e80b9012a2c840478b2c80f309c45ce40678086011459a404d81c226d408b800315da2be45748ae5008a085c0318271009a2c041cb84b315de07740f98eb303c62bac570808100af00a44f0404d80c601140018e8915f62e4c1c5807d0b9a1af4303804d033e05040a381e115dd0136001846509d6140457f404b96ae2f44025805702aa15dc2ba804d00ce01e40d681ff17aa04541438bc117b2101445a81e5171101e60338287009a012c02b8155000601e46fd800315e215dc2ba8aeb03fe0d2203cc0031ac9019e5298056809b0dbc02b404b97a215cc2bb814b059e015c0aa800300962be45bc807902aa15dc091404b8ae615dc0a582cf00ae055429985270aea0a9c0258067046201341a681ad03fe0eb47138e2304fe039c2018b81017a2e5a1d6c1550aea11d41c38403034a3582026c57700ae052c0aa819d0ae60b3c153804b04620eb402681238aea06b40ff8122817b079405e45818182029a026c28702aa37e42978527036a06b42408581009a11d62bb857504062f3c5c08b09017908c60aa81b51779019e02b814b0ae615dc16782a702aa06b42bb857503fe08c45a5404d942e019a025c057029615cc2bb82cf054e05540ce8df90aea17e423a84ef09e613d4026804b050e06940d6800903fe16042dd823100cf019c2e78b6f01062c1a2e7c08d01022c3a2ddc39306ce2c522c0c04717a508c62bb8123820e389a033c07d0b921b342de812316de2e1c58780f5005207a403341239612370a025cbaf16da012c5da808d008e2d6a026c4ef09ea13cc2fc85730aee0b3c0aa819d1bf201340328123034a00242028b1116fa2fd459582b9011a011c11881e31c4e0ebc711447580ae052c23a42a782aa000c57882a708ea13bc27f8afe8297015c00185bb00ae000c2c085cf00ae06c40aa80031602052c57745cf80ae13bc28081b10b97000c57f45bb83622bd22c0c1b115f1015e02b8b5686ab00dc1aa405797a2015c5ea4403850e17ca1a4c1e51169039e5c28ea71d71015e073840300ad06660228198864715dc2ba8de303b90a9e0018b0115de2ba42598287162501e65db8bc70aee15d403c41378b9e01f2026c5770aea080c0848137050e0a9c191840516fa013458c432393ae22d415c81e7160d0a9e5b78b0f179603d42028838826f2ebc5868b6d177603d415c8405108d039e00180e716b22d7c5738b5100c6011410b8137054e2d9c0f98eb303ba07841cb8b4f160a078c008802913c202140408b611ada2d3209bcb51042e01145af80631d1213cc5b08465071604dc75981e1160a0504191413796be3a245b0838b09e611943018b5100062b9c299852f0a621604042808f160a2d340198349022204da2c0c217008a2cfa073c0e70b0104de09b805b036e029c192815f00350d262778e890b750c8e042859e81cf2f5407385db064614bc2938349022a17b40f98eb303c2006432985cb00be000c5768b0115d22bac5708045072e00a432cc0811c59194e2f68eb3169517b61a485330a4e2c7c14280e7064614bc4d185ed069a06ec241864387ba0cba2f9c4b31d7117b64d1852f0a4e15cc2ba81bb0a1e120c5de8287143230321a4c5330a4e2c7c14280e706460c4429783491d66078400c8b4b1742172e0dd84831abd0d2635b82870ca625fc4bb84b30d5d039e3218bff09de17cc29985270cb20a14279846509de3a24191805f16ca197408a8b4b0e3a0a1c1a48b35174e2dac021809b0716023c03e85cb0d9e17b407380f10b7708dc2dd4349822a0d241388b3a8693051c02284f308ca3a242ba897f12ee067c1c083670c160b8401d86850ba201f45c9834900b60fb4194471d822a017c5dc8b6d1732) (ReplayFast.packedGroup 6 0x1afa5cdc43d08b9196602f865889130dac3328604890b1224294848497330cdc6904b9781f62baa5cacb95197203e462a4b9581f603cc6284b9388622d225c8c5230a3a0f4a5c7cb490ad11b361df86cc971b14fc2c24b8b899201c41c44b5582862d525c3c2a51b5d2e1616e836a9707189412d4b81885e113258fcb1f0ad12dfe0b4845495d72bac0344b7d96e230d25bdc6271d012de625f845a96ef0a5411c82d296e7329c0678c8496e30ce419d8d1e96df16cc6ef831e96db155c5974b6b867234b25b4c4c70afd1426120850886430b5c1904b678e3a2782142c29f05092d960668c1896c32d8406880d318cd2d8663680cf19292bb657680e896bf30ec65580cf19112d6e1d88d3496b30aa46cf8b578576285e2ef86de8c670a7450b45c98b9218ca32fc43d090d00162dc865f06720c7c002805096ab082c1de4b53828608640cc4617874e185c33840338066016a5a8c38b169f0dac17c86570ccd145e178853a8a27144c2bc8516969b04bc34ec69d0ad119fe33f83849697165c3114b498d822d1e346844c968b0efc2ae853a968710c42264491887a12423a5c4cf08621d2c25a4b41849e09a259fc4cd086a12d259ec29d099201c41014b3b85520af259cc2cb043a13ea59bcd27187e0cdc6984b35985233b419b8cee8967339c67884b319f12cce2f686ac9663154c597c58f0ae12cb6218844f0e3b1c7434a4b2b82fa09aa594cd0518c2079c68744918922116a593c5530ae12c966a68586964708ec28c4b21830a117258fc6c10c4a3a0258ec44f163716643144b19848202bc12e4b17855618d258ac6c10c4a39da589c431089d2c462a88d929617168c31e451f8a3e2c2a586c5451619147e28f8c6f01f2314a587cd8f0db12c2e5858cb6961b09d42b385af0d9526d614a89b4961731a407d8c4e8a3f03cc07a8c4282bb146c28f83d282b7056c0ae853a961301841048e8685f701140a182fa8ca30b843284b0780c60e542f04b05842e387a581c5470b0d2c0601a805a95ff10c46ab4afd88aa2bee6aa856495f310c42294af789f62bd62d586c695e71a746a44af1885e10d44e3467b8cf60c7a577c40506d511fe23f81a895db37bc2e1806880d700a40354aeb8c161702574c3230b692b9e0218b2495cb00f400d4ae381ba016a091c2090456048c74e406b83d601ac703822e95c3092c14d826494a736243254a19855636ca50bc07102192786217844e939b11ac2ca868a936b08d416949a38b1e15fa3a2c4cf0b0d1a96352874490671634327474b889a17b435147358b1a15fa38ec5d104b51b563608da2880f106c20346d1854a0a32367c4a108b51b3618583c88d8b15741f346bd8b2208ec28846bb84820aa413a46b7852615fa35ac24b04cd1ac614982648d5f0c2c23044b9899e12e2337c59104760b4a207c40f0cdd1a9e220843f00351a96204874a8d3f018c03084b88d3b3a5415e41ef844a07ba34dc243051d1a5e0a781da8d23018c03086848d1f158c344c6c30d451a1e11a82ca8d0b10c425d429184920aac148468385c2376233fce4906e519f66fa85bc8643009419b83210cf72d8c02846798a0613b233ac4c9070d19ae2d980528cc701c40844661888e14ea176c2ed05d614ea131c29b04c519761a5832e8cab104c09946538496098a328c3470655143614180508a0f1434283857e8c9f13042bf464585ae0c7a320c04d01d118c612182888a13096c312864905750d3605d8d710699141628485050afd18ae2f08dda8bb302cc2ec834c8c3335bc0c746179cae014a100c2db089907f6100857d03f9184e08180728c1f395c6df460b8bae02ca303cdcf009d0b9e2ef82bc85cb0b9c172853a8c0718b43114601810600a40f58600850716d471e806884f709ec296828280970114025460180ba38222cfc05d13c10ef6022859e87770eec1de41d380c2074a2ffc08b162d17f61068b9083b301740ec45f9842238ca029c04100a5013e020804e80ab010402a4051808201420cbc045032d01ae02e806a83ab01840ea40e980be03a2075c05f01d50c86023832086db018c1b6431f808e0c7a05fc043017d02ee02180ba86d7018c1b5406980ba01a22f4c6c50bd117d6362869a8be71b1433c45f18d8a18c22f6c6c50d1d17ae36886168bc71b442fa43498d7a0d222ebc6bd0bad17863668b1c85f71b3417d45df8ca2193a2edc6510c811746328862a8b9f1a2434345cd8d1219f22e4c6890cf516ee34486628b471ac435245a18d621a722cec6b10cc11666358869086d31b541b445978daa1a7a2cac6d50d2d149632286748a031a1430044eb8d4e1a0a23ac6a70bf90c8e3678322881f1b3c32a44038d9e17fa1d6c6bb0a490da635a852486cf19fc207400d8b4600321a6c5a100190d262ce800c8647166400642fb8b2a0032168c045168d0b261748328854f00dc6b3400380062c02143c00315f907ce0018ae8833f13142bf419d8d6218620cdc29503fd052e26481fe82630a5416541239c06183a073c4c9070102e630985f080fb0b442bd82c880f3105c46d40678c8a19aa02bc3af0701013636685ea801300245ea404b9b9207346f440098096043c5e8804b009a02f403180e10a66149c08b827f136a15cc2bb82cb00120d9c02b8155035a0674033819d17822dc4021808d057237dc6e2406780c6)))) (q (q (ReplayFast.packedGroup 6 0x3b7e2a480b718021b7636e83d49c1308340488dc4964713041d78b2295f3164470446c39cf21b0c36c471d8e3a2be276ec2251a8a10a415f4edb85fe0f2276cc1730306006a192c55b034a110c19284869c0702440914d559aaa15a230ac2090c292e7e2a28b9e9aab355458944958aa612545974b25964a1aa2275c2a9099e380a09bc13709d6107a76bc06d02193b0e0b48ec29dab03840834ed389562cba768ce3716253a961128ea49d9f105420b8a848d670e8c3594079882a01e2766cc011b32145a229c16908a51f2620a84170f91325664a8ecb886212da764c16916591ace35984fc9d8f193415d4ec5881224ca2f3c6250bcd0bbe17783729d8709045b34ec185da0cc2326c5ab0c993afe09787729d7b028c0644db586ca36d275dc4cf15ed3ae61b282f30701361620b8d6c88270ed42098d849d6f133c6de4eb5844a13ea759c4a5165d3ac62ca86a896bb2d7436f4ead9d0a2bd46d846cf897e1b3a755c1a3090d3aa60a283490c223a726f4c4bf1bd13a9e25f84629d4b04bc15f4ea3886a136c25b4bd18a962f42750c2410a8a09ca3efc4090fbd3a7e21a84cd096d3a662a2854312253a5e20b841512893a5608981069d270e8c6a2438786e60e1a748c5430a8a2692747c4cf17193a36092807c9d17156c0d2843d0926120a744c3b307911cd625f87349ce709047394b5796ae161a743c41b17192bde57b8da29d0b134c27c4e7f8652121a73ec4c509212ede5db8da29cf7105c2d84e75898a39c618585a69cdf126c2b84e6d89362cc2734ce2706c53996057825e9cc70c645d74e618746397e2a384d3082e35f272ec1691cb314fc4b04509844a05a428449619b46355c3608521170521be4b0840d10dd2586551840b10f1255e4ab840912c13956206882e9ca705a44764dd7882a375a727c2a91cf1392e20688d29b2702bc0938d929c932abc2048ac29c8f106c20a8a909c8b3914553840b10f93916204840d10e53906036830d071138fe4a9840912b938e671c8e3b902e102c4a84e398812205620688149c5326ec20489b0908f211c20488488bdb106c54444538bda38a42294e35888205d422e4e33897e10f4246845a9c5b10d42b34e2985e60f22712c80f081a24d25aac08d16a9388e1548d491b961afc2128d4d1b3d38860958b3a9c3700f41e44e19895608ec0df4dcd89b637cc6e68b02964716445914515898614522d4c5a90ac9385e154850895f72bec5a14dfd843a37f2437c40910dd384e26d85470b092e7e1208b9e9c1f105c2c245678632383c2b34e118b2a1afa707c6c70b4211a2706c42f0a82355a705c2410a9e0da2704c23b0595381e25185189c072d5c6de4dff8ab60a026d5cdab1a9136962c68da49bfb049415f4dfb8256049c3c44df9875e125c2874da58aae36926fbc1690a2f090412d42ef85de145a6f9c43509b612d2240c4cb090137ae1208dea9be308740ff4d938552364a6f5c16104b537a621e848d08b90b9e17386de9bc706040ff4dab848236aa6edce8104ba09044bd4dd98256049c3f04be7852a2f9a627cc4f10951d9e09587669baf105c53f4dd5824e372a6e9c30d0791374614a89a29b9f0a845794dcb85522bca6e4c01503c13706070869a9b7f3a942b345978b2e1aa26dec54b0552161a6ddc0e1021536ce21a8541173d365e6cb86309b5f0a946d18d910c611a3e2a0868f167d124618284909b43134c31a4d938c4e3652351c6a30d871b0c2b44d8f894a314a2d3c48f0b4d36263508d758d5613e26b6c54709a6161253bc4cf09b629da562c4cf09b62b125e4cbc9057d35ae20d8a8a9acf1a6c6cb8e769acb0c6423444bd886a136c25e4d63899e16c25f3c235040d29e65f38a789abf124c22e4cb9899e18d265bc03d071132562d186db0b0d31be2698b028a2b08e428a4c6d89461172634c4d30b6131561528e4e98a706042314c518a7e355a627c1290f71310e34484b8981b0e8c27e4c0b825e1d52604c35d06961212603c4cf162d30161558e6b1d32161a30bc08b0c2d28662a58a18975f151c5d74005811600125a8c2d916a12c160228b04805300a47234c03810a01a2203c3b5080d074e10981d28bfb02342fe4bc3804e2f0a5bbc59116ed30061548d9e83b301fc0ec4bff8072063a5fecbf90e4d2fee256836297f3017c030869a97ef0f743414bf582d207c25f9c4cf09f12fc635584fa97df13f457a856897db14e41404beb824a10aa5f4c55d0ab60cb25f3c4d3099e29d25f2c143042e065a5f1c53b05ca2f86222801a8b6314fc2d84bdf9c0a342228ac5910a292f56239832a829b05340d44bd189a6161c36c85f10bea09cc290846a939b10bc4f084d31399100e2018604979f00ec039440f85f2103c1d3435b806e0d6c02d4b498a8210bc5a485648b6316c42c24bcd8c0a065a584c0fd0265185674e861516111406280816e97970f4405d4bc99d2a15a25e3c3ff01d12f1611282be8207040c2bf46778a8619dc1e94bc381f602040344bc18bae17ba5cbc02701022e5a5dfc30b08b62ef629a83c897770fe45dcc3bf07912ede57a84f8976b356c1e445a7887a116a1d5c5a707552ece0a18196976307346a14baf89a611a25d6c4d305522c0a5d5c14707792ea60b4825f174f2c6c22a4ba58a8a39046ca4ba382ba11a25d0ccd3067233425cfc56306d2) (q (ReplayFast.packedGroup 6 0x217a376c33f0d82189437588751cda21dc346816113c11bae2528b6d165e20a429685291a9e11746f5881686a70d4c41d445b8b2208ec251851086a7116c43a884910fa0cfc36086250dd618d437683531aed1bb60b081851f291bae22d887510920cfc3608625055620a458b88171cee05841a9887b19fe212422d8875067e1b0431282ab10522c5c40b8e7702c20d4c43d824310fa2c7c15686bf1a9a1b1c2d586ed0dd62e345bb84f91efe2bda5bbc63909f22bdc1c7822703ca3abc1478de7012e2f1a58bc293030a194a22dc84910fa14fc5bb880112c2205c149845b10762c5c6d4882888b7116c6bbc87b19ff133c43c4b779092116c43d833f0d8e0a5411a8879099e3d7259bc2af1efd116e22d88010d2b08ec14a85910d2a2dda35bc23b0b223ccc34ac1130595116e19f86c10d1a116c43e849910ee164429f896113c2205c0b08d770a661ada22dc23b0b2221f429f833f0d7e353428884cb0b0e0a7c098880112c233fa098c23b0b2204c219fcf8f10020cfc22d8f8b165e14b42948d7708ba205c43a816919c9116e22d887b1b4621f473684a5095e21dc43a8855085e134c34a821d037613ec35586ad0d1a17d42268baf05e60c442788b368d2b368c43e8e6d10ee129443a842f1f1e0cfc7988f8d089e0a4c34a883b102e174473b4f31900205a440b8d61852609aa67fc81705260b2a22dc45b09563e2a22dc33f04763e3c22d4bdf86be071a22dc8011b4621f47c381c71c4e3cc21a9c23b0b2237a425184f30a210cfe7c78f931f2221ec7c5823b0b2221dc0b088010956369459785190a2220a42948555073e132c42f8f9710ea061422d881705e60d4c1be8d610482215412d83190c522f7c62d859d03ce0cfc67f80491a8207127cbc547085e3e34149883b102e090c1558e770b17188c6a6862d06d2162c1e782749f233e4c43b816109a6368c43e858f1f2221d44f08e370d2a1a3414f85d10d5613ec10e82cb052620ec7cace77102d3e460b08185102e12945b68f9110521b5c63782ab10753e4e7368f8a9f23189473b883a9c6f31bc71b89e09f1f08d414a8da310fa3e362c78ded9bda0b2a7c3ce6d1f0d3e2e6d1887c9f1339b42528f8796da3e166a081be9f07059c73b4f81827a01f27bfc091071e37127aec4310b32168c7ae844e9efb0a5411c8591059d36266c484b49e4300f479046038a96180a233c4671a5d2c3e2a58b0f1b3d0ea604883a88b6f01042db4997932e10244cc4f7b87260b7418f4f79812e03a27bbc3031d110a8e15182ba9eeb15245878e789ee7285c78b43d5812a0ee41ea4195832a11aa7b8c24305153dbe18183c89edb108c27c42fb874a0bea7b5c4cb0b611b3e18386ce9ed316443274f6789f62bd657a85649ecb090c1b44f6384863a241b4466b9852119c61a42fb80460bec3354f6186ae0f22574cae900a53d7e12482a104e53d767658161039207fa7adc21d05953d662638bbd08c1124625f84909eaf056c0f04231828608c45f249cd8a8e2732002c38d00093d560668f1e8ceb01c433a4f53853609aa799c2930cdd0c9624e8324964712b45914d8f898e363a357c4c50d5d00a604180288cf7131c799462180861882025c1cf00950dc619d802500a100060688005067235c41b8800b000219ea7a8c29d1aa53d3e0b0845498db12fc6364f4d84863d2e0578dac964310f45904f49882a367a7a3c2a516ad3d1625f84a3177d3d0e2ad81a5018b03141404a71881229c27a0c243054a189a79fc55b034a39fa79ec2a5123d3cee0d0815e9e73379c2da4f3788fa14ea3c9c2a50f253cd62ad84869e1f0c3c7874f33888205e422e4a879c8e2a1c5534105822604120f6c1cd03d93cc66728c6103d234125b2cb61183e2d9460b4b4b969612da146c1c901c20a32797c1e505753cb618083c107913cae0f286309e5315ec0864d239a22348c2c18d269e4f15ec2884f2585520a9444e4f23839a0a22601c02b18053c86171801a9e3f025405d4f1d8472081a4b6c96d11353c6e1b980089e330a0408e827c8c4f189c12d40ed81da041c08880a68d77152c35d4f17854a0af25d0cba1183d180e28b86030d75365e0e68d96932b156c785853a9307260c4ca4f15854a25ca789c02100a1028e14080a30a7525b649681cd12d90f661ec83df1add3c46126824f00353c3e14d830116813c2e1288f0a9e1b0f941ed853a9e17094c00d499593c60aac4ca4a87882e2a1a5a0cb4104d2093400d43c58aba0f14129853a9e1301c41c24975854a0aa44ba4f07854a0a223e4c7c90faa106c3e5498385520a944c14f058be21b62781c55704a609f26cbce77054a365a780c243048225e258acb151b453bfe1528c6e9afb133c6be4efd853e1d1277dc2a90c692e9e5d3825a9df326443de80b7146125860b489609def072477b43ab89ee0eaa77bc36509753bd61bf810a9de70b841964ef1886212d2777c1c5160206fa142c54905093bae20d8eea9ddb0aa415d4eeb876a360a6b2c2f3169125be2668d649217242c0b4896e9aeb1a346ba43fb8a960aa477543ad82d2152c6fb8ecd048217441fd83ac8dbb152436e85849dd7133c774c22516ad3b9e50b85869dcb0aa41738dbc9dc7156429d8be188862f8202bc4c10606015a755c4451d553b861e08eda850b36346a683b508360f542c480b50509) (ReplayFast.packedGroup 6 0x366e6cd82729c8709242df48cf9146239c7d188ce889f05a434686251f2e113a66fc2a51b461b4c36584250bbe3c5a64fc2a51cf1325e66e8cdf04e2326a000c38d000130962c68c24974f090c5d34ba3860a38622cac5411c8511b62a68d8d0b2a2e8a0aec54d02ba11b2032c06503d2325c0f58c9e9fd70bb41944fe989363cc27f3c4cf1d953eee4f3812f13a52bbe1ca8aee96df3eec1c68b6e9617073474f45e7896e2c2c144418b8532062c5a040d5815e03542f38d949ed70bb41964aed9ed6122a4c3c975130d03d6015808101ea2bb27f2c3bf07823cfa6ccc5171b3236f27f1c1270d39041e14e81069fc315a406a85ad0d913b1e76384fa8cff15f433f4fdf8af215f41654fdd9fa23dba7edcca9190e033c61c4fd99502105c5504fd79d9e2a923e1c40908160cfa3e0c7c108121f0a7eac30307113f4e184803e9fa314ac29c827e91a3234c20488d083cf017410481e71b8511be217846e975708445d54fcf8a7e3f361e482f315f53d2e1208f4a9f97133427c4fc9811a370a05ccefd1cd6075405c80e89f8f0bcc1b286749f8b0aac12480b716193f0e0e68efc9e1313247844fc18a6e14a413e4961898e06044b04fb9871e17823d3c08d1f711e4e3c982a905561e9a7dfc0fb0c013ef604a827104610b3e14b82ce820b046408245038a0608f21f2c2931b51014e1ed83e502ad0096012833b00a53eee19c80529f73083c70f44ed88e613b27d6c2e11f5901566b885b900a9065e13881969e6f11e479b4fb7866a19127dac27117c93ece28183b09f630d2c16444f7811616da117c4f7045d357610685e085d30ba46ae4ae585ca2b92029c08b00a53ebe06d8354975701845d54fad868e2f5264cc4c3046e2e0a625c98312fa2d244eec9dd131a0aac4ed49dd85520a944bd497d93ba0aa4152897c91633c9444f82ab116105360a681c6988f262c15589d883d3311c0f481e51895311e62381e7193137be17583c88c43025431046559ae237bc23a80bb0caa03a2053c119014d3eae005831e8f271e4c3ca4fa9922e229c0b489ba9d073a0c15e4fa7854a0aa44bc4f1585523c527d2c1691b2d37e60d281c4964313145904d919a9236446a14c758122048a635cc6b180131162608df8985707a40f38c74984b08dc2884c13819e3202608c30b08c52e565ca8c44981f30446128c0f03ca304a612c1e703d23092611c0f502651a1e14a86869823304461181eb18553e8e2578f309f43006400b82549f3f069411b8499037d3e760be8f529f370c2c5de86ae9dcf3b9c4fc8f99881a20e2773c40b081220ea3a5c389070a0bcc1b2874a908f211c206840b146505e622081790d5d2e0e14c817d03fd09761528ee71e2d02b612380ad04b911463468b830a4211420a4c1430292096a7cbc52104b52d8e5b18f7a9f2b38f45e14f93871a0e9a1b8c08b06e13e461548b0e851f090c0e6828e9da33b443a24df18542350c15d81c91be13e1e2188f870ac93e3e10e8f5c9f170bcc7444f878d7e2bec1798f629eb7124c21e84c51b7111760c084c708b93cc62ab85709837010460d4c21811202340488c209837010c0238c1a8c030ae4106860085c73c6c17180089dfb0aac12482889d57133c25b43a982463b2a1c8c3910751386626284629c1309942bb853a9bcf15647558327003527764ee82ab131d18de6a182a10c6d31c60d281be98d7285c59d4c45988a31c407a8c6a95eb2bd427e4d77813602ea115c1e7041208aa6afc2170bc10d0e1a18e049a9f007c028428b84920a2a67fc8991d0222fa626c06100be313222bc4570079048e0a281e502452fc6257803290ef21dc3b2812f10992f7e3c484170f092f1e42a841510a52e3621e848f08b92cce0888106908b0324007805a8f670ba4198475d8f6604bc095875c8f671ecc094884488b712fc22d4961887a357a424c043008a09da340c0330379066e261819a89af38041a483b71e3d106626b84190b09162e09e82970cdd00f601e818e888714b429b85710af21172193c443064e121a20fc41f01d2379c340446f89f22ccc226433f90920cfc2be858b171a258443e8bc708de21ea5e3c66f02262be2237c8770afa15e4269846f043a08d440084c510ea21e45e38bf088df0b2c169829f18de1b6c2378875094a2cbc0e38529054e117a4b0c33f098a212419f858b10ea130443d856112c12e3619f84c110920cfc2c58b8c96ef2ddc3a24bc78d423b2c0e6883a971b21ec7368961098a21d24b0c87d0a7e15f42bc8da30d7e35344b08801046a0b2c77e887892c321f46d186c10c7214fc4b088170ca620ec41482ab1cd61b4c1ff88688b1721240b084c510ea162c43b8e6d10fa14fc6ab843110f1162e2be85790a8e10bc59c887b047621e426d8e0d059621f414f8b8d0956369440b8b2f10521554120885f0b16096a59cc4d313c238dc346829f0d562ce25c6c57d09562cbc296826496ef0a7c7ad4b17871e3822376c29f032209f2375c5a10db5194e149865288df134c21785470b3216842d5844d175e11ac27c8335032221541a9c4af037d0cfe424833f0d821b1c35f868d0c4a16842d58d4d06a639b42c788770a8e1bac43a842f0dda11bc43d84d318de278427d829f043a0b2c14a8f3088df39b443b858f047612ac70c85190a222cbc0c88bdf0996155423788550632))) (q (q (ReplayFast.packedGroup 6 0x42762068a409e57368c36585df0d8218e41528b151e563a6a1e2cd870789426e2068818a13310344314bfb861201645fd45ed8bda2a7a84bc13905993c9e2be8f26a12b0d9402b509388362e1a848c5391e160c241e4508f881627ea846c84b081628d279ac76308161f5a529ce7714a63a6a0d3c1a71e69422e1ac83c8a113102451a5087854a18d2842c6c3145940de0c186b49f9b31d427c4a6382c240da530ca6713cb265c4f28a61210a0aac6d186bf1a9a3d24360853f1f9a298a842cda30a7e1b045368fcd8862390c1d98fcc9847308c20a841b14b93dd60e68c94961f02dc7ba4a71816e106c5874a6794e2299a2e4c2ab1dd617247fc5083824a041a840c1cd1fcd29861558da30d7e35345348f4914c127964f3840913c93a8611a868117cd2eae2fc8ea094330aac124853f1df635246e786c10d7e1b2c50c86390c5a177c1ce8efd04e63a6c0468baa9f1f133c7c7507f87fe286283ecf15130a3c5415589d290a71034429507b881a24fa56fc42f15bd41e60e68eca81ab04a406a4f8b9f1616fa83bc0b719593b8e1df8ee2a0eb29bc206885a9087210c2068a20a0e7208c2068998a0e320d420689e683130734342417785320f2481e83c3078206240bb801aa0df14ec17783c7070141b61218ec8a09b41340854a1f9442102450f44fd89fa2e2a835c51720d305846fe4eb585e62e7e7448b9e9d3f05a45d34597839a133474f85971d6937f63198dfd2069419e6aa8956a0cb055c0de5053853a414a831c05b038541860e1905f806e016a599c11716653f9629a8fe49d2b046474a505d94d21024530505196862dee179905086cf049c0578b7a81d3072410e8b3c809b092414582a1161a0af404d80f701d201341b3505b852e20ca82ccda51141415e6d28972a0ab13246e84613846a40d201dc03b0c25414e264807104093e3e2d58f8f09f541461d88b8a984b130c612504f8d563ad2326cbc50c9a3ad2826c10f021925be21a896ea097304c65142f985ae0be2824c2430b29411e0b0903497db2fb41e4504582c22c5281ed03d04d1410e60f8c3b084e30e2820c4cd1d6940fe1c6831e84c7098c81ec53907913cbe1508f2f1a8540e62a09038a07708dc81a5039899a3d9a81bc21d206b0a7403884c9040d358614d83c90d6314e4132424f8d6235841278ed90d6214e476d412d825a36fc04480d6977f13145df503389a20e8427c5023957e07345024e9790d2106c42f40e781ce389a685c15503fd254674b902312a131666858c5f01223162685c083010a342a818c0db108932d61f6805a9967351c1e44cb1996a32c41ca8cb2996b0e641c98cb4a05f1294798502d8aca1b043508f6703ca12da815ca2714f6250c6d789eca05312c40e3502786322e52812c1470422075279ccf791e72013a609cc1318612cae14c8b2a958b2b1456450238836251a344cdb10d123a7a233cd3d08ce33da615cc2b1881013e010808701a6013a5e7c0610412387a32dcb850cb63dea173c2e718dd0e161c28bcf0701366e6cd82bca043102c4a95019881a1e2225fc4bf053a0fac7224ea78542367225fd0191d4e2c7c25f48538812214a80fc875203b102c54f4a5f90aa102c52f5019853a0a6471c4ea785320a7471c8295053a211c1f684bf1d4e381c14e90191d4e10243af5019881a3a9e14e8ea70faa102c3b04ea7853a02bc1df83c91d4e0c2c43a4ea7853a02bc1df83c905e615a4360868d168621e233dc40d124912fe14e8ee683fb060411b8ea70cf612fc1be81fc903f406440f501b82e205fc00d5019854a0aac4105017881a208280ac40d10790a2e150828aa02735345814cc9825e049c41d4ba1990233340668ca28427085c1098ce696df333c6688c1f1992334c5d082d700622dba3b3c767148621e409387e4a0231f9c3df812b0ed11d6e3ad8843025e215262ac16118a9403e0798f16a01b0a94369500b854a3dc2296c52d0a6614e47ab5009855639e2803c2ab1b3d40166b18aa4a0070fb41f983289aeb151c6ba4e07825e1a72612c4ab184912fe25f8e0685e30bc41b94197842e065a707c5491c1d08ae041822a970b0e4c5c24fb7871a3eda22bc15308ad353e03f8d4e833708e40cd43278ab20c9a7bcc0f31ef13c762618f1c989b017462640a384a6028a2b3c5430acd01ae041806aa00315dc0864eeb8a923baa78ec2951e3937be1708dee9847296c20b8a5e829b05340e240818102308a5f6c52b17d92df65be8d2a8ecf1d9c094812f109d1d9e3b387bc9fff132c74544fd843a0e7c27e4ffd85423fe25bcc30b177a2de26c7c30b1b1d2fae20b8bea9fc302dc7f043e7877e0f9a7fdc0b71efb0aac1248f7497d704ac63545158a2a3df41cf8bea9ff309245884a178a920a9474d8a170b113fde21e86ae9bc70cd46f14c53894e314a7fac4a717453fce269854716493fc62698b249fdf0a8414580f315e51a76152869c9f430c2c7194de3885e11a26eec4c7052a08d46f14adf8a822d241798db11ec61afa56ec16916cd2b6e56d8add09b62b7a56dc4cf09a62b6a6bac43509b611aa0fec1e103f91bae2178d6d0dd62eba624c4cf1aea2d0a592cb2509f111be269846e83d301846ee406580ca07a462442ed9f420bb27f6c2ab16213e8e0c8821d037d035605b80d49f2f12945b64e4b835206f23fdce4b0ff5) (ReplayFast.packedGroup 6 0x5be48b84091229001e4428e7d0a8a221409185690d8218e434686bf0d8e277c23280071dee3bb45d28dab10f2089c0b74eed8246277c2b486c70d821a3431c8885000e3bb477bc49d12ae3bdc44782b51a361e4c4ee80b7168632b417980c907860f2277bc29d166632b4383878b016e2522383c23709862c4c7ae81610996071c1af8512800f1c1c2a285690d96177c36086390d7e277c2328ba51b560584776887902de37f40038bb121a13bb66d58161110a15a436585df0d8218e44ef884114c224045258edb9e5e2842530c5690d7e18b472e8a611195210624e829d166632b46fe8ef88e0f048c4ab85450ad21b2c2ef86bf0c5a1b0435086390d1a277c232884108622d0c58986911bf600c4447892b1d6a1c1c3c090d512393ad67128ffd11123a944924e258ed62ec43bf4841824621044ab4dfb92ae302e2b48b538d821a84346843116862c865898af385e62b260b086748e63271c72e88ac880737f40b08d1482df1cc43dc8a2d015700b4316824110924072003c77711be00b435f862d0482212436086a1015602dc0a18277000e1a7c5a9840302dd19d68298ef70ce92106091884094c31dec45688e31ffa22f250cc2f5086611323b1c84b0ec604bc43a49df8246221424e813f19aa39f43b388b112d339a443c89130f2a2084094898a9227244c20690b8922720a409787569163389440bcdfb1816205a442c56107f121e62b486c10d1a10c475a8b42908324644b48efb126d20be41788651c9e21e2102c1e1040920fe0f090528d6f102c41f46b19b463e3c36341239656048a149c913027700cc10341238246124c5904123a18e048c35886b7052604ec57c46b78246126429f85630d821a3411486b70a1e21041e0c53907860f0476c826690830f2476d88408d6f0ad435b88469083433c1798f4f04cd1ade1548d1a8d63048c35882930d6d1ac64208123093215840e886b090830efc869812309321ac6423813f056a346c66a88b10f25089e4ee8af28247431c11386b1024614fc2b186c10c72277c20690d3108222144188fc31011089e091853f0aca1b0431c89df0812089a4efc8fb159227047e18a0a93571f7420487e6844f2adc51d89b71402429c47841d184ca0fe2091d0c708ca074412781230a7e158c36585df0d7e3534113897f137e264464f89aa9163049c40f4363909e10345214227844e290c518900913bd089e50c8e231dda22da091cda30d821a8429f8cb9099e3aec4ee88b11d96089c57f8225039a048a0e8c3bf21a60d8c2b08a6103a20adc4378ee72192368c7b786c10fea1a8484050c9a19238a20e8c46510de211c0e887f51ea7089475d48078a723b6c86743bd881a201a114cf5305fe35820e8c5450ac61b2c2ef86bf0c5a1b1c2d58ee710de36441508f5f206601840e781d1057608a41de50d58492390c1dc81429a8b15142b186c70b56429c6a283a31409434e76d8f528feb1fd420688a6a1a3281420489faa19f374c7884e559caa26fa866c2251d353bb61128eeca1970a9465c4fcd94862a347fe8a089edf15142b186c70b561b043508aff086232e42678ebb1d560aac7e64b77899e1aac36b8b7709f50d8e13283631ede1ac614986b0a1933b9c603886e86c70fcc1b190c78ab6092c0d28f1886c70c0c1b1857d07d215a435f862d0d8218e4346884710de3b9c8478e291626058481e436386060fa42b486bf0c5a1b0431c868d108e21bc773908f1c522c4c0b08363049a431622281a3090307740af43638ad21b1c2d5849d079232cc02c848106c635e41c244818a6a14ac1cf834b090213e2847d0a705160a846e780f70ffa3fe43a9501d8156050a707c4cf1c1d20f641e8875081221aa41ec40d20390666847883c828718b405b8b1104ee050c10b81990c0a0c8c21d83b706d13bee2678efa9c3315e42bd81fe831b36ac0b08e1882f7098c1e4818d02f527464e888af039a2602861c4db1df52e8e0c28ba2a043047408882cc9fb3270420688309e73408440c4e6987d2375c4ae89bb10ea3a447a583f30fc1375e2048b41881a21aa184c87b08162a9217ec79f05521ee20bbc17706120bf40be8b408bdb375c2f64d159cee145c4bd4d0b837e35040ff4cbf997e34546188d19199a3204490c4051e71244e68581c0911f255c4988921111e2ec44894deb8a8237aa6b5cfd9082a35aa3d9c4c1075e0fa4181805707121ecc73450c184760532132c29b1ac2099418482fd1e2142f66d589349ea73d4c0c190bca17f255c0b48dab1cee25fa85ec29b21773c4413250b9824e1e7285bc89f02d2263285ac30b1c313e1664c817d046e3e126f5c5430a8a26a24decdeb206920b6416840d137924ee0c0903482f705ec6a3492b92ae226449d90a7125542ce56989c91206284c8538a4ca163255c44c8fc3125542be01981c095e72bcc85550ad931a26ec3cf8e0712f52bce5798a19025e1eba855ca3f14322812854c8c914963f0c4ed45119096388c43a450f905610344dd41ab8a2206ac287834309093cce1548efb1e661b4a853c1cd1b213cce2718d490d96177c77d839d1b963f24776413b856a04ec7994281835a0a02608c4c70302304273fc43d0cbe0b8473f50a5881a258a851c3c302e9314e2638c5282eb061c0ba801aa14324941528934a13f0acc061827a90ef21dc093812b0fc5)) (q (ReplayFast.packedGroup 6 0x50c10e80a91d7629320a1c2370986126414940e9897e15142b186c10c4a1a34132814301d241445244265825a05be0b08b131a2a24da0a1d051149904b611b84c30d01035e2518f8481532bfc2188af315f5001e00388850047129c5df40078152008c72a80a90046271c00389cb028637ac2b186cb0bbe1b04346812d01ae255a096cd651ac1035e4df87a3025e271c53082bf043a411c4f040238152035c28780d70046050c0548885000e37ac2b186c10d1a2c4c36585df0d8e16ac350882d09be1fd44899041057e0794342836500ae3f6206bc02304ca2212011c1430152221419980071bd6158c36585df0d9216b436385a10d8218940b78277123220ac38d879f134e27140938fe3015e04b418e82bf01ae097c10680230b6d09de0b78143015222140038deb05f609dc41642fb9016103448b4277827e158c360868d16860bcc589803102c21a84348843106661b2c2ef816512d20afc66a8e89069e0d741b085bf19a230845b78c1f048e0c6c4ef416f815222140038deb0ac61b0435f82fb04ee3bb40b742fb9bd624644e28af11eee3d944bd4277800e37ac0c6cb530ac505de21890d2828702a40038deb0ac61b043468795131e26444c68af11686050c4c582f31ac2405a0a1c5630d821a344c68b1302c22d0c350890f216e433c4108f4d12e102ae2568d0a815322140038deb0ac61b2c2ef86bf0c5a1b0431c80a90156129c1838d5d18a606344ab888f02863ad45bc892a8287255c3c0888b123a02dc0e68cad10fe3412055c0a9110a09940558177000e221405481431bd6158c35f8939126209dc8448a3e84ef21e43c08fc51239050e6f581430606158c13b893709ee292213bc5630d821a8434684dc82ef02ac0548885000e37ac2b186bf0d8218945258a5102ee232c1818d61217d05de217873714623be452183330c5a0a740a18b3312ae32b41208e0b095a0d741b0859504ee0ee41db8a5519520bec60c40ab815222140038deb0ac61b0431c868d02ee02ac209826512520c0c21a86bf0c5a1b0431c8ba51c4a3ff4399c9250812248a209d0c7168643241798d60815705dc0548885000e37ac0a183030156104a27bc435174902ae2b186c10d421a340558435174a435471f40ab8ac61b04350868d0d7e02ac26ecb1308622b22209c3030ac61b04350868d207210d45d290d5129105de0548885000e37ac2b186cb0bbe1b0431c862502ee0c0c6b0895714c2145c0cacedb120105de7de80a882870a740bb40a9910a001c0548143108e37ac2b184a7032a10d409f8307094e2e94209881719a9104e2538ba2832b04fc43b8cd48153211c4378195015222140038deb09ee37ac2b186c70d7e18b46a685ab082613742068775208209a43f344f78ac61b1c2d584f7081a23748208269151d13de3fe904110ce09a625687b2832b06540038885028609a47344195800e2214054814304d237ac2b186c70b42065419986c10d421a345898b430d2200c45cf8733063a04fc4588cd506ba0d8466984f7183d1cce0038deb0ac61b043468b43173e204c206894684d309a484684df82fa0a646f585630d821a3481e426984d237ac2b186cb0bbe1afc3168d4d0d8218e420984dd081a102c02687ac89bb393c3b044139ffa3b9a18ec43509ba0c7423442699bd6158c36585df0d8218e43ae840d081601344f84195886a137c0ca4143800e37ac2b186bf1b1a050c13487bd1486104c51c4269800e050c6f585630d7e363431687671b9e1ec47e6841313fd050e432840d151902a60038deb0ac61afc31687f1028602a4134909d109909a62b186bf0c5a1b0431c908f1dcd050e6f585630d7e050c055887b10f210344af414390c6252c4b787ce8153001c6f585630d821a3435f862d0fe21a9414c817d1baa407442687bb0e6629245898b43006229040548269047e050a520cfe10252290280ec0071bd6158c360868d0d7e18b43f8817d0532407481ecb4305e640f26eaca2f10c637543e750d7881a2a2a3f8c7f114a143565648b12a1a72bcc5a150cf85e619d27acc30b03023d62498c4350d8218e449890c9174a0c2c51650c990f2223a863c8df176227ca85ccf0f0a2d24a62b186bf0c5a1b0431c9039015621e47128ffd125102ae35287eb0156259a6aec1851ab924e635289390f7602ac5175039929621e4549483f830205e441f40e98d1203a481c501d8fd62a4c7fe8a0e8d0307fc1038d410d013ef60038deb1edf158c36585df0d8218945958f4fa0d6255a076c0c9014203b23f8ca990fe23ff450a4f4b9b563c3e0b08f9a974b1afc7448e0a815736ac0558ba49cc706147cd487f819200540ed47778eee2ec43d7487b903621e443f48518a0a0e023aec85f0eba372a180c851025e21ea0c5c1811cc60c04187818a9cc70a6481e4dd9863234ba5cfcdab05e6112c5cf4c4f885e398a3b1c7631bb2313c51f4de3899a378c7e54ef78a72433a0fec4a303f9000604380009abb3c3c0bd44d78b1e1a1a04ec09d09ad2ba60228fbc8463011411849df80822ba20f3c08303cd195604d865492df15147a54841811a3572398c54d12dd001e4428e7d0246277c003816f0ad21afc3608731108238a4776c68d1cba10c45a188a3113a0bcc2a18f629083302c71447318246277c442800702de15a436585df138e1cc472c81611081) (ReplayFast.packedGroup 6 0x177c3608639032a15142b286c10c721afc31682411b5a36ac01688491cba059438088bd0542350c7af85a904ea08240ea85f90c2210bc04e8f6486c70aac637431d809a290c18e840d109d0c760268a4b0452013413b88cb052739744ab42779656013413b800706c60a4c4ab82410a8a159436086391b5a3fbc2ac429387da15142b286bf1a9a20ba13bc04d0a8a3dbc0268a43009a09dc52a85450ac61b04312800707e63e74512895707462bd410e89bc84ef01347ce903b1ce6255a0bec43116422bea026c04d07da001a0bdc6911de21a1410a8ea8809b0134731817b009a05f413b8b2b0332429c35c88f484ef15142b286c108622bec17983c91dce0ecc721417d84520136026814786160f247cd8ee1214504b60e48688809b13f40bd8147009a15142b286bf0c5a1b1c2d585a10d8218e400390b3218e0fcc4f290331a8a1cc437f88f5112a22e41d18dab1b9e3d7c5aa8bee809b051c0bd812d009a257484d8633024a0a4a026c17b028e04b40be85450aca1b0436585df0c72375c43a840b009a0662096c54515f62e7c13b8efb0259051e0a3817b063a3ce42a285650d8218946ca841310ea03f46e54413881a144218ec8791c71099683d8810828f05ec2a28265094e1594360863913ca1afc6a6868d082613f42ca814708ca393c8554147800e032c18e90a7028e225218ec5450aca1afc6a68e4f1409051e6d585450aca1b043128d95005a1afc316824110921b1c2d0863917f2429c1508dcf1b223d7c47f8b0d028e10d42b38db3063a02743d345958a8a159436585df13ba0aea27ec5450aca1b042188afb10f20bcc1e483b31c861cca253c4f503c6129c27bc1612075129e2a28dab15fe1c4c3888f3282f705ec42344038ac61b0431290b884cb0fcc00342278c8217520f9c21d181905ee0f9822706163e6c0bd81612179089e1858f9b02f605846d58ec483e715142b186c10d42189434681f3147e10c45a18b1305e605841318675044d07ce0f989dd210907ce2a2887915fe2bec0b082f30812098c499418b8a2e05847fa417d8a8a159436585df0d8218948354143824e0c02096d0a5103902a627e9034800f02a400380ab932226fc66f897e800f001c7318402800f02ac0548265000e1b3406bc50f0fea397417d40ab8156062c06b80ab02fa048c00384bf015209942b0812d0ad21b2c2ef891309920afc10e8b83040e35041f484b1215d035e2b480a904ca001c055812d0246035c09f86c10d421a3464c81c9097e130c0be8237040e143c48983e916861a147c2803305e60d940f988508157001c25f80a904ca04fc2b486c10d8e1b2c34686250bbe1654055814312c204b4287891309920fa45a182bf13ca087425382070066307a0a1c265000e12fc05485690d8e1b0434686250b2a02ac36585df028613dc26384bf12260fa415f821d0d0113de2b486bf1a9a1b1c2d581e309ed050e054856104ca04fc003812d12260fa42588cd4825b405c4c540ab827e02ac0a18961093204b43b18cd48b2b05840c08b1310562464732879e89ef1c5438b828b1325137e0e684db1d95099605482651aba35841798569172642b2132c4df04ca02a400383bf09ee16541f485690d96177c36385ab0b5a245c66f890c8b5b16b42db88a71e5625e22dbc5b70f2e3a4c3b645b7825e2d345e28f248b5b27446d789808b2b15a436086a1113e264c4b88b0b1eb6263a27bc5690d96177c27b8fcf21661e7c4dd8ea5115113de7e7898c89bf3d14201c007077e02a47e790ac84cb3d6405482650ad21b2c2ef86c10c4a302c18dc4031231050e0a180aa84cb001c0f180a90e2a1c5c13289930ad21b1c35f85ab1a9a0a2e2678ebb19723a3c58b84f884cb12fc132898d086215a462886c10d8e058434680ab025a050a054c0a90b2a137c114828b0b2a02a42a285630d96177c36086390c4a001c4ab84f70a2d0a2e2ca80a90a8a158c36086390b5a048c6ae831b0516373c07090828b5b165405485450ac61b2c2ef86c10c4a3d3a2cac0a91486102451c4559881a282227bc4f71bee3cbc3668a1089ef23e43bd8ea71179137e3b38dca863735841798a1116922852054c0a90d9a001a183c1bb017909960c08961097e02aa113c9351bee231a096c4ad0e0d02ae11b84c3015604b2054c00701520c6c1138265060d137620687f6844f0c6c6a486c10d1a35841798b432186089a18dc00706360994846431b8a8a2cac2b186c10c721a346b082f3168642a2183c7631b9503a670a8008815302a400380e90a8a158c36585df0d8218e41838777063628144ee8d9c8637429c1508d9d11e90c1e2a285630d8218e443c8e2311262ec449240e98a8a158c360863904ca42a2054c0070a8a158c36585df0d82189405480e9060e099418d88190f16049c59d431b89920efc25f85610a2e05846e9805b027e1d8c05e8cd5057e0c6c10e85591eae07fa132c54504ca158a253c33b0762334a18dc12d09610c1e05485450ac61b2c2ef86c10c4a09dc18384030f150c1e201895d025e0a4e6e7892684ef15140c640e987d2001a054c5450ac61b043468007015203a43c087b9048210c47c58b4281d315142b186c10c4a03a4132c6c10d1a2d0c0b7c2f3177103a649b8b19109502a600383e901d215142b186c10c4a1a340b78007097e158c36086a1206a))))) (q (q (q (ReplayFast.packedGroup 6 0x368c360868d162610c436385ab0d4222fc44484cf1d763aac0b28e0309f1140e6d186c10c721a3472e895708622c4c0c690b11235107e039841f0a3e157c22a441f883e140c22a455f9b461b0431c8e5d081a255c7e189168a3f147c20688b68a3f397433d45039b461b0431c8e5d12ae3f0c405445588aa1024205880088ab23a420687fe883f1fdc72e880c878b105c42e43c193c2404c34543ab8d821b2c31286390bbe01321b7c76f15be1de2195c23b093231c2184c94d1236360c3c74075856a0694279836f00e90bc6039861884d700b45744269917a41244824153873a054a125cb1b16fd08a610783aa844f0ed47b240d980fa036413d41d1846a38520ccc6a720fa0c644be40df9ad6134c18d40a785ca029a061c2d11c624092053cd6f0cc1024e04989ad0a9a273a049c54f0aa22a72039c09307d601ca049c0df0126089c2bd826a8127037c0538093049606940618dfe814f074405340df80e6024c2ab80de830b0c24206840910e1060e20488f480e708a40534011802201ca0b9c11902260422091c1ad04f5037e1258da90d6a15dc0b9818503060bc2053ce451656398c05340c1985631ca053c1230126029c7708da90d6a15dc1e28ed8814f06640498ae104d215841fc80930d6a05cc77090370496351c76c80c10b02043c06f81ad014e09ea14cce370dda27320ccc123049e024c570870702c2066414c908c8333024c383824f02c20cac570829903323cd4703901e8657093c0498ae107da211c29f85630d7e35344378ee7170e432c18d42f1878232cc7048d870d250a6e2a1854115250a6614c856315fe1b04365868d0bbe278456c8a15120a433452842998a363142133cfcb1b6a1a3a130c4f9049b0e7c0ca41fb8eea10343a941ab9f4e311a0a9c09b083d034663a84fa80cb01940678c0e8127024c1f980d0812703441fa826b01a2054c127829b100e099c14c8e271dc20fb406582b5000e260c76c809301ba10845438c8d19ae2e5c631415384d6098406887171dc20fb42bb81ab0abe0f044038152835709ac2be80d108aa3b841f68261049e0a6414d85770af6126419483c1100e099c0d58f37038a140c0fd867e81a31154181826108aa1624127826b056a0a6c77082f10956369c2aa905f065604fc0a6824d03f63b64068851f056a04fc0498c8f18ca2e5c66c451f827e2e8408b811f0a3e19042098375197d034640f907d12fa03443538117204d054e29d826702a6111a178c24f04d6098438b8455061a3b841798589056a0a6414d813f0d72417c195824d1e2205842dd83f90d0215dc17846b988aa0d6c127826b0b12098438b845505e6312c14d813f061a3b8415a85771e22099c1fc816105e21a0634086b91c890bc65d086ff05e23c3238bc18518da14dc133424d84ce09340e146ff9742045c08f8cbe8d272b9413346779b4e199e29583c88b1309ac127829b0af6089c333426188aa0c0c130445587820f22130c24f04d60a6414d85770af61c1c0b08173030a060c1308693044e0ad47708cb31a8e0fac223832d05e614ec2dd83f50a7a15b409f8677027e11543458d4d19b21d9c3a285890b0e1094562469384d6093c14d86668b77207c83e89dd12fa1bfc4f083eb07ea1a4c353813f0f2616ec18c834116c2045c0398b948e2b15f4388c3b107111c1e40382668dff27744c186b98a7e2bf2353c987055625d44ea4503890a140c0e241c38352070a340c793056a04fc33bc7631999199e0038e4481a303443c9426b84d6060c77090ba8c8304fc32045118a221e72320cbc70eb6335a308c4af16d9175627485d48bf32a1c69c45d595b634fa2dbc1cd09b6179a068cc3d19aa034465645ad88122ad2215c3a30855029e08e80a68b53149c82d45678ace30a22acc495095615622caca7714f1159e677833919e515665b690c08a233464655827119e9143e1088219042e341a27ec021003e3102253c4cf16490bee5be82fb173230e2209cc3d1a6e0ce4697431b9d9e0c6a18ec4b11a790c6e547841b1fad0bee5b88335186509de5b58d34844f154c73741d58d4e3c2c5a241799c22159201ccf9b061613147968387007232cc0bc8072832b1a343508b431d723bc20c6c53f099e40b20bdc6851d960b641cb8b4e829f327c50740d78a8638b2055d035167a2e2c784814f1b923c82026d00b201e3a02003c04d0156001c7318007009a15a436086251f36058406b8409122e39dc4bc40d7922a027673b8976800f01340038ee10452143c2188c511dee05841334007813a013400385690d821afc06b818d01e2032c1f6817a831b10247148fa91aa905ee31c862502f62464454897b1bb60a3c7c18097044e02ca0bdceed12290276026800703c615a436086bf0d1a1894350809d0a1e0bec2188c5116861a440ca816502da0bcc38c882907da3a2420580ad134a3a447b283f320e628641a4817b0cce2e141b583950ced027604e85690d96177c360862503aa06320cac40d013a15a436585df032a150c0ea83ed104907562a183ed1bfa3a644d381611cb10656204840d013a15a436585df0d821894413818d831a0c6a04ec5690d821a84346898b131a10342188c5116862bcc410404d813a398c02689570a8a159436086250a2e05847cd809d809a21bc11480070196013413b831d12ae36ac2a285650d96) (q (ReplayFast.packedGroup 6 0x17d42d58de316a11e562748d3c83a339b434a84d709d20742085c10b039237023bbcbef08522f22150c2a10b591d9e36b8125090514762188c950a3a179a3b1d0351bc22cf2299c2a50b59131e2a582ab1ee911761128e168287050c80841fd898e14c4293852f0a6615dc4b081fd03021174274876300ea00241bc8307860e081a03ac5330a4e074415a80751ccd19b67dc866c8b5b01c414e85ac8cc70a9403885ad8b5a192431c8dbb1ee116b678b8e9b024a0874331903501c23152068c7450db616ac64a8ed101a2129a250c4a1177d061e2d68ac682eb05d40c3476388c215d429d438580e6255a060c93512c60894449406580ca0e1406046cf8d9e0fe23aec26712ad1c5e0b08fa28c831d7442d864114f61d8c513824f0e2e1d8c513824f1286190453d8da30d8218947cd81610ecd1d8e3208a7b1b461b04312807312861d8c3b3ce7713d91d8e15b864114f6368c36585df0eba216c0b089ed20563a6c0e481e520a623623aec40b14c91d6e82286ae8e330a7c26b46418c820fd43e346418e3219044f642738a9609cc7828d9e8c8329bc121864107d6267c37f875385562c3a320d07514de19045138737825e1cc4399c3eb0dfd1cc67b98c9e8e3301cc4a1471794e6250c72e88d90e2e058458a89ec8e2f01c4264856120a607245f3902a8e230aac2f3470789d22f7237fca5b0812297237ac1cd16963a02327cc6909a613e431a864f15ed1bce0b48e770c5216644f046f1895619bc06e90c08ddf113c82746ed87ea00f2375c91102d222822e8c5df0ba2176c02646c59e7a24ba27ec4fd00a11ae620b8a168d6b011c03183931c3d0c061058bb282870c04094814314890bbe184855b02e50b8e72c906682e70c240b9853507920bcc1848173085a2e3a0b9c49905de0c0c18682ff1e7e3f941f689950aee172c171803302e50bbe24c83c90a6214e47f282ef00ad1a4e61b8c3b080a3072347ca87039617b2342c473065d17fe1c585fe8c3337d46ef83d107323eac5e545818f3a0aa43db445b9bde0cb2209c041008e30d209dc39d073634b201fd05f079100f601e83f90c32155c2818ee11ba6006c7858e671e0500f601e8da507f100f601e83f90aae132401f85710af6116c20981b1035a04ea22dc07104a5104e01f8ee1091a116c0d2832d0762104a22dc13f084233546118c3b1912034c3e0403f835e06d40d0845b0b0200fa22dc1a51dc20fe42ab81a10d0909de13b8c3a807b116c01e42538af63ca4087810a807b00f401983f90aae15c42bc8711034a0fe4770803d0aae068401b8252807b0fe42ab85710af23b8424681a10d1e2ffc01e83868d1f08f40e34685861a094e1e382530035116e34281a11a8e0c340d284b10aae14e47b581b508b60ec417d425384a6362a342c1a1034a12c42ab8ee1088e14ec6e98f0a8b4f08d449d403f807e32ca246c48d0b4e016432f81a10b76422a32fc3591965169e2d3848d0b76197a340c53f09a63d9a32fc2b304f604447b086808b4f0acc2d381b3091a197c340c42119aa30f469c8c8b01a61f2232fc1111fb916ee29585ba8b4f0acc2468fdd022201f22afc015001e063a246c3f9059b0acc166445b884213a42ca8c231a7510ae1ad83c8878b3a5c20a83c483e707cc21540c58aba0312193ca6906322af20bac17508b5061e591848d08b505d62518de9030e06941938f0b1e8605d222dc4f308b512362ad8e33091a069473f442b9b461b242e786d30abe10aa051c557091e15c42bc85a7173615cc21e81a50cbe028c17081748cff00f41e4467b8dbe39e2330cc491f8e36221c2cc41185607ac63d40c584a60312063c0c7022a3f4436242cd9dc2190426b858f16da36943088661059a15f41d88373070919861d8837302220e1413d81b31fbd19062c7864085a715e42be82d28c9f0ab47bf4641852e0acc84b46198aae16ee29c8f188b13105c375458180de32ca28fc1bb037240d2130c4cf04c1140e12881a11e31122e0ff81550379120e31c83a4883301b465b436581ba18ca184c007039701cc0e542af8b2213041818bb484d3122c1a78482849b133c3a284a7049a1b5a12cc071052e164411c8de50c9d072e074813901d218cc0748297039604f412c84c10b22193c6ad8dd307920c0c134425986ca03a40e585690d7e36346a686c1027a0adc5dc83c9076614fc3468419055e10c458985bf04b225446b183088833189415785030a3e10646038b1f110d10662818cfe8397072c1b2c56905e61b043468b4312ae113c45e8365115909a602d80bc83972ee42c080e9052e09a42c881ca84d303a414b85690d821afc3468d4d04d23b5c1578b131686058417983c9196614e486242af92ae113c47c88bd11c6402445642698ad21b0434686bf0a7e0adc134858905e6112c157844f1ec61062157c503055d16265c08b430a0624122c0c0e9052e3a5220fc5270afd09a658989571cba09a2157c8971126226437886ef055e221a20cc8b7117e1bcc44e86f5055e22ea1d2ced51ee10abe6d186bf1a9a14fc20c84d31d5a36847b383a5055e37121b2cda30d7e18b436086390a7e0aac7c38adf175618c2074c00710de107c14a8da30d8e13247c781851b461b04346886f1626058420f829509921a8436385910472066c7ae81c909961a141b280e90c9d157e14f8e8c8a3f) (ReplayFast.packedGroup 6 0x13e0128c79005e01dc02885b3000233c41ca83210c32119464e807b19d219e467c84d519ee03ec320401f80ee31e40348ced005e00046788025009e327400f8c2901ea046c6778b35063d046e1f1832f023a33dc6758473043633e207acc7900d233b4017800119e200441ca8025066601442d98ddf0c8a0d2c677401f809e327400f807b841a1fda027c07b000233c40348ced05b231e40178063004a02547aa834d009e30a407a8c57026a33a4104811b19ce03ec0df81f70d2d04d60a081b719ba05143e38ce682370d7c1d8404f9ae216e402740fb8a1613fc286406982363ebc03480ba81030f8c1a14069985231e40008cf11242004667a800119e200446778047072601a40408cf30ace0cd46768cf7037606e46748cdd01f6048467540fb811e00046788063026a0e8c2fe88410c35020667a8081000233c40088cef05ba0e4c023806318f22e741d88cf70a1613fc6748cf9011a083c75786651c7a0db45e184b318ae14140fc81dc80d301a467a402798f203ec013411b86fa0ae462b406988420044677800119e201a463c4081802233bc0008cf118f20ccc210806987960f847bd83571939004617c83dd06520bac5fb83c88003046c0088c5700d2332c63c80fb004e0004676802f004a02041418c28823701a4665801118ae31e407d80271f6200142ee8e3d0c2d00460088d7919dd00460348ccb06ee33cc63c8025023632ec02f80f306e20dd41a7812119d6084c1068ce903ea00440ed437598f201a4665811b197603cc02f834f06ee33cc000802517160dc40908ceb03ba084a1b8c38d008e023c214862a8237046c1a7c37719e600046768335071a01a4665808f18f2009467a834f084e04cc1d380f30ce232ec70e860f1f6d0d5e6b98f54869f000467680250bf617dc72b835706e230a41a78cef06a20b221a7c5f706ae0d3c012800119da17ec72b83711852387467a806919963edc30785ff0c320d863008c9c869f00046768333066a0b24677406980d2315c1bb8cf306ea0d3c67782f905910d3e1b084fd004a0004676834f18520dc42d98df517961ec227ecc79012a0d821bac00119da00941ab85b306e230a41a7c0dd069d0d5e1e5800119da377c6fa8fb7000a33ba1a7c069069e315a034c001177201a2141cb35050501a60008c79021e32ec07c8027068a01a419982c9166901a60008c79021e32ec07c8027068a30a4676802f00d10d1606e835f0b4a0fe200fcce9037633da000cc79004a0de462b8001003e33bc1ba8cf3004e021407d8ccb054e30a42b384fd0b66044464e86190f610c7e5b18050804f31e418f8cf3010a31e4013802515d50c7e04a8097193a02ee08b8cba80d30094141401f868a0b22005c2e120060fe2002cc79004a0f2c1f18f1f19390006000835719ed00061e58c79004a000403483e3193a3c7c2ee8d711c7a16e46a78c29054e16ea000c5c7000202ec61440018b8600140008cca800b31e407d801e80030f2c67785c3010a009463c802700a20e342d98ddf063e002c1b08025000a35c40008bcb0f62332a05dc37918ae170c677838d079600dc02d8c79004a0a9c06d8ccb193a2f0c05d85bc8b870e7c1e58c790ace0de415387f518ae332c06d8bc3193a17047008f5480d30ccc16485c300d200dc65a45c386660b241e5837918ae170c1f18c9c8b8731e40128f1f0bba043c71e85bb9786332a034cc2906660b241e58c790042009465d837506f233cc2e28c57010a327407c85bb00d10ae663c80fb004e009464e80950c160ae22c6c58d05d3126459342b998f217045e140f598f23d547ca85dc810331e41ba83770c2e33b462b85c10b86380423a808119760ae408b82e9193a0f2c7aa408198f2009404b8081081203d215cc11b19de31e40128cf50c1e3c7c15c461798f20ddc5e18c568c1f0f4415cc117193904d663c80251f7e0ae462b813506f21ef42fb45ff87a21d2a073c0f101cd075e1b881d70bfd171e1ba8cf287170de41c583a68b8b0f8c2b3450d99f2083c67442839a9e01fc14140bb9bbe37d418f800b0175007e0478025003e14322ddc67d1aed08be614860f004b19846658025045d16d61ae8cf6804b009467980cb06aa0d7c5dd85a58cee0ec2117c1110f663272012c661199631e4012822f18510e462dd83c8804b0094065834f8f4e00ca17cc34f19ed08be0678360804b08bc64e87b3004a33b433082a7199508be33081111995009662b8085019600941998335067633bc6148cf70372016c0dd8cdd002633a40f5802917aa171467c85a5041e08ba012cc5705f230a401586611996201c01286170b6a38f42068c0285f3315c3f88013006a337417c8cf686c3044464e42f980560d840dd8ce9005217042e386570a4a0e4467c8bd505f233ba3f8c0cb0fe1201e1c787b1822a33d2330c6610f623272330c1170cc230a406586018f4e31e465d80f3160200cc66e8c5719ee06ec67486010fef047467547f586b60d6401b9063036e3bba3f8c7a700b51f1e0fa81da8f7b33c403188408f6730a40678c788f63033463c438b871633c23d3c36119ed1e8e27a8d688e97036c64e404f809e31e2330c0d318f1179e21880710e960e7c3304289839a133c14485e70bb6146c36f87448f2f133c7b68e8e894f153c266843105562ddc6e68587094e1a3436c86db089a))) (q (q (ReplayFast.packedGroup 6 0x6ac14b80e682f31eb44bc89f1016e047409081791955066e3d6897913e202dc633811f191205e620d89f8826f0a9452c413587e601fc1f8811b8fbe1fa2047c4c51b8d01fe1f9811b00fe023c20487dc8237128408d83f31e6a0abc1f9811b07d21f3404785690d7e35343dc8c9f0f5d046e04783f302360ebc18185690d820fcc1778b8b0216113c1b7411b881201a2047c3f300fe1f9c08d87e10922023c3f1411b87e60fa43e585430ac61b2c2ef86c10fca01fc3f3811b0fc6125c26083af032a132c62285130b2208743db8e9b0f59046e1f9808f8fca0fa43e585430ac61b04350807f0fce42546f9407f87e6023c3f283e90f96352c35f8d4d0a861b9c372833300fe3a3c75d8745071e0834048866c821701cc0274101881a1d62047c3e907e6023c3e8853f0ac61afc6a686c70b561e5a047c53f0ac61afc6a68e0f07e610243ed4069881a1d7a028cae1009f01443c780690f061e24027878517be15240478956809f0fac027407789a6313c75884f8809f1e44028878f009e042c3c5406980a21e3c1f88791009e04043c5405180d2046c1f881330f061e2c028833317be046c4ab81330f1601dc41985310842374c1438ae300664002099c49f177d046e3c88f45009e1e2a02ac45b027e205c6684051809e0fac3c8404f8ac201442b08309009e1e344ab843100aa1e3c62881610655015602a876b02330a544ab84c90d6101562b081e300a901460288790809f255c3c881190f02136c02741198f2236c436385ab0d821a844ab84310a82355c0b082b70dc61b8402a84db03c612dc0e4819b0f1e193c3bf40558f221dac02a87810396368c360868d0d42255c2188b1302c206343c7832b0efe137c3c6405580aa1e42085c5690d8e16ac2628f5b06161d743c641019cfa1e342a085630d8e16ac18284c50eb903ee127895681eb136c4ab40f391820a9446640ed899e13242f340d1899e0342073cebd01d903764ab8b0b124902ee039891a811f0e8c6be408b95f6255a040c9630812256203fc4cf176d01de03b84db0f1a01fc3c882ef00d101fe2bd82e880ef01a42bb857b00ed01ee0e6851c80ef0a5c7a887810ed61dfc0e682a50a39015615b8051800e09b44ab87810a7e368c36086c70d7e1a3435085a11a9a01543c58b13086201443c684db1aea2c0c70984691be62f941cc82dd07fa1222028c95700a21dac6d186c10d1a1e0400386a10d7e353402a878b162610c40c6878f000e156c6d186c10f021a8435f8d4d00aa1e2c0b98069a0321d5202ac0550f1a3a2c265804e80ab255c7098df307fa1e1a028c1e31b461b2c2ef86bf1a9a14fc4ab87810dc61b843bf82a50d3a421c74d874509c2138c7e4404fa10e1dfa021c29d00e2042c82940278a8205e423540138032004c0c740258cd630fa00fc1611719001621a84db000900461a38ef2801737dc31286490a96090431183690c5a0eb46cc8e170c063b346bd8b3b0432088c1e7839d084a04da002c1cd04921c42000c00105f2007a000c0111852007c0008cf100c631e4012800b19da009c1e5804319ea0e54002833b19ee33cc1f18c9d0762025407d850b15ce02246744005804e31e40088c290042007c01280550009010e01383dd003d009e00f832905d60f24005c01f05c2002c1e583288017002c0138011185233cc0458c790042007c01286070009002e00f8cf71de6126c0054027803e009c0408c9c804f007c0008cf119ee3eb467c83970022010c6144011804e007c0088ccb00020d4406e82a700660e0a013c01119960a9c5dc8344803f0044665811119de00446658c9d004e00046788cef009e17743328b85003e33d42028cbb0022043c665404f993a31e40128f1e808731e404a800119e2018c01283b106fa03ec62b807f15cd009e1e887b0803f004408a8cca8023010c676804f00a232740088069009e007c0138c5719de01dc2b380db006501de0008cf105ba395c70e801f19e6023c63c8025207e03d47898c2880d30b841f183288023007c0088cf3084e023c63c80250bf604cc07980ba80a3007c0088cf3084e023c63c802500a238042fd8b0880a331e404a804319da013c00880251eaa2f2c1e58e0519dd010e027801f004e315c0088cf3084e023c0008cf1072a018c01281d7185200cc028833519ee33bc06d81bb193a33a4021822919f21a1400285e50a4a1e8c276405185e6023c1d3867308ea039c099404f8022007c6798427011e0004678839518f20ccc0278ced005e0b64207404f8666007c0138c57002233cc213808f06b208bc338838a803f00046788c79004a01a4676802f003e013c199835f069630a4677808700a2395c35a404f98f201a4676802f00220004678802500ee32ec04b80f3080a013c0594077876231e40128b9d022e327404a8b9718ae01dc043808d185233a428382370202389a03bcc79012a007c0008cf100220e54031802515ce0f2c1e8807a809f2f047bc401f809e30a41af801f19760464675820d043633a47d98cf8803f013c6148011003e0d7c1e580f519de0ca4009805b01b6327403b800119e201a467682d918f2009407986550cd22bba07ac0110c1e0f442ff8360809f16d4024801f079601a45ce804f166a33dc197847308ee33e47f582150a5a339a027c069003e0f2c6768011009e01ee6778ee10651) (ReplayFast.packedGroup 6 0x1b0436386bf0c7216ac6a68fc30f2e1e6c4d58f450fae113c028426780e60fac1f8803c84bf07446e8425583da31ba06ec43d01b903f67218401094d026626782a91d6e09042a586d70dbe189435085bf0bbe365425a82df01320af407e85d880ff0c2c03f8bba849b04bc39840a5814a0952063c113018d069e22281a6812737ac0494247961e148c76f41fd8ae607f20efd05d045203fe07f84a507ea40bc2bc8e351f2e3d1460883eb0dfe19040ef824702f2274c45989eb0f52383c1128fbb16b9091e126824711a6230c39b8770849b29b43e287371449091e0e68d04845f39dc7b28161085a1aba07fca6700723d1407f8f450c82368c36386bf0b5635347ad85950b6213e42118a6b01d63bfc51040ff8b4e3d6c6d186c70b561b0435086410b2a16c427c842301fe29ac5368b0b11a508a682e8bbf0946129424986411342266c6d18c690d8e16ac74284231331076e02a812d12c61a54060412d92ae030411780c112c2257c0968055018237747cb81c90d122592096c055018208a44ae81db12ca25846ee812d12bd076e060822903b5091611a8ddd03023e22114c9170452251c2a880c1099205e4155824c845301540e5822880ab255c1118963018201544af8961045f25740768e3884530fac4b242238446259402a895f1c72030441f82ef12b9088e02a858d12bd0156060822300aa25946d186cb0bbe24d40f1870d0e1e428431a84e509ce05e478b8fc91d35088e02a89651b461afc6a6822283b7363c4ae405588ca24d406081db12ba0fc449f883f07d6251c18c805483b70fc40ed8963127e07b4111d0a118dd07b621784d30dae1b6436d868d0bea16ac5c08baf066a13e20edc3f109560fac49f8947063211940eb405587ea01520c5c54f09a6086a06ec553091e39fc22f40c18316258c4ab80dd12ca076c48b80c103b6245c0f6895d0316258c449895712be1334263817884370aa477441db81ba25940c581db12c6255c4af84cd03da1e5425784e907d613344b28bdd0dd9076e06e896507e203744b281ed07ea076a0f6c0dd12ca07b410d80a3122d086e4ab818b12c603744b281ed018339b406084eb126907b606e8965094a257c0c5896312ae067626687948317062c4af80dd0b1a25920c5c17912ae03744b288931b4a001448b40dd8316257c2a08893033a258c2b286c10d420372054c18b015106760c5895f0a82159436086a11e8a06744ae418b9eb625740c58e3881f30aac14440a992be368c36086c70b561a8471d8e0d02c2158407c82f3033a01c40548f1d12c506760bc889309be255a0c5cda30d821a846fd889302f20bbc4b1817ba102255a07ccb4912c900be0b484310486073473b8d670e3a18a4311802f033a168c7268bf503da12dc25d8631010603e410d83971c5505e60758179031628120bcc17901d60c240bd418b82f605e44bc8073124a03ac2a285650d8218940c5417b87e228320bcc0eb027a12b40bc8bbf140905e6075813d02f227640bd8a0d00e6249472c817913b204f4039892502d21a5445b417b89522db20bcc13d01d605e42508a0482f303ac1f88a0d00e6249472c8161044504f609e8a0d07e203aa09eca0b00e6249407583330e461c9409e89d902f20fa418189f10a8615946d686c10d8e1b2c2908245048e1a3431286a10b56177c12f81611fea281472e816d089a22dc6bf80a905b220ec20583f314121eb4778817b1992360426886151b7d088e07583e913e2150c2b286cb0bbe3e6c1118ee682f305e407583e913e2150c2b286cb0bbe08a4111c223140908a601180ea844701cc4928e5d1cb241a445b417980e62494075883b015e05e209ec13d1dcd05e61f987ac827b282c07fcda30d7e36346a6853f01d60fcc3d680f1056e09b41f489f101fe27e42108e87083613643698c8907aa0ac466240ff822e35447b083c9191632b41ac80cf187903ae0058f5b0016281c0758f45141503ae0758a0d001615042b186c70b5613141858267141103ae0058077894a2efa005ca050016283403980770f5a2494075883b081627e2075c0eb13b239742b488b70d821b2c34685df1bfa05840bc40eb827a18cc111407780e628140058a0d13ce249403b89d91cba15a445b86c10d961a342ef8e59143205840b681651bfa15a436585df0d8218942f187230e4a20ec66480af015a0afc1a4840b0b8217bc01480eb01fd01de03b8073140a002c50689250d2a088e72e88b6841326d4089868680ef002c50680cb00e6281418489251cba22dc26482351cb205847508be7034a00cc814400b80e6249450280770016282c10488b702d239b45038b67047e3c04109c557053108262c781f789ae044c4da417996262822005ca051b4a002a03bc3f500e605e403b81db9fd206562b981da80ef2814039892513b2279c0bc8da51416281c26986ef116e01dc1f589f080ef13242698c4f00ee1a641cf81951411076e1f5803c82f30fd4039892507d605e20cdcb810d1a1aac3458d4d09a631bc2378d6d175a2cdc27d400b833601cc49284ab00162cbc2aa83f502f1002e039892512f22764504800b116e08dc3b1883b1b260fd43d6400b886201cc49287230e4a05a4005419b861228320bcc7ad02f2066a0ebc32f1a5d066e21089f112f202dc06581d7107602bc0cd41d793e227e420d8d191956)) (q (ReplayFast.packedGroup 6 0x10bc2cc85a113c20c04235402789a610bc1368569004e1a0470686350d8e0c042d085ab1cb62ebc742838d0122079a13cc159171109ae155891e846707845e6405d80ba0b6204cc05d013108c602e8620845b01746bf422b80ba0a2a106c05d0c55081e02e826a83ff01742cd41fd80ba08c20f8c05d1efd079e02e8b0483c3017419141d980ba174a006c05d0019074e02e8e50837b01746e141ad80ba0eea045c08b0c61066e4628ebf11d1065e7298954825705a458e8516824f04ac0948127146504ae3da812b0fa9055e206885c82a325644788e5d1559027628b809c8283343c7d98d36821b0f6c75e405987f2016432f40898a963012017c05d005d01fe02e819a80cb198c03f40639b2e01fa030c76704b9017e2be837f02190176031808900ba1a8c348405d8112017402f806100c9018e044805d00be018403180659b461b0431c86d10e51018e04486a302ae022402e82b700c6368c360863902a1018e04480650d4a018c28d85210aca1b0431c8fa100ba0184783872680c7018c03084ba80cb018c03084bc80bb01742b4808880bb050402e80650d8201cc3508639032e1a440de40658d8201940d681750e5506b603986c10c722fe40ed84090e15019631c806502f21024390406580e62fe402f8e6b0e0501760a081ad0d8202240e5863900ba1c6c393805f00c20a4202ec05d0d8218e4032807300be018438182910e090196360863917f205e441f806480bb1b04350806300c212e404481cb0d8217ac02e80610ea21c0478781f0835b050436081ad07ca1a843488639037b074c4ab41ad80e61b040d681bd12ae1b0431c81d397f21ca20dec6a101120184344869f1ffe1a920d6c63900e6065e5fe871282af022403180611886368a0a8c05f00c21cac368873882831cbc204872c818f0f4435340a9825e1aca045c5db0cf50226044807308121c2c02f80610e422fe46b3863d02c2168c7cd87470d221d0a044c74f00e61d041f5873d00be018c0ed817917f218fc2e6840681070fd42464065881a1ba201dc0730106019401d81cb1b461b04350868d1cba14fc045817312ae0584225818d103a0cac40684df1035020e03281cb1cba2b840548da30d7e353436385ab0d821a84204892312ae10243cb84df01020bbc4aa407d8f2e255a032c0651cba01cc762805480cb01cc72e81db0812337c491405380e639740ed403b9cba103414140298b2204e2009c01303ce00a403e84ad00760efc1e484990ca2031a01dc0cb07f1004e065807d03ce00a40d680bd093212b4251823b056e13d41fc83bf03c20a5416083c903ba00ec3288413002606f40d480190282014c0ab810f209601941ef837316be065c106822d0c3a186c7178e3d010630b40e98c1c810702240ec8b0718b9004e1df83c90ca2077405e81af002619fc22b8001028205441ec810f1e1a0dcc62684f32096143c041819798fe32840678c2e8107104c0cb8083011230520cbc2330c3e186c72d85e1032e32c20f0c0bd1ed101f60d6823b00fa04745b241ad805212b406581e706b62eea014c23b0b22032c0f0851900522c8c777402983fa032c34a81dd04760adc0d6835f006600a20fec1fd03ce08ec0e28df90346078435e847d08f211fc0ff807d022a044406583e70d9e1a3c5af41ff823a044c5b241fd847607fc0fe8af883ff044c11d866f03fb13cc79340299a1e3184682822b0c3a38f40148ce483cf08ec0658da5092a369c25586950aaa43040fe884503fe41dc065803303ba079c59488e083cf1bfc0658033065e077410382bf03ce13cc69841e78df213d418b8d0f18c2079c682420780662ca20ffc033065e077410381ff1652228a103c033165222aa0ffc03303ba2ca46ec88a083fb12546d284ab218208ec2c8835f0a32078616981131fbd075614481da82ff12fc0adc071209903161538fda80130fa406283ed0012075416e855d077e056405383c882b32c0405e40c5801205fc0d280c502b20b74771415980120efc70d815902b6005c05e81b9035a379a0adc52f0aba3c6c09083e704f202f40dc848682b3002416e855d07c60a0405e400987da0fa40044075846a06f2004c3bf079200240ac81a520c100260ac84bf077e056c2ba83c9060e0de400480751f3e13ba0adc15905ba2d14238855d077e2ee46e980c517c5056625f82dd03aa0fac0ac84b1098608dc0ff8207006602f42ae83bf168a056c22382e5079105660ea83eb05ba157425f83bf09923b840f08b451aa6111c0ad815903fe0b3c1628fc083c30efc01f85ca83ab0efc0ea830f0791075616e81fd168a10fc25f818103aa03145b481e1036642d20f0c1810882078470c42dd85ba3b8478542dd877e374a167c2370b2504e609c82ce8497092c6fb42d9808a357a15fc4db11c50ae605b87c08563129454442af80e6252a14cc07301010a267408178850701cc0ed42639cee05e20b9cb1312ad040622786490d563b7203fc28302f1014636a86a100fe1a3429f805102fa01fc6d186bf0daa1a34218844d05e601cc29f804f1ec60402028c6d50d1a01fc5898161086211341798da30d7e01440fd853f0ede3d8c131804e80ff10243eb856100fd0146204806903c601440b9828388121eaa0b9c6391f8610242d88d630f36136c4d587d91e8a156c0b987d680a310543b987ab1b46) (ReplayFast.packedGroup 6 0x4cc32084d306c6022436b86df00e618e42ef888d01323c5c0c08df101ee0a7440840318556092405c80610a8e08a482e803101ea1bfc03983f5111a1f0461280b7099609d47828b02806310bc15580610a8e190426983631c6e2f4404486d7008a064c721807f05b6027c018822c81eb0fac11440b980c208a407a814503ca04cc82e83f50f821ccc21782ab0482151c7fc8a710c5e16bc31286391c861b7c28b8b190c620ee45818165042a136c05c41e581ea0514155864106c61b642f8822907d61bfc7fc816a828b018445980f500c205120b5c3f50f81051683881450c821c7c0b5883f20b905ae5bd807e828b08a41fa8695184a1f044e984cb1f763b9207ac22901ea190482b806101ea19040a282290a8e36941fa8695184a1f044c2907d099609745818367024a1b5c411829d0905051682c822881eb018446884d309ea119402080f5028a0a74383857e828b214c52f40f58452163c07a907300121bfc838884309a6151c0a2825d10aa10a472f40f58452163c2bd883f20ba03b4512866313d5034621784d316060b9c7638ff30db21b6c04681e7085217d43068baf0a4a3e4a030c06101ea1904068822903be2b740b4823f0486084c4b9406180e603d432084d30a8e08a448f816307d61bfc0308d8503b5018636b86a1161601820b1c2251e8d03f603b822881eb034411480731b4a244407a824312e503d61148da500e60fd43e08013130a078c099905d0dd6244412d86231a9a0fac37f89991e2a39e2068c0f501a2417421780730a8e08a407e864109a63b0c384826b123e0fac5818e370492022437f86d702d6058c2df809f076e1a341168b8081fb01cc11483f50f82004c761892e81eb01cc068905d085e04ac07a80d120ba10bc09580730552151c6de8b5707821b5c0f286391dfa247a068c547045204cc32084d3043608a4099864101fa16bc36f836301a2274a07ec2290132034407d87c10e660904136907d162103ee1fa822881a308a425280411d6614a46dc4099845201cc020892f0b1e3acc20f829704c9018607d8a2480831324068905d00820184039892f123e223415280990c82089415d86490d4205ea068c57d045215d439a8641008201842bc8073125e247c4468957039a089431b902f1221018603080fc813315f42ba883304510186264804100c2230c5128ec90486274a030c575045215f403088330c81018626480d10dee235c21884cf00c22284120809880c31324068857904523fa446a80610ff5051677f85d10dbd01862a380d10992235c267857d11660a940308efe81a31bbc0b4822514a6133c4f540999d6e0aa46cc80d10dae1b7c0b681650c4a177c741809881a33adc78286ba80831324020824f12ae09841148e6d0082131482e899d11ae3b0c53a404184c215f406884f50452010473685948083010407ec4c520b901060208261049e03f4488814520da228207ec4c901f90516114857903ed03f602082490862093c2be8579035a05142a780f916722ddc044888d02da03f20d6ce6d0451051612480f911a90106130857d00820346320824f045239b400986f10f81010627a8229099e010482e8e6d094a1e52020c2610082093c15b82291cda266c4a0854b04823b24068871911a9010621884cf09ea098412782b70afa15e411484650a8e13a4140829f09ae2ce43ca8b7705961bac34686a1043a06ec0d98b43167e3b2c27d8c3f000200c40a286ad0d52010413785f50bd235345d781ad0b0a0f3432d42818a8e0342025c09100950986166822984c208a413681de8453098482e8a67000e093c11485450aca1b1c35f85ab1a9a3d143208f4b00fb01f4096426194ce15a436585df0d8e16ac36080730502190414184c904c20b8c5368161081a21640388dfd17ce2892141c5690d7e353436385ab0076235c3cb88d28503299c01d88d114ce0c242b486bf0d8201cc00486ff0a860b8c0b0828114da103481d885885031a84346844902fa2d0c218826505e63d8c005840d1069098e15283a4848b0f440e9418f8832063a102c1db0c6205e2006c439086e1404006419f885e10d456a4159881a076a054c26303b5024e04180931eb22a4a049c0a9030e15a4360862500e6252c0418093046e0a0c140903481272a6c54580731296024c51780a9030e39640b080830eee103410e903510c502a61fa80a90aae01cc224808307e2140c01e85750aee056405e8bdb17e20812054ca8b1352024c51782a900e6252c0548c011e922dd2054c093145e020c36b86df0c4a177c8358e2110c5020e157808305162a4a041c19f048a1f3c4708289012628bc039894b151602a404189a8851301cc4a58093145e369454580a9135109161fa819f830e0a24157409395164264049858f052e09145498eb30a4e067a122c07312960914145c8e1153241b44fa42459532024c34a8a9b048a2a4c54580ed2131024e545818705162a4c14889a90126100c157429185162a4c0c382891296103457088628517061c157803b11c20a5411a89f50ad21b0431c803b11c22c540b0814b206a0724431869b01c62a02054c2410152096c6fb81611f362a4a054c12f0c4a192459d40838152020c51740a995362a2c11283f507e21f3c05486fe851315a436086251f360a060b082808507435c43142819cee27d20f3c54709a6)))) (q (q (q (ReplayFast.packedGroup 6 0x2ae047856900d201f436385ab1d762fcc10e839f015503d6047806901ea01f207bce7702c2010a03ec0f701fe01f409388ef011e15a4360868d11d62d0c17984310d7e3a2445a853f1ec9049e04780791cba28d47a98aaa80fb3c3c07b808f0ad21b0431280ff1cee27fc75d808f0ad21b0431280ff1cee095c07b88b5044a01f207fc0f7011e01e4039893312ae3d4c44840fb82e6254a07bc0f700e6256207bc08f04ae0544787808f0ad21b043128e77140102766d186cb0bbe1afc6a68daf0d3a2e1c74d9087042a02341ce81e880fb01e44998e7713ad01e6039807d00f2254c4fd809d011e01a407acda3162a1b040b086390085027603e807911d62a7c03e807300f2254c4fd8243011e01a414b8aab1b461b0436386bf0c7216ac6a68f230f2e0a7c57c8aac80f3023c01d809d11d215a436385ab00d203d42c583f307da23c400f807903e503d637d85690d7e353436385ab00e60adc3b9801311e208ac477409d80d208d404e904700e6419c047409d811e15a4360868d013a058458a8b1313fd027611a903500d101f607a808f00fa368c36086251f36058458a809d02ea280207ac07d00e63d144ac407d811e368c35f8d4d0d8e16ac0398f9b02c203d458a807c81eb05e43cb89fe81d3152c15590071fda39ac2c3815304e9023e0478abb01d23d1455740e9940601a407b89b901f628f407a88f3054203a207ac0f5140503ee50180f71372023c55d84c100d216446ad8ab9086209644798fc30c76093c229895a81ef023c55d84c100d203dc14b85910afe03ec47980710472379207dc0f71572280c83683e512b503de5018a3d054a01a407b88f30b5a03a207bc0e9140628f40b48d971571023e07b8aaf06162ef4501808f00d203dc557883f11e62ae40e684c508c21a5c00f84f5154e0ec41d18d00811f03dc0478aae81ef01a407b8a0311e603d6039895b048603d207bc0ed157103a6039895a813f0a7c13e4087936204cc4db406980e638e4074809f1b4a03fc07d80e900d221a4413875f04820aa4587808680d303dc07f8069024e03ec0748d9318d60fac3e440ff87ea03a207dc069108d03a6034884701d22a9c434807303b615a41d5817881d33e64039881501d2058458a8e4481d339147cd840d01d215a435f8d4d10d600ec3ff8009193e217204fc18500d2211c04f840d01f621cc41c80ff10ba0f142108731025e1d7c1fb801f07462d6a07fc09f081a03ec1f5887281f7027c2068cdf1071027e03981db00d205e45198869054a0eac1b385690faa0fd4553408787d62172034c08700d239142b486c10d7e14fc312809f01f603fc4748e5d153e05141858e89045e04f20a2c09f010e01a472280fb11d203fc72e8175153d04c64778e5d155503fe039809f03b503ee07d81e3013e01a472285690d8e16ac15b873f01fe2a94098858302f20ab427c81f109f504c62b486bf1a9a14fc3a28aa281ff021c07ec2b3026103ee0348e450da60a7c098809f154601a47229005013f01a472285690d92173c07d80fd0da616c414f84cb0a2a027a07ec0fd081a0f1207dc03900d2391403980ff08aa01a407d8e4481ff224401d895281fb01cc71c80691c8a021c0048455007203ee72e883c80d30fd403440d193f604cc5004069810e36940438611003e0fac068858f1fd240bc034842101fa03fc1e280fa81ff01cc057840d14fa07545508a9f0c52168462740fd88420c6c07dcbd904cd01a603487d4810f021c074807301f63d2c71c40fb904e03de20689ae81d303a45a08a9e81eb3b2455c4087810e3912068c0731c71021e1fa83eb010e055c53e408780e603440438915009e02dc7be8922810f0344210808701ea02bc4138ffb107103d61f88417003e39b43ec831908b634b2043c069082e15241f8801f081a209c05b8d950c4636341eb8319010d03461f8807303b621a44d787d504822c64311862d1fda03aa05cca7f02662a1204fc86f099e0612043ce6d10d9018655e803b11ed010604381fe806328742678a1a803f03d437f809f003e01cc018892f01f61f040978731123d00c60398031003e06b44a0401f8062010400f822900c20b345114041803e08a402080b901a22db405e81b9171103460308a1e817303f400f822907ea099a030c03101a227a405c8041803e01041148161171a0182068c01f04da08a40ef844900c202e400f826d03be05a404f803111aa0a9420685ad10ad02e600f822907ea03fc13c8266813f08a40188a6b0082027c738905c813f00c4535801f04520266224806187ea3fa42b98266803f08a40308e6d143e08a44cb8099003e215403981db1b2605aa00fc22907d6265c114809900e6076c120809f01e21cec03080410dfe034431280b90a2e007c82e40d1855218bc32486d71af62c4415d8c011b7a0864046841d041902e64cb809900e6076c04f81250c4a18e46fb88d3053a098c0bc409f8132265c154806104520af4324864b0c4a17c403981db0482145c35d8d7b02c2064404f83eb01ba417204fc2291bee234c0bf83f505721bfa04cc99701f61f040978c6b082e03d437f4089825e31aa030c03114d6266c11480f50dfe0fd43e08ffb13d100c601880b900c201041148073111a24446d280fd0c82417412f892f0d8a0342018c031017201cc48f40318172018402082290062) (ReplayFast.packedGroup 6 0x23f43a681db086205e401786f48107020c0d283030721020e2648073098a026426484c1098a01cc18183e9011e020a03cc3e9011e01e2051c9051212009c480407980f2130426483e9093a01cc26283030106026604c8957120a240456f88bc81330fa426284c9098215a435f8d4d0132024c0308e0f120d02662b486bf1a9a0fa404c88df11ea3614481409980c6009c47d40838ad21afc01d829b0106292449b8a4b086a3d8c4ed408380760a6c2b486cb0bbe1b1c2d586bf010602640308edd15a1026621a904101023d8c5094083807615a436585df0d8e16ac03ecad31dba2afa03cc49d098213141f88073030e020c04c807d00f2028c4ab85970101028e12180a315ba2b52051c2430b2e3b2456b40798982286c50e84cd00f101f6527807d14ad02661f4808e810713241f883e901062334047c3f30919020e26483f1093a061c2bc826d06660fa4467854d11fa01cc44d84c5033e0c0c15b808307e6046c4608d9d1ec6191a041c4c907e203ca03ec93d1d92090c4f14079898a410432686ab00f204bc1f9811a80f32b0c22781da800f01e401c800680f3001c039830b177a20fc03180c10eb605e203bce1b05e1001e00381cb1c52000c6d186c1081218e40bc907f1cd501a650987971421018e204800380f20fd4055807d00c6000c4c487b5145201cc499824100fa018c001898914661d4c4eb400585f6007a001c07907d601a41fa80771cda028c001905500f20fac1fa807d0106023c4db8a01156e2acc00288f0811f049c00f84e9049e01f404c808f017226cc4768ab113fa090407c40b983da35b2047c069052e01f403c83f507d6039c2c78a831ad6133459c8caf02d2023a001c1270a62374c21084e900b60a1c06f8002814716a4769408381062a7a04cc07d01ea2452041c07d13f626c43eb8ffb14fd01f603c807d00e639b47cb8083155225544fe82430132065c5968ab0813301f403c858f014601a2041c07900fa155c6d38f970b1e01cc0348083155a25645008099014707447a840998de623c2041c07907d601f403c8f970b1e049c039801f010625144f78a7f0486095456e829f0d0e236a041c07d00f23e5c736812700e6007c18c83f5007a0cbc5e9407d80c602ac51480790aae369c51d807d146e049c00f8e61146501f6031807900fa028c51a407d813201e2031c07300fa01e4031808312a604cc4ac812d00c602ac06e89150172013a06ec08300c601e406e80730266254a06ec07301ba020c031895312b201e425280a3033a255206ec0630709020e0398082810f042414682028107021c031891500f236944ac808900c6021c48a8079089203744aa83f5010503760318087122a01e46d2895901ba0894448821d00d203fc0c89047139903fe0318087122a01e46d2895901ba087407f82550782007c0b0835281ff018c152892281bb018c043891500f236944ac80dd12aa134c27d86a91a9a3bfc49140dd80f236944ac808900f236944ac812d0936049c00f83a3028234f2043c0dd010e018c03980f592b222444ab892301d3092407c40dd810e018c034807312b203b44ab40b98552018c4a28951048d02262678956810f0224065807900c60adc039822307d6021a044c06300fa042a043c06300e6013c4a8808880c7018c03ec3f500f1018e05c808700fa018c074812f00f209042a582a901fe366c587816103220fac53f83f101b902e6043807d00f239d4098408780c603a409780f502d203fc7a08087017204044db40b98892095c03c807d01073fa41f8819480fb03d4031807d01d204bc0b48f41010603fc500808780f236944bb408381d203d4080807d80c603a409780f503c601e403e824105522cec587864707d635340418c6f017101f6031807d01d204bc07a8079010e26cc269864c81d303a403e89af01ea03a403c8a9f02662a9411284eb154503a607a816901d22a9422e8225135e294c09e40e981ea018c0b4825700f201a407881790152090c3118d4d0c5a39346d280e9135d04c603e89b0824f0fc403c40ff84820aa431340f580d203d407dc29d02b503d615b88e9033602ac46d8731116902ae1f5807880c702ac3b987db01ea05a403140f58fb602ac3b9807900fa1f5c3cd813307f61f72055c06900cb0a74032408f914a1dcc05b88da80fb01e4047807d1b4a2ab203ec069011e01f403c8133107e23c2047c08f00fa23ac54f807900d202ac0bf83f1155229fc068ce61003d01f603e808f01a22aa42a384d302c627ea068c08f015701e47f4857307ea099c03c408f977e129403c407d80fa2ab403c80a3156603441528243156e10d42db407d9b4a01e604780ab007601f47a280ab01ea03ec0e6808f00f228d40398daf12a503ee03e8f4513f502ae03480fb01fe02ac41f89fa815701a407d808f0ad21b04312807d015601cc04780791266337c02a40ff80d203ec07a8c0b011d03ee45a8079118a023c34e85690d96177c74d808d0df601f427a9087041e03d427081bc81eb03ec07a808f02620e1207dcf4500f903d603c8073147201a414e89ff0cc6255a055c4f71ced01f6034807d107e02ac03e808f0ad21b04350868d00d201cc4ab80fb02ee254a055c06900fa023c2b486c10d421a3429f80ab156e05f455640ab811e01e4034807d0ad21b2c2ef80f513ae02ac55590691cb1)) (q (ReplayFast.packedGroup 6 0x2af2021c019001e051c0118007006a0bfc5f4855b0aba15a435f8d4d0086024c024ca49029e2af2021c023000e157469e8147003e003c697831909b62a5201dc147001e060a01acbb90046000c0a3800f003215a435f8d4d0d8218e401a840901d602ac51f4035828e15a435f8d4d003201cc00789371292424c49340278ad21b0431280730069006e00c85690d96177c36385ab001e240403e8a4a8033006c01b802700e6003c009858b0031006e00d8037000e15a436086a10076010c0d2800100c615a436086390c4a09b4039800f015203040ea8ac111ea2afc0c68243005a0a3c791843b0095010e0078063158223d455f8b0b00c100ee2b486bf1a9a1b1c2d5800f00d204f201bc5690d8218940398f9b02c200d603180a8804f000c15b87c28037001c14a823500e615a43608639003600dc0b080350992052c24581c902aa036414f8631004e081201ac01b1eb2002411a8073001e252401a81da806f006c7ac85690d821894004823500e6003c05480271cee252401ac6c3053e3e0484d402780363d640048235001e27cc361829f1f02405200dc009091900663f080510fd9003e01d83090ad21b0431280191cee058431c802701ee003c00d85690d821a3422682f300761afc29f8f628037000c20585690d7e35343608639004e10c42178883034a01d4055884e8033009c2b486c101f6000c34680191dc2009c184856901f61afc26483c9070e14ac29c83c300de006c0048003081620dc0d0828480330bcc5a186b6801f00640078015004615a4360868d004e32cc1798ae3168618cc43740198092000c011801f00760c242b486c70b3a1b043468027006a0bcc01b8b4308a201540048341003200ec0b68023003e0c24013804313ee0c6450a8be11e7e147c35b4043834209440b085690d8218e431286bf00863a04036815f085a14a4041886501c6027c7b8406d834209b40e4869b0c62025c0718865062607f400040559dc2006a01ac02700aa00d40b88cb280ab009c02a807101de009c184826d0ad21b04312803b0046007c019806d000601e40aa80db17d901e618480230066009c03785690d82007c01d86250d1a09b40f18079036a00040228149011e33f463e8cfb197a0bd417b820b012e08ca047c045018608441688b430c0a286417b8e2f03c23a7474080e5012a036c6494079837e0684659406d83ea06c40dd800119ca34946458cc71a0a01140a4816d05ea025c108823280ab009c2648ee1070d00ee18485690d821a34039817302c21a844ab802708622d0c17986750076000c2b486bf1a9a102c0048079101d01362048054807701cc013830901fa04640404027809a009c01d806d00e6004c3bd88f90b160ef2036c073052600ee02681cb0ad21b043468b1302c2194c0138013007611542c580510ee9009e03685690d821a3435f8073004e020429f808f08622d0c1798f63117d023e0368909004f01b404780271179023e2b486c70b562fcc05c8027804e01340e585690d82189473b816d00da3a0431c868d0d7e09b4224853f011e037404e80a281bb15a436086a1099e358c77883fd000502e6026806d0ad21b04350868d056e22f45898fe718ea3aea04ec1a50002030c34d86310097025c0fe4027809a072c039806d004e225c0d280011112255c0e585690d8e16ac36086a104da0adc5f98fe700963aea036c5690d82113c036809d00e6022204ec5690d82113c14c406d8ad21b042278299009a01cc2b486c70b5613ec27c80910d82113c350868d056e255c0b9907907510136039809d00da013472e8081044a3aec4ab40aba0162e1c1ff8002813b02742b486c10d4201340368073010205ec48e409d9cba01b60368063118d026611082a2811f10cc1008f648107150c113406d809a15a435f8d4d01061b1c2d5806d02f21e5c45e406d809a15a435f8d4d0d82020c31280730a7e0a9466f874500aa1bf403680a8810723ec66f88be809b020c026808f0076026466f87f88133020c206804c811f020c026803b09b9020e01d807305de023c44480831115023e2248003081205e456f80608107337c0604079901a424c409404d8ad21b04312803b1002231c0bc86cb0bbe18e4039804d03b501b60b2809c80b3184c2b98297017a06dc6f6405780460fe2029c409151100e643088251d861ff2017c003081228aa011c3f1004604d401783e9000600e420481791386172454840398612368c35f8d8d08122a2477589ba805f0fcc18183c9078614e429a853100da3b84017838700060fa403c848d0072015c2b486c10c4a0fc42c9857f0812014c02c901b03f23cea02bc303075e015c0418d7917f5020e1e48cb30a56140a036c303005e01e42b486c10c721894031807303b602a40bc816107923b8402185350a720e1c0368cb30342120202cc07306060fa40548161196601640378fd280a7000c204883d00a6115203cc3f300f20fc4722407987e20fa42468079095a10842fc407987e2164c08d8303005e0fa40018421150e01e40368ee121220f2465983b30a5614c429a81a10206020c274906f093a0d2c0d3408384d22b6c6488cdb0812033436e8a9080f30fc41f48a87084200bc1818fd5070e0c941ae85d4805f01cc26483f1010601e426284c106060f2429585351c9200bc2658db715b500be00184091596) (ReplayFast.packedGroup 6 0xa5c2c78575091a40841f8905f06f6116424d80110ada0f1c127802d16ca009c7ed837f006a305460b8c35010a0e3400f808f00ee05c405280a6803f001c04a856d02c200dc16181b318260004103821704e2007c0e94037a0ca392a01ac0070b1e02f477a8d58805b001c1f88009183200b465280df01b6329c6548cad09361972016cc19195a009e00383f10012126c008808306f63f6a00cc41b0031006e0128d2e803310543e5400f8936001a005c4ab000f051c0368007001e01cc00c800b00120134030804b03b601f464f84170dae1b6431c85f317223c1a007cf9d0169001e005802704ae001c007801b013203b4029401b800e021c0018fa50151006603680190036132412b8071004f002c02a401b810e006c00c800702d2090c03c401b801601b400c80f10012022402180350036012402387310d72327c045824d011a1b5c31286391cee3a047b8802d012e008c05980e70bae2f3a00cc02700e602d400c402780e6012c005804d054a00240308007008e076c20487310d7239e4011808d043e1b5c073801f03b21a84033836b0145002e0438009000601bc0058027081200dc803840b0dae014431c80591cd63bf407081c9020e2cf41638f50804f002c0438003004e102401d8037009203a40074029884234d2005c00b034a002484f848c804f002c7d080070982009c24c823b0d7a003c265806d00c600a40bc829f00f5009e04f80268017002c04880130017015c274807507e60c74004830b177e3e6c26280810372002a02bc00900ad0246048858b00d9028e0c4800e811f309c64d80cf18ed020e06e8b7281030b241d883808063023c34980dd1a5a33042028d28804b030461e400987d60094039816f0d9a0fac003800900c600c203ccb2d001d00c60ed80ab009100960bf806c8017020c2748075035e03d401240098d9a01cc00483eb077e0f241798063000e076c74f817880130fac0048031001601241df83c905e60fb40488007001e10c405c80a3008636745a3864880630fac036400b8012002c013c0630091002e03980090016001c0b4844f0d56001c01383e9077e0f241798ba702f2036401884f8804f002400383bf079201cc179808100f22e9c013408f81de34ca029c027011e01cc02985ad010103d669380df1a6103ce65480cd19a503be69a8405198503ae0498abd12ce1fac5248417048202dc7c840c181ba34da005c00b0181007e189801e81cf0c5400f40e5866a007a071c3a1003d037e19b801e81bb0ce400f40db8676007a06cc3a3003d035e18c801e81870e641224069856201a201fc023007d004e0398012816b030c04081e3016a01b2061c00f0186001c076806c818720fc03640c18102003c03e80c10046007c1d184f90d561a847f38ea3000e3d6c04140a38b16028a05cc29f01120a5c57c40b581320062055c24b006d02a620480488147004c048409f84b201b204ec10502710266261809900e301c4043c06302f101c6038817f053a14cc0ed8061054a1ae43988c9f043a049436b8639010d026612c805580c60152003c0071c9100c600380308123001c08d408f800e04da044c00701e5020e003818680fb001c4b64079800e242a03ac00715b501be0038e4680db001c7224069800e2a42030c007129d01560038a4680a7001c52c4051800e21f2026c0071279012e003892c8093001c47e4043800e233201dc007159900de00389c2806b001c4604027800e287200dc00711cd0066003889a801f001c0318aca801702240404007801e00dc41e8063004600640a3800f000e01cc51f81db204636bc0054007828e15a436086390c4a0064039800f0036001c49b80f71191001e00d80070822403200dc147001e22e40bf8421000f051c0078003000e102455f4007828e003c0018007003215a4360863900e6006c204804d21a22af4121828f080236ca00dc01b02fe00ec001401b8086000a003c019028e003c01185690d96177c36385ab0d8218e42f5801f0006010c0bf8027000e012420490d1003628fc3a48ac111ea40cc04c8167051e07345e2865903dd001e0018043004e05841f68147001e008c00381a5003200d418685690d96177c24c805b0382087420490d11d3628fa021c043028e003c0294049803201cc0264043800e01240d280430ad21afc0258537050a000a025c147001e001c0d285430796010c2b486bf1b1a000c2f683b507a60c445764049828e15a435f8d4d0032003c02483cb004600d4779801f063234b40a383cb00a9010e0a38023000e15a435f801f001e14f42ae855b00a2018402184cb0096035c18c8abf082e11b2030c147004615a435f8d4d0032003c20881210092001c2b486bf1b1a1b1c2d0801f063205741eb8191016a09ea028c1470032003c5168093152a136c02840438046001c2ad803505e6051c2b486bf1a9a1b1c2ce801f0032003c021839f067a0122021c0610086008c003855d006a0bfc5f4855b0a4e051c00f8073001e00f413b8d2d06ca06ec18c81dd00d22b3c50781cf1a0501a60a38023000e09b400f8073007a343413b8d3b1a6a032c04880db027632241188caa80c3001c2ae814700ab003c2f640438046001c01a82ff17d2010c2658023000e15740a3801f0032003c0258d2f063228b4028d08713e5012e003855b0aba051c00780931cf6))) (q (q (ReplayFast.packedGroup 6 0x3fca006c035005e10bc095802b0fce1f2c3ba800d00ca1d82015c42f02560aa401587d301b23fc2015c0d717d6105c2c4876916b23b34531877c804b1e943cc802b0f3d007e00c801d006e008c004800f003e00bc01287a50f3200ae3d0802b0f3900be017804700960124015c0d70b1100961548054803f01cc01b801d009e00243e6879f009a1f8420b803a8033002c00c8037003a008c004800f004a1f8c3e580d7003d00960118009004a33542128d38804b190c0908d2f00ee346a00cc009006e0074089811500310076007802b022600fc00e8009004600dc197805101e20454041802509e2011401982a700c20174691404596be412c2c18c3e804b0024011832f006e002c034852b07920bcc82f802500f100fe01b8113022a008c1d880690a56000c01f904b16be1054036402b804600ac02d804519a9016e011802b00b60114656405b8056008c0668c8b008b002c1d8402b805632b466a80cd191500ae00e8009001e00dc0118b65065e00cc0da81bb0372000462c802b00b6011482f8cce80b700dc011905f194901160668c83006e008c82f402b808a039462d8d0919c200ac10581eb00d6038c2cf401f8016007a007c023001d00ee12082a91d9a2d6438b8272801f015c00780430af600ec0ad8075076200dc02b800f008615e403a8e4100b6014c02b800f008615e403981c5038e068c0c7403b8076003c03a806707620072033c0d9006e01440338cd4807700dc0078c8b001e008c03981db00ae010c01d879d015e20a465680cf187a00cc129403b801e00ec038805580aa346a01dc00f007601cc0ed8009015e000c210807b016e106c655407b80e6076c0178a8910be0aa42848d1b11ba044c319403b801201d44e087e7151e00ec05b8055194501760728c5b1a5a34bc0428c03071e06d42de805d0001018668880e51a25006600180610032346201dc03b0552270203ccd1f20be30d2002c00501d5001e798800680ef00140cc40758b1a001a038c0050b0101be00282fc80db00140d540699b4e001a033c0050285018e002897c80c300143c9405f8ad6001a02cc555000d015e2a98006805f00140174055800a0ad2029c00504790146002813e809b00143dc404b800a1efa024c0050f6d011e00287ba808715c4003403b800a291201cc56f000d00a620a8a88803b001c1fa80090006007400c8028803b00747ed80390222334a01cc01d1872034c643401d803a00e40798c868073001c1f5800701962f5c1f8884504ce129469b401d800e00742ab80cb17ae0444089827b04fe048c0da844304cd007600380050196044408a8113195234d468b801d00660fbc1a880c71a5500760658c5f00720074015805b06b2348201cc039000206d469b4039822232a406581131a2e09c410b810f1986026c08a8d35054e348401c8ce3036e2c0462c8351018634aa01cc27103fa3ed416a82d70c1234ac6b8835106520f2c05f403787ea001a006c2a901ae2eb4269818b17a21b5c36c8d99008a18942fa8d95015a2ebc058842f001900d62a38549012500c62578006804f1294003401f800e16340eb401387622f5a008c03100050016003858f0412001c00283f500220d541f883b10ab2001a008c035006e009c003800507e20fd4008877d20be007a008c011049e002400988af11ca23ec44c80d5101100de0038035000a39b4013830b000e00441fa81fb000e001400883f1049e0fd4004803711ea2254454880301aa237a01bc2f3006e1bf447b807f114d00de06c8c870072044408f884519a6034c8214035804e00141858007006a004c1f8824f001200147368ef305e6004401b803b0086207405d896b129a04a406b80b719a2044465340438086272444080d5152d010e1258ba9015e20c201dc1db1382092c5604039990e03140794037800e00d401b856d07e2093c00480051cda3bcc1e382f300220adc01d833f01b22f5c695807719c6201406b8039102500ee0ac80af190e32145d480d9064e01a201bc00700260fc4127800505e6004415b8c8b006e010c057803b03b5010e19f803b81b234da01bc037110220c4125881c806f02bc0ac4035800e0014185801107ea093c0278e6d05e63cd401a87651d861d5a01ac40d04961e72016c0150abe070a00fc0071cda12ac86040058006001c00f83f507e20014019802d00261c5200fc007003e00140dd8f8c805b001c00483f5003210841f88005003e12340da8845005a044c2048510805b001c00f83f507e2001401681bb00660b4c1c44005800e007c1f884ab07620012016c00707e212ac1d84005800e007c24d83f10012116c002401f805a001a008c007003e0044016c58f0cce15c200fc0070b1e0fc41fa801f006606ec04e401f800e15b46d383f10762001c013800907e2004424d856d003e093c00282ed0659009e1668006803f004429883c88023001c14b83f107ea00444d1905f0179004600383f100222cc41fa905f06f60024779801a8023001c2b68ed3000e116424d8009002215b42ba8297078e0bcc1f8824f07ea163c246905f2042306c00f804f004e00dc11a81b300be0b0c016803500761f843f787eb01a21f3201dc1690efa01fc3bc40358eda05a43cf402d800e163c64b879f0f4a2ce43d04027800e15d414b84590ada0f1c2c78d5300ed007e003800907ea) (ReplayFast.packedGroup 3 0x140648017001e028408e8f1b021a017c29d8001001a11ec01183b10035000600280c9002e0054007805f023a3c6c0508111001a06a42788ec10001003e00280c9002e0054088811d001a010c02b81a909e20cc4000c00108ce018c68e8c311902344c666839b043200840698040801b002400280232061001601180051eb600dc002800f0302009c7a2800d1602003e00280271fee003c0098e3508c600dc0d4906080271314002400f9fea0012006c0530299001600780730012008c01b801d009e006400f8039004a003400280930fe6011c3f18beb01b204043b280131ea21de2006c025001a1fbc3f0806f01b2)) (q (ReplayFast.packedGroup 2 0x1a002c0730079000e0a38023000201cc2108003007a2f6420d80288003008c01b800100ea3d140028073001601a402c9031019200b411b814c8003002401b800100620ec400280c9002e00040188329023e045c00683730021000600280c9002e003c2bc800109de0dcc009848506521a0c60483808027) (ReplayFast.packedGroup 0 0x9006e008c0038003089200140004007800214c42b980bd0856))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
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
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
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
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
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
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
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
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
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
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h74 h79 h84 h92 h93 h102 h106 h108 h109 h112 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s26555 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4930 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1125,(R (R Z5563 u93 93) u109 109),Z1125,Z1125⟩,⟨(R u46 Z2302 46),Z6672,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3495⟩,⟨⟨(R u7 Z336 7),Z5044,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1391 u92 92),(R Z5791 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2660,(R (R (R Z7128 u28 28) u74 74) u92 92),Z2660,Z2660⟩,Z3752⟩,⟨⟨Z686,(R Z5299 u117 117),Z686,Z686⟩,⟨(R u106 Z1746 106),Z6028,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2911,(R (R Z7647 u28 28) u92 92),Z2911,Z2911⟩,(R Z4239 u117 117)⟩,⟨⟨(R u84 Z903 84),(R Z5428 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6348,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u63 Z3229 63),Z4786⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4953,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1191,(R Z5591 u112 112),Z1191,Z1191⟩,⟨(R (R (R (R Z2448 u103 103) u109 109) u112 112) u127 127),Z6788,(R (R (R (R Z2448 u103 103) u109 109) u112 112) u127 127),(R (R (R (R Z2448 u103 103) u109 109) u112 112) u127 127)⟩,Z3550⟩,⟨⟨(R u65 Z427 65),Z5210,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1554,(R (R Z5818 u109 109) u112 112),Z1554,Z1554⟩,⟨Z2704,(R (R Z7238 u28 28) u92 92),Z2704,Z2704⟩,Z3803⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5331 u93 93),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1788,(R Z6112 u74 74),Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R (R Z7743 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R u84 Z945 84),Z5452,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2036,Z6420,Z2036,Z2036⟩,Z3323,Z4808⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4976 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1239 57),(R Z5633 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2542 121),(R (R (R Z6891 u28 28) u74 74) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3596⟩,⟨⟨Z522,(R Z5233 u93 93),Z522,Z522⟩,⟨Z1635,(R Z5840 u112 112),Z1635,Z1635⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R Z7355 u28 28) u92 92),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3859⟩,⟨⟨Z811,Z5358,Z811,Z811⟩,⟨(R (R Z1842 u44 44) u52 52),Z6208,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,(R u57 Z3020 57),(R (R Z4623 u109 109) u112 112)⟩,⟨⟨(R u84 Z1019 84),(R Z5491 u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z6496 u28 28) u92 92),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3375,(R Z4841 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5023,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1319,(R Z5681 u109 109),Z1319,Z1319⟩,⟨(R Z2611 u122 122),(R (R (R Z6999 u28 28) u52 52) u92 92),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3656⟩,⟨⟨Z599,Z5280,Z599,Z599⟩,⟨(R u65 Z1689 65),Z5956,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2839 63),(R (R Z7524 u28 28) u92 92),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3985⟩,⟨⟨Z864,(R (R Z5399 u112 112) u117 117),Z864,Z864⟩,⟨(R u108 Z1864 108),Z6276,(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z3071,(R Z4744 u112 112)⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5518 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u108 Z2222 108),Z6576,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3427,(R Z4883 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4934,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5568 u93 93) u112 112) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6704 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3503⟩,⟨⟨(R u7 Z340 7),(R Z5194 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5796 u112 112),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2664,(R (R (R Z7134 u28 28) u74 74) u92 92),Z2664,Z2664⟩,Z3763⟩,⟨⟨(R Z702 u110 110),(R Z5307 u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u106 Z1753 106),Z6048,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2921,(R (R Z7690 u28 28) u92 92),Z2921,Z2921⟩,Z4265⟩,⟨⟨Z907,(R Z5435 u109 109),Z907,Z907⟩,⟨(R (R u102 Z1976 102) u110 110),(R (R Z6364 u28 28) u92 92),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4792 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4959 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1202,(R Z5617 u109 109),Z1202,Z1202⟩,⟨(R u46 Z2469 46),(R (R Z6808 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3568⟩,⟨⟨Z441,Z5216,Z441,Z441⟩,⟨(R u63 Z1560 63),(R Z5823 u109 109),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2709,(R (R Z7252 u28 28) u92 92),Z2709,Z2709⟩,Z3826⟩,⟨⟨Z771,(R Z5335 u93 93),Z771,Z771⟩,⟨(R (R Z1813 u67 67) u103 103),(R Z6128 u74 74),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u121 Z2955 121),(R (R Z7748 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5476,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z2053 u38 38),Z6440,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3333,(R Z4814 u93 93)⟩⟩,⟨⟨⟨Z141,(R Z4984 u112 112),Z141,Z141⟩,⟨(R u57 Z1248 57),Z5638,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2560,Z6905,Z2560,Z2560⟩,Z3615⟩,⟨⟨(R Z543 u67 67),Z5241,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1653 u92 92),(R (R Z5847 u112 112) u117 117),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7401 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3863⟩,⟨⟨(R u1 Z825 1),Z5384,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1848,(R Z6228 u52 52),Z1848,Z1848⟩,(R u63 (R u57 Z3030 57) 63),(R Z4649 u112 112)⟩,⟨⟨Z1023,Z5496,Z1023,Z1023⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z6516,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,Z3382,(R Z4868 u109 109)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5029 u109 109) u112 112),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1339 u74 74) u122 122),(R Z5687 u112 112),(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R Z2634 u52 52),(R Z7059 u74 74),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3666⟩,⟨⟨(R Z621 u15 15),(R (R Z5285 u109 109) u112 112),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1698 65),Z5972,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z7578 u28 28) u92 92),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4067 u93 93)⟩,⟨⟨Z882,Z5405,Z882,Z882⟩,⟨Z1888,Z6296,Z1888,Z1888⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4748⟩,⟨⟨Z1082,(R Z5527 u93 93),Z1082,Z1082⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6596 u52 52),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3437,(R Z4887 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4940,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1141 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2401,Z6719,Z2401,Z2401⟩,Z3521⟩,⟨⟨(R u7 Z344 7),(R Z5200 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1473 u61 61),(R Z5800 u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2695,(R Z7171 u74 74),Z2695,Z2695⟩,Z3780⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5315,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1765,(R (R Z6064 u28 28) u92 92),Z1765,Z1765⟩,⟨Z2926,(R (R Z7733 u28 28) u92 92),Z2926,Z2926⟩,Z4289⟩,⟨⟨Z917,(R Z5439 u117 117),Z917,Z917⟩,⟨(R u7 Z1987 7),Z6380,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3305 126),Z4797⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4963,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1206,(R Z5621 u117 117),Z1206,Z1206⟩,⟨(R u57 Z2512 57),(R (R Z6839 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3575⟩,⟨⟨Z457,(R Z5222 u93 93),Z457,Z457⟩,⟨(R Z1574 u15 15),(R (R Z5828 u109 109) u117 117),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2713,Z7272,Z2713,Z2713⟩,Z3830⟩,⟨⟨(R Z779 u15 15),Z5343,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6176,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 Z2959 121),(R (R Z7753 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4447⟩,⟨⟨(R u84 Z1002 84),(R Z5482 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R Z6456 u28 28) u92 92),(R (R (R Z2081 u72 72) u103 103) u112 112),(R (R (R Z2081 u72 72) u103 103) u112 112)⟩,Z3341,(R (R Z4822 u93 93) u117 117)⟩⟩,⟨⟨⟨Z163,Z4988,Z163,Z163⟩,⟨(R u121 Z1276 121),(R Z5643 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6925,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3620⟩,⟨⟨Z551,(R Z5250 u109 109),Z551,Z551⟩,⟨(R Z1657 u92 92),Z5854,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2828,(R (R Z7446 u28 28) u92 92),Z2828,Z2828⟩,Z3875⟩,⟨⟨(R u65 Z845 65),(R (R Z5390 u109 109) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1853 108),Z6244,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z3034 57),(R Z4679 u117 117)⟩,⟨⟨Z1041,(R Z5503 u117 117),Z1041,Z1041⟩,⟨Z2207,(R (R Z6536 u28 28) u92 92),Z2207,Z2207⟩,Z3388,(R Z4872 u117 117)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5033 u109 109),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1358,(R Z5691 u112 112),Z1358,Z1358⟩,⟨Z2643,(R Z7075 u74 74),Z2643,Z2643⟩,Z3691⟩,⟨⟨Z652,(R Z5289 u109 109),Z652,Z652⟩,⟨(R u65 Z1704 65),Z5988,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z7591 u28 28) u92 92),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4191⟩,⟨⟨(R u84 Z891 84),(R Z5418 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1897,(R (R Z6312 u28 28) u92 92),Z1897,Z1897⟩,(R (R Z3119 u92 92) u122 122),Z4772⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z5552 u93 93) u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6632,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3446,(R Z4894 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4946,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u63 Z2409 63),(R (R Z6754 u28 28) u92 92),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3531⟩,⟨⟨(R u1 Z396 1),Z5205,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1544 126),(R Z5807 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u84 Z2699 84),Z7204,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3786⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5321,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1773,Z6092,Z1773,Z1773⟩,⟨Z2930,(R (R Z7738 u28 28) u92 92),Z2930,Z2930⟩,(R Z4341 u112 112)⟩,⟨⟨(R Z940 u20 20),(R Z5447 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),Z6404,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319,Z4804⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4971 u93 93) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1223,(R (R Z5628 u109 109) u117 117),Z1223,Z1223⟩,⟨(R u57 Z2522 57),(R (R Z6843 u28 28) u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3591⟩,⟨⟨(R Z514 u15 15),(R Z5229 u93 93),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1614,(R (R Z5833 u109 109) u117 117),Z1614,Z1614⟩,⟨(R (R Z2743 u54 54) u61 61),Z7300,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3837⟩,⟨⟨(R u79 Z787 79),Z5347,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1825,Z6192,Z1825,Z1825⟩,⟨(R u121 Z2963 121),(R (R (R Z7766 u28 28) u52 52) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4459⟩,⟨⟨(R u84 Z1012 84),(R Z5486 u109 109),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u57 Z2099 57),Z6476,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3355,Z4832⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4998 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1296,Z5650,Z1296,Z1296⟩,⟨Z2598,(R (R Z6982 u28 28) u92 92),Z2598,Z2598⟩,Z3642⟩,⟨⟨Z577,Z5255,Z577,Z577⟩,⟨(R u1 Z1666 1),(R Z5863 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u63 Z2834 63),(R Z7459 u52 52),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3883⟩,⟨⟨(R u65 Z853 65),(R Z5394 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u108 Z1859 108),Z6260,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u121 Z3058 121),(R Z4737 u93 93)⟩,⟨⟨Z1049,(R (R Z5514 u93 93) u112 112),Z1049,Z1049⟩,⟨(R u108 Z2216 108),(R (R Z6560 u28 28) u92 92),(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3417,(R Z4878 u109 109)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5038 u112 112) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1384,(R Z5702 u117 117),Z1384,Z1384⟩,⟨Z2652,(R (R (R Z7097 u28 28) u74 74) u92 92),Z2652,Z2652⟩,Z3719⟩,⟨⟨Z657,(R (R Z5294 u112 112) u117 117),Z657,Z657⟩,⟨(R (R Z1734 u38 38) u42 42),Z6008,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7596 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4217⟩,⟨⟨Z897,(R (R Z5424 u93 93) u112 112),Z897,Z897⟩,⟨(R u102 Z1957 102),Z6328,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 Z3201 126),Z4779⟩,⟨⟨Z1110,(R (R (R Z5559 u93 93) u109 109) u112 112),Z1110,Z1110⟩,⟨(R (R u108 Z2293 108) u112 112),Z6652,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,Z3470,Z4924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1126,(R (R Z5564 u93 93) u109 109),Z1126,Z1126⟩,⟨(R u46 Z2304 46),Z6680,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3498⟩,⟨⟨(R u7 Z337 7),(R Z5047 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1392 u92 92),(R (R Z5792 u109 109) u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2661,(R (R (R Z7129 u28 28) u74 74) u92 92),Z2661,Z2661⟩,Z3754⟩,⟨⟨Z692,Z5300,Z692,Z692⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6036,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2914,(R (R Z7649 u28 28) u92 92),Z2914,Z2914⟩,Z4255⟩,⟨⟨(R u84 Z904 84),(R Z5429 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6352,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u63 Z3231 63),Z4787⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4954,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1196,Z5593,Z1196,Z1196⟩,⟨(R u46 Z2456 46),Z6794,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3563⟩,⟨⟨(R u65 Z428 65),Z5213,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1555,(R (R (R Z5819 u109 109) u112 112) u117 117),Z1555,Z1555⟩,⟨(R u84 Z2705 84),(R (R Z7248 u28 28) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3805⟩,⟨⟨(R u79 Z754 79),(R (R Z5332 u93 93) u109 109),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,(R Z6116 u74 74),Z1791,Z1791⟩,⟨(R u57 Z2947 57),(R (R Z7745 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4393 u93 93) u112 112)⟩,⟨⟨(R u84 Z947 84),(R Z5473 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2047,Z6424,Z2047,Z2047⟩,Z3325,(R Z4809 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4979,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z5634 u112 112) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2547 121),(R Z6892 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3611⟩,⟨⟨(R u79 Z525 79),Z5235,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1640,(R Z5841 u112 112),Z1640,Z1640⟩,⟨(R u126 Z2813 126),(R (R Z7357 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3860⟩,⟨⟨(R u1 Z814 1),Z5360,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1845,Z6212,Z1845,Z1845⟩,(R u57 Z3021 57),(R Z4627 u109 109)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z5492 u112 112),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6500,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3376,(R Z4842 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5024,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z5683 u109 109) u117 117),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R Z2612 u122 122),Z7006,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3658⟩,⟨⟨Z609,(R Z5281 u117 117),Z609,Z609⟩,⟨(R u65 Z1692 65),(R Z5960 u74 74),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2840 63),(R (R Z7526 u28 28) u92 92),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3987⟩,⟨⟨Z871,(R Z5400 u112 112),Z871,Z871⟩,⟨Z1867,Z6284,Z1867,Z1867⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4745⟩,⟨⟨Z1076,(R Z5519 u93 93),Z1076,Z1076⟩,⟨(R u108 Z2224 108),Z6580,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3428,(R Z4884 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4937,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1135 7),(R (R Z5569 u93 93) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6708,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3505⟩,⟨⟨(R u7 Z341 7),Z5195,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5797 u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2665,(R (R (R (R Z7135 u28 28) u52 52) u74 74) u92 92),Z2665,Z2665⟩,Z3775⟩,⟨⟨(R (R Z703 u74 74) u110 110),Z5310,(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6052,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2923,(R (R Z7692 u28 28) u92 92),Z2923,Z2923⟩,(R Z4283 u109 109)⟩,⟨⟨Z908,(R Z5436 u112 112),Z908,Z908⟩,⟨(R u7 Z1981 7),Z6368,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 (R Z3237 u61 61) 63),Z4793⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4960,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1203 u20 20),(R Z5618 u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6818,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3570⟩,⟨⟨Z443,Z5217,Z443,Z443⟩,⟨(R u63 Z1566 63),(R (R Z5824 u109 109) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u84 Z2710 84),(R (R Z7254 u28 28) u92 92),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3827⟩,⟨⟨Z774,(R Z5337 u93 93),Z774,Z774⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6136 u74 74),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u121 Z2956 121),(R (R Z7749 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4411 u93 93)⟩,⟨⟨(R u84 Z997 84),(R Z5477 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2054 u38 38),(R Z6444 u52 52),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3335,(R (R Z4818 u93 93) u109 109)⟩⟩,⟨⟨⟨Z152,Z4985,Z152,Z152⟩,⟨(R u121 Z1265 121),(R Z5639 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2570,Z6906,Z2570,Z2570⟩,Z3616⟩,⟨⟨Z546,(R Z5243 u117 117),Z546,Z546⟩,⟨(R Z1654 u92 92),(R (R Z5848 u112 112) u117 117),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2825,(R (R Z7413 u28 28) u92 92),Z2825,Z2825⟩,Z3864⟩,⟨⟨(R u1 Z830 1),Z5385,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 Z1849 108),Z6232,(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4655 u112 112)⟩,⟨⟨Z1027,(R Z5499 u117 117),Z1027,Z1027⟩,⟨Z2189,Z6524,Z2189,Z2189⟩,Z3384,(R Z4869 u112 112)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5030 u109 109),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),(R Z5688 u112 112),(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,⟨(R Z2635 u52 52),(R Z7061 u74 74),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3670⟩,⟨⟨(R Z625 u15 15),(R Z5286 u109 109),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1700 65),Z5976,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z7588 u28 28) u92 92),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4093 u112 112)⟩,⟨⟨Z883,Z5409,Z883,Z883⟩,⟨(R Z1893 u38 38),Z6300,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u108 Z3103 108),Z4768⟩,⟨⟨Z1088,(R (R Z5528 u93 93) u117 117),Z1088,Z1088⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6600,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3441,Z4889⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4943,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1143 7),(R Z5574 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2402,Z6720,Z2402,Z2402⟩,Z3522⟩,⟨⟨Z387,(R Z5201 u112 112),Z387,Z387⟩,⟨(R u126 Z1539 126),Z5802,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u84 Z2696 84),(R (R Z7178 u28 28) u92 92),(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3782⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5318,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1767,Z6068,Z1767,Z1767⟩,⟨Z2927,(R (R Z7734 u28 28) u92 92),Z2927,Z2927⟩,Z4291⟩,⟨⟨Z932,Z5440,Z932,Z932⟩,⟨(R u7 Z1990 7),Z6392,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3315 u112 112) u127 127),(R Z4799 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4966 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1207 u20 20),(R (R Z5625 u109 109) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2515 57),(R (R Z6840 u28 28) u92 92),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3578⟩,⟨⟨(R Z462 u42 42),(R Z5223 u93 93),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u79 Z1585 79),(R Z5829 u109 109),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2735,Z7275,Z2735,Z2735⟩,Z3832⟩,⟨⟨(R Z780 u15 15),(R Z5344 u109 109),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1818,Z6180,Z1818,Z1818⟩,⟨(R u121 Z2960 121),(R (R Z7754 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4449⟩,⟨⟨(R u84 Z1003 84),(R Z5483 u109 109),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2083,Z6460,Z2083,Z2083⟩,Z3351,Z4829⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4994 u109 109),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u121 Z1277 121),Z5644,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6937,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3632⟩,⟨⟨Z557,(R Z5251 u112 112),Z557,Z557⟩,⟨(R Z1658 u92 92),(R Z5857 u117 117),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u63 Z2830 63),(R (R Z7448 u28 28) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3880⟩,⟨⟨(R u65 Z847 65),(R Z5391 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1855 108),Z6248,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u121 Z3046 121),Z4734⟩,⟨⟨Z1044,(R Z5509 u93 93),Z1044,Z1044⟩,⟨(R Z2210 u44 44),(R (R Z6544 u28 28) u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3390,Z4873⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5034 u109 109),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1363 u28 28),Z5695,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2645,(R Z7083 u74 74),Z2645,Z2645⟩,Z3692⟩,⟨⟨Z653,(R Z5290 u109 109),Z653,Z653⟩,⟨Z1712,(R (R Z5992 u28 28) u92 92),Z1712,Z1712⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R Z7592 u28 28) u92 92),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4197 u93 93)⟩,⟨⟨(R u84 Z892 84),(R Z5419 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),Z6316,(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R u126 Z3195 126),(R Z4776 u109 109)⟩,⟨⟨Z1103,(R Z5553 u93 93),Z1103,Z1103⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6636,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3447,Z4895⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4947,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u7 Z1149 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u63 Z2413 63),Z6757,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3545⟩,⟨⟨(R u1 Z398 1),Z5206,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1545 126),Z5808,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u84 Z2701 84),(R (R Z7205 u28 28) u92 92),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3787⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5324,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1779,Z6100,Z1779,Z1779⟩,⟨(R u57 Z2939 57),(R (R (R Z7739 u28 28) u52 52) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4347⟩,⟨⟨(R Z941 u20 20),Z5449,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1996 7),Z6408,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3320,(R Z4805 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4972 u93 93) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1226 84),(R Z5629 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2524 57),(R (R Z6845 u28 28) u92 92),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3593⟩,⟨⟨(R Z515 u15 15),(R Z5230 u93 93),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5835 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7322 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3841⟩,⟨⟨(R u79 Z790 79),Z5349,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1831,(R (R Z6196 u28 28) u92 92),Z1831,Z1831⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z7767 u28 28) u92 92),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4485 u112 112)⟩,⟨⟨(R u84 Z1015 84),(R Z5488 u112 112),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u57 Z2100 57),Z6484,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3357,Z4833⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z4999,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5672 u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2607 u122 122),(R (R Z6994 u28 28) u92 92),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3644⟩,⟨⟨(R u108 Z581 108),(R Z5277 u109 109),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u1 Z1668 1),(R Z5864 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u63 Z2836 63),Z7487,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3884⟩,⟨⟨(R u65 Z854 65),(R Z5395 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1860,Z6264,Z1860,Z1860⟩,(R u121 Z3059 121),Z4739⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5515 u93 93),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u108 Z2219 108),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3422,(R (R Z4879 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z5039 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1388 u92 92),Z5705,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2655,(R Z7107 u74 74),Z2655,Z2655⟩,Z3722⟩,⟨⟨Z663,(R Z5295 u112 112),Z663,Z663⟩,⟨(R u102 Z1739 102),Z6012,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7633 u28 28) u92 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4221 u109 109)⟩,⟨⟨Z899,(R Z5425 u93 93),Z899,Z899⟩,⟨(R u102 Z1962 102),Z6332,(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u126 Z3203 126),(R Z4780 u117 117)⟩,⟨⟨Z1114,(R (R Z5560 u93 93) u109 109),Z1114,Z1114⟩,⟨(R u46 Z2296 46),Z6656,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3471,Z4925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4932,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1127,(R (R Z5566 u93 93) u112 112),Z1127,Z1127⟩,⟨Z2310,(R Z6684 u52 52),Z2310,Z2310⟩,Z3500⟩,⟨⟨(R u7 Z338 7),(R Z5051 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1393,(R Z5793 u109 109),Z1393,Z1393⟩,⟨Z2662,(R (R (R Z7130 u28 28) u74 74) u92 92),Z2662,Z2662⟩,Z3756⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R Z5303 u117 117),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R u102 Z1750 102),Z6040,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2916,(R (R (R Z7650 u28 28) u52 52) u92 92),Z2916,Z2916⟩,(R Z4259 u93 93)⟩,⟨⟨(R u84 Z905 84),Z5431,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R u102 Z1974 102) u110 110),Z6356,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4790⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4957,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1197,(R Z5594 u117 117),Z1197,Z1197⟩,⟨(R u46 Z2458 46),Z6795,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3564⟩,⟨⟨(R u65 Z430 65),(R Z5214 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u63 Z1557 63),(R (R Z5820 u109 109) u112 112),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u84 Z2707 84),(R (R Z7249 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3806⟩,⟨⟨Z758,(R (R Z5333 u93 93) u112 112),Z758,Z758⟩,⟨Z1794,(R Z6120 u74 74),Z1794,Z1794⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7746 u28 28) u52 52) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4395 u93 93) u112 112)⟩,⟨⟨(R u84 Z952 84),(R Z5474 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2050,Z6428,Z2050,Z2050⟩,Z3326,Z4810⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4982,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1244 57),(R Z5635 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2548 121),(R Z6894 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩,⟨⟨Z535,(R Z5239 u109 109),Z535,Z535⟩,⟨Z1641,(R Z5844 u112 112),Z1641,Z1641⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z7359 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3861⟩,⟨⟨(R u1 Z817 1),(R Z5382 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 Z1846 108),Z6216,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u57 Z3022 57),(R Z4631 u109 109)⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z5494,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u121 Z2125 121),Z6508,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3378,(R Z4845 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5025 u117 117),Z247,Z247⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),(R Z5684 u109 109),(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨Z2613,(R Z7007 u52 52),Z2613,Z2613⟩,Z3663⟩,⟨⟨Z618,Z5282,Z618,Z618⟩,⟨(R u65 Z1694 65),Z5964,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2842 63),(R (R (R Z7529 u28 28) u52 52) u92 92),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4021 u112 112)⟩,⟨⟨Z873,(R Z5401 u112 112),Z873,Z873⟩,⟨Z1871,(R Z6288 u52 52),Z1871,Z1871⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4746⟩,⟨⟨Z1077,(R (R Z5524 u93 93) u109 109),Z1077,Z1077⟩,⟨(R u108 Z2225 108),Z6584,(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3430,(R (R Z4885 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4938 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1137 7),(R (R Z5570 u93 93) u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6712 u52 52),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3506⟩,⟨⟨(R u7 Z342 7),Z5196,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5798 u112 112) u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2693,(R Z7142 u74 74),Z2693,Z2693⟩,Z3776⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R Z5313 u93 93),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6056,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2924,(R (R Z7694 u28 28) u92 92),Z2924,Z2924⟩,(R Z4285 u112 112)⟩,⟨⟨Z910,Z5437,Z910,Z910⟩,⟨(R u7 Z1984 7),Z6372,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3301 126),Z4794⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4961,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1204 u20 20),Z5619,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2507,(R (R Z6819 u28 28) u92 92),Z2507,Z2507⟩,Z3572⟩,⟨⟨Z446,(R Z5218 u117 117),Z446,Z446⟩,⟨(R u63 Z1568 63),(R Z5825 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u84 Z2711 84),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z3828⟩,⟨⟨Z775,(R Z5338 u93 93),Z775,Z775⟩,⟨(R Z1815 u67 67),(R Z6152 u74 74),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u121 Z2957 121),(R (R Z7751 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4439 u109 109)⟩,⟨⟨(R u84 Z999 84),Z5479,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2055,Z6448,Z2055,Z2055⟩,Z3337,(R (R Z4819 u93 93) u112 112)⟩⟩,⟨⟨⟨Z159,Z4986,Z159,Z159⟩,⟨(R u121 Z1270 121),Z5640,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6920,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3617⟩,⟨⟨Z547,Z5245,Z547,Z547⟩,⟨(R Z1655 u92 92),(R Z5850 u112 112),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2826,(R (R Z7444 u28 28) u92 92),Z2826,Z2826⟩,Z3866⟩,⟨⟨(R u65 Z840 65),Z5387,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1851,Z6236,Z1851,Z1851⟩,(R u57 Z3032 57),(R Z4665 u112 112)⟩,⟨⟨Z1032,Z5500,Z1032,Z1032⟩,⟨Z2200,(R Z6528 u52 52),Z2200,Z2200⟩,Z3385,Z4870⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5031 u109 109),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1341,(R (R Z5689 u112 112) u117 117),Z1341,Z1341⟩,⟨(R Z2637 u52 52),(R (R (R Z7072 u28 28) u74 74) u92 92),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3689⟩,⟨⟨(R u79 Z626 79),(R Z5287 u109 109),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1701 65),Z5980,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z7589 u28 28) u92 92),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,(R Z4095 u112 112)⟩,⟨⟨Z884,(R Z5413 u117 117),Z884,Z884⟩,⟨(R Z1894 u38 38),Z6304,(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u108 Z3105 108),Z4769⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5529 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6620,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3443,(R Z4890 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4944 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u63 Z2404 63),(R (R Z6721 u28 28) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3524⟩,⟨⟨(R u1 Z389 1),Z5202,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1541 126),(R Z5803 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2697,(R (R Z7192 u28 28) u92 92),Z2697,Z2697⟩,Z3783⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5319 u109 109),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1770,Z6076,Z1770,Z1770⟩,⟨Z2928,(R (R Z7735 u28 28) u92 92),Z2928,Z2928⟩,Z4317⟩,⟨⟨Z935,Z5441,Z935,Z935⟩,⟨(R u7 Z1992 7),(R Z6396 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3317,Z4800⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4967 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1219 84),(R Z5626 u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2518 57),(R (R Z6841 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3579⟩,⟨⟨Z493,(R (R Z5227 u93 93) u109 109),Z493,Z493⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5830 u109 109),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7280,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3833⟩,⟨⟨(R Z783 u15 15),(R Z5345 u112 112),(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1819,Z6184,Z1819,Z1819⟩,⟨(R u121 Z2961 121),(R (R Z7760 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4453 u117 117)⟩,⟨⟨(R u84 Z1006 84),(R (R Z5484 u109 109) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u57 Z2095 57),Z6468,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3352,(R Z4830 u109 109)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4995 u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1282 u93 93),(R Z5647 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6939,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3633⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z5253,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1659,(R Z5858 u117 117),Z1659,Z1659⟩,⟨Z2832,(R (R (R Z7451 u28 28) u52 52) u92 92),Z2832,Z2832⟩,Z3881⟩,⟨⟨(R u65 Z849 65),(R Z5392 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1857,Z6252,Z1857,Z1857⟩,(R u121 Z3047 121),Z4735⟩,⟨⟨Z1046,(R Z5512 u93 93),Z1046,Z1046⟩,⟨(R Z2212 u44 44),(R (R Z6548 u28 28) u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3412,(R (R Z4876 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z5036 u112 112),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1364 u28 28),(R Z5698 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2646,(R Z7084 u74 74),Z2646,Z2646⟩,Z3696⟩,⟨⟨Z654,(R Z5292 u112 112),Z654,Z654⟩,⟨Z1715,Z5996,Z1715,Z1715⟩,⟨Z2878,(R (R Z7594 u28 28) u92 92),Z2878,Z2878⟩,(R Z4199 u93 93)⟩,⟨⟨(R u84 Z894 84),(R Z5422 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1951 102),Z6320,(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u126 Z3197 126),(R Z4777 u112 112)⟩,⟨⟨Z1105,(R Z5554 u93 93),Z1105,Z1105⟩,⟨(R u108 (R u106 Z2284 106) 108),Z6644,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3452,Z4922⟩⟩⟩,⟨⟨⟨⟨Z35,Z4949,Z35,Z35⟩,⟨Z1182,(R Z5584 u93 93),Z1182,Z1182⟩,⟨(R u63 Z2418 63),(R (R Z6769 u28 28) u92 92),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3546⟩,⟨⟨(R u1 Z402 1),(R Z5208 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1546 126),Z5809,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u84 Z2702 84),(R (R Z7217 u28 28) u92 92),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3789⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5327 u93 93),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1782,(R Z6104 u74 74),Z1782,Z1782⟩,⟨(R u57 Z2941 57),(R (R Z7740 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4371 u93 93)⟩,⟨⟨(R Z942 u20 20),(R Z5450 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1997 7),(R (R Z6412 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321,(R Z4806 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4973 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5630 u109 109),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u121 Z2535 121),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3594⟩,⟨⟨(R Z518 u15 15),(R (R Z5231 u93 93) u117 117),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5838 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2745 u61 61),(R (R Z7333 u28 28) u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3854⟩,⟨⟨Z796,Z5350,Z796,Z796⟩,⟨(R (R Z1839 u44 44) u52 52),Z6200,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3018,(R (R (R Z7768 u28 28) u52 52) u92 92),Z3018,Z3018⟩,(R Z4595 u112 112)⟩,⟨⟨(R (R u84 Z1017 84) u92 92),(R Z5489 u112 112),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u57 Z2102 57),(R Z6488 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3372,(R Z4834 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5021 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5673 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2608 u122 122),(R (R Z6995 u28 28) u92 92),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3645⟩,⟨⟨(R u108 Z590 108),(R Z5278 u112 112),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u1 Z1672 1),Z5866,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2837,(R (R Z7491 u28 28) u92 92),Z2837,Z2837⟩,Z3885⟩,⟨⟨(R u65 Z856 65),(R Z5397 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1861 108),Z6268,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u121 Z3060 121),Z4742⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5516 u93 93),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u108 Z2220 108),(R (R Z6568 u28 28) u92 92),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3424,(R Z4880 u109 109)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R Z5040 u112 112),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1389 u92 92),(R (R Z5789 u109 109) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2657,(R (R (R Z7108 u28 28) u74 74) u92 92),Z2657,Z2657⟩,Z3739⟩,⟨⟨(R u46 Z665 46),(R Z5296 u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u106 Z1740 106),Z6020,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7644 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4225 u112 112)⟩,⟨⟨(R u84 Z901 84),(R Z5426 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1963 102),Z6340,(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 Z3208 126),Z4781⟩,⟨⟨Z1123,(R (R Z5561 u93 93) u109 109),Z1123,Z1123⟩,⟨(R u46 Z2297 46),Z6664,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3472,Z4928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4933 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1128,(R (R Z5567 u93 93) u112 112),Z1128,Z1128⟩,⟨(R Z2321 u61 61),Z6688,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3501⟩,⟨⟨(R u7 Z339 7),Z5193,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,(R Z5794 u109 109),Z1461,Z1461⟩,⟨Z2663,(R (R (R Z7132 u28 28) u74 74) u92 92),Z2663,Z2663⟩,Z3762⟩,⟨⟨(R (R Z701 u74 74) u110 110),Z5304,(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨(R u106 Z1752 106),Z6044,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2920,Z7659,Z2920,Z2920⟩,Z4261⟩,⟨⟨(R u84 Z906 84),Z5434,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6360,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4791 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4958 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1198,Z5595,Z1198,Z1198⟩,⟨Z2463,(R (R Z6796 u28 28) u92 92),Z2463,Z2463⟩,Z3566⟩,⟨⟨(R Z436 u74 74),(R Z5215 u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1558,(R (R Z5821 u109 109) u112 112),Z1558,Z1558⟩,⟨(R u84 Z2708 84),(R (R Z7250 u28 28) u92 92),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3823⟩,⟨⟨Z770,(R Z5334 u93 93),Z770,Z770⟩,⟨Z1805,(R Z6124 u74 74),Z1805,Z1805⟩,⟨(R u121 Z2954 121),(R (R Z7747 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4399 u93 93)⟩,⟨⟨Z958,Z5475,Z958,Z958⟩,⟨(R Z2052 u38 38),Z6432,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3328,(R Z4813 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4983 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5636 u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2556 u117 117),Z6903,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3614⟩,⟨⟨(R u79 Z538 79),(R Z5240 u112 112),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1652,(R Z5845 u112 112),Z1652,Z1652⟩,⟨(R u126 Z2816 126),(R (R (R Z7360 u28 28) u52 52) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3862⟩,⟨⟨(R u1 Z823 1),(R Z5383 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,Z6224,Z1847,Z1847⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R (R u84 Z1022 84) u92 92),(R Z5495 u117 117),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6512,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3380,Z4846⟩⟩,⟨⟨⟨Z268,Z5026,Z268,Z268⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),(R Z5685 u109 109),(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,⟨Z2632,(R (R (R Z7043 u28 28) u74 74) u92 92),Z2632,Z2632⟩,Z3665⟩,⟨⟨(R Z620 u15 15),Z5283,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1695 65),Z5968,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2843 63),(R (R Z7568 u28 28) u92 92),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4023 u112 112)⟩,⟨⟨Z881,Z5403,Z881,Z881⟩,⟨Z1885,Z6292,Z1885,Z1885⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4747 u117 117)⟩,⟨⟨Z1079,(R (R Z5525 u93 93) u112 112),Z1079,Z1079⟩,⟨Z2241,Z6592,Z2241,Z2241⟩,Z3433,(R Z4886 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4939,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1139 7),(R Z5572 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6717,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3519⟩,⟨⟨(R u7 Z343 7),Z5199,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5799 u112 112),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2694,(R (R Z7143 u52 52) u74 74),Z2694,Z2694⟩,Z3778⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5314,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u106 Z1758 106),Z6060,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2925,(R (R (R Z7695 u28 28) u52 52) u92 92),Z2925,Z2925⟩,(R Z4287 u112 112)⟩,⟨⟨Z915,Z5438,Z915,Z915⟩,⟨(R u7 Z1986 7),Z6376,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3303 126),Z4796⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4962 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1205 u20 20),Z5620,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2509 57),(R (R Z6829 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3574⟩,⟨⟨Z452,Z5219,Z452,Z452⟩,⟨(R u63 Z1571 63),(R Z5826 u109 109),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u84 Z2712 84),(R (R Z7256 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3829⟩,⟨⟨Z777,Z5340,Z777,Z777⟩,⟨(R (R Z1816 u67 67) u103 103),Z6172,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u121 Z2958 121),(R (R (R Z7752 u28 28) u52 52) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4443 u112 112)⟩,⟨⟨(R u84 Z1000 84),(R (R Z5481 u109 109) u112 112),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u102 Z2068 102),Z6452,(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3339,(R Z4820 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4987 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u121 Z1271 121),Z5641,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6923,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3619⟩,⟨⟨Z548,Z5249,Z548,Z548⟩,⟨Z1656,(R Z5853 u117 117),Z1656,Z1656⟩,⟨(R u63 Z2827 63),(R (R Z7445 u28 28) u92 92),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3868⟩,⟨⟨(R u65 Z843 65),Z5388,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1852 108),Z6240,(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u57 Z3033 57),(R Z4667 u112 112)⟩,⟨⟨Z1038,Z5501,Z1038,Z1038⟩,⟨Z2202,Z6532,Z2202,Z2202⟩,Z3386,Z4871⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5032 u109 109) u117 117),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1352,(R Z5690 u112 112),Z1352,Z1352⟩,⟨Z2639,(R Z7073 u74 74),Z2639,Z2639⟩,Z3690⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z5288 u109 109) u117 117),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u65 Z1703 65),Z5984,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R Z7590 u28 28) u92 92),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z4189⟩,⟨⟨(R Z887 u20 20),Z5415,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1895 u38 38),Z6308,(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u108 Z3114 108),(R Z4770 u93 93)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5551 u93 93) u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z2276 108),Z6628,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3445,Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4945 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z5578 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u63 Z2407 63),(R (R (R Z6738 u28 28) u74 74) u92 92),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3528⟩,⟨⟨(R u1 Z392 1),Z5203,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1542 126),Z5804,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2698,Z7203,Z2698,Z2698⟩,Z3784⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5320 u112 112),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1771,Z6080,Z1771,Z1771⟩,⟨Z2929,(R (R Z7736 u28 28) u92 92),Z2929,Z2929⟩,Z4319⟩,⟨⟨(R Z938 u20 20),(R Z5446 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),Z6400,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318,Z4801⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4970 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1221 84),(R Z5627 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2521 57),(R (R Z6842 u28 28) u92 92),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3589⟩,⟨⟨Z503,(R (R Z5228 u93 93) u112 112),Z503,Z503⟩,⟨Z1606,(R (R Z5832 u109 109) u117 117),Z1606,Z1606⟩,⟨(R (R Z2741 u54 54) u61 61),Z7298,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3835⟩,⟨⟨(R u79 Z785 79),Z5346,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1822,Z6188,Z1822,Z1822⟩,⟨(R u121 Z2962 121),(R (R (R Z7761 u28 28) u52 52) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4455 u117 117)⟩,⟨⟨(R u84 Z1008 84),(R Z5485 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2097 57),Z6472,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3353,(R Z4831 u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4997,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1288,(R Z5648 u117 117),Z1288,Z1288⟩,⟨Z2596,(R (R Z6961 u28 28) u92 92),Z2596,Z2596⟩,Z3635⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5254 u117 117),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u1 Z1663 1),Z5860,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2833 63),Z7458,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3882⟩,⟨⟨(R u65 Z851 65),(R (R Z5393 u109 109) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1858 108),(R (R Z6256 u28 28) u92 92),(R u108 Z1858 108),(R u108 Z1858 108)⟩,(R u121 Z3048 121),Z4736⟩,⟨⟨Z1047,(R (R Z5513 u93 93) u109 109),Z1047,Z1047⟩,⟨(R Z2214 u44 44),(R (R Z6552 u28 28) u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3415,(R Z4877 u109 109)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5037 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1365 u28 28),Z5699,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2647,(R (R (R Z7085 u28 28) u74 74) u92 92),Z2647,Z2647⟩,Z3716⟩,⟨⟨(R u46 Z656 46),(R Z5293 u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1728,Z6004,Z1728,Z1728⟩,⟨Z2888,(R (R (R Z7595 u28 28) u52 52) u92 92),Z2888,Z2888⟩,Z4205⟩,⟨⟨Z895,(R (R Z5423 u93 93) u109 109),Z895,Z895⟩,⟨(R u102 Z1954 102),Z6324,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 Z3199 126),Z4778⟩,⟨⟨Z1108,(R (R Z5555 u93 93) u117 117),Z1108,Z1108⟩,⟨(R u108 Z2288 108),(R Z6648 u52 52),(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3469,(R Z4923 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4952 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1184,(R Z5590 u109 109),Z1184,Z1184⟩,⟨(R Z2423 u15 15),(R (R Z6783 u28 28) u92 92),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3547⟩,⟨⟨(R u1 Z405 1),Z5209,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1553,(R (R Z5817 u109 109) u112 112),Z1553,Z1553⟩,⟨Z2703,Z7227,Z2703,Z2703⟩,Z3801⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z5328 u93 93),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1787,(R Z6108 u74 74),Z1787,Z1787⟩,⟨(R u57 Z2945 57),(R (R Z7741 u28 28) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4373 u93 93)⟩,⟨⟨Z943,Z5451,Z943,Z943⟩,⟨Z2030,Z6416,Z2030,Z2030⟩,Z3322,Z4807⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4975 u93 93) u117 117),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1235,(R Z5632 u112 112),Z1235,Z1235⟩,⟨(R u121 Z2541 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3595⟩,⟨⟨(R Z519 u15 15),(R Z5232 u93 93),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5839 u112 112) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2809 126),(R (R Z7353 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3858⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R Z5356 u112 112),(R (R Z810 u72 72) u112 112),(R (R Z810 u72 72) u112 112)⟩,⟨(R Z1840 u44 44),Z6204,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7852 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4621 u109 109) u112 112)⟩,⟨⟨(R (R u84 Z1018 84) u92 92),(R (R Z5490 u112 112) u117 117),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6492,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3373,Z4835⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5022 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5680 u109 109) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2610 u122 122),(R (R Z6996 u28 28) u92 92),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3647⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z5279,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R u1 Z1677 1),(R Z5869 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2838,(R (R Z7522 u28 28) u92 92),Z2838,Z2838⟩,Z3886⟩,⟨⟨Z859,(R Z5398 u112 112),Z859,Z859⟩,⟨(R u108 Z1862 108),Z6272,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z3069 u127 127),(R Z4743 u109 109)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z5517 u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u108 Z2221 108),Z6572,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3425,(R Z4881 u109 109)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5042,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1390 u92 92),(R Z5790 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2658,(R (R (R Z7118 u28 28) u74 74) u92 92),Z2658,Z2658⟩,Z3742⟩,⟨⟨(R Z673 u30 30),Z5298,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z6024 u52 52),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2910,(R (R Z7645 u28 28) u92 92),Z2910,Z2910⟩,Z4231⟩,⟨⟨(R u84 Z902 84),(R (R Z5427 u93 93) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u102 Z1969 102),(R Z6344 u52 52),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z4785 u93 93)⟩,⟨⟨Z1124,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1124,Z1124⟩,⟨(R u46 Z2299 46),(R Z6668 u52 52),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3489,(R Z4929 u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26555 ok26555)
