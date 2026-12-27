import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s11298 : Store4 := (node (node (node (node (node (lf 548883) (lf 1477224663142154308) (lf 1026906483658555403) (lf 90170020102166)) (node (lf 3288473609) (lf 15369789603) (lf 7113965592) (lf 3288473609)) (node (lf 1318945) (lf 210014640521278) (lf 94565114118188) (lf 1318945)) (node (lf 12819226791) (lf 3227975) (lf 125351037042752) (lf 12819226791))) (node (node (lf 2483200005) (lf 6376005711) (lf 3892756491) (lf 90170691190816)) (node (lf 29139004497941) (lf 13208400242012121219110) (lf 131948912001048) (lf 29139004497941)) (node (lf 12013854883) (lf 3162383) (lf 7114063924) (lf 12013854883)) (node (lf 169328347856932) (lf 3539301) (lf 126450683084872) (lf 169328347856932))) (node (node (lf 79174032212100) (lf 16174948497) (lf 9060401224) (lf 8781541983078813581350)) (node (lf 10404098780955983101962) (lf 1941677) (lf 126450683084824) (lf 10404098780955983101962)) (node (lf 1450151) (lf 3211559) (lf 7114014774) (lf 1450151)) (node (lf 4362592311) (lf 3359091) (lf 91268592222216) (lf 4362592311))) (node (node (lf 1187979) (lf 6510338135) (lf 85767678558232) (lf 122059079008326)) (node (lf 846764701413228692) (lf 974899) (lf 1035913683047989276) (lf 846764701413228692)) (node (lf 1351106279510458380) (lf 3408183) (lf 4832362554) (lf 1351106279510458380)) (node (lf 15235375299) (lf 94560952975371) (lf 7010528436916257636364) (lf 15235375299)))) (node (node (node (lf 1138821) (lf 14027415749) (lf 94561624227851) (lf 107762206408726)) (node (lf 9731940489) (lf 195719848542276) (lf 4832280600) (lf 9731940489)) (node (lf 53328528744465) (lf 3260675) (lf 1035922479141093420) (lf 53328528744465)) (node (lf 62126769446957) (lf 3178845) (lf 126450683002944) (lf 62126769446957))) (node (node (lf 13221568645) (lf 7449862223) (lf 4295442443) (lf 8191147090228696973344)) (node (lf 85771907383428) (lf 127008761233574) (lf 126450682822680) (lf 85771907383428)) (node (lf 1351717) (lf 3195157) (lf 6443155508) (lf 1351717)) (node (lf 11437512784544503578662) (lf 3539303) (lf 7114326102) (lf 11437512784544503578662))) (node (node (lf 352267) (lf 1522263958621798418) (lf 125351037239307) (lf 108863060230186)) (node (lf 18143888236565) (lf 7449960551) (lf 85768349843484) (lf 18143888236565)) (node (lf 1450121) (lf 3260715) (lf 125351036977206) (lf 1450121)) (node (lf 1564830) (lf 3449251) (lf 7674737322161552801800) (lf 1564830))) (node (node (lf 1695889) (lf 12913153249393488019486) (lf 94562832187416) (lf 1695889)) (node (lf 2214846491) (lf 1859763) (lf 94561892745260) (lf 2214846491)) (node (lf 8707709976289488486564) (lf 3391803) (lf 126450682822714) (lf 8707709976289488486564)) (node (lf 1876165) (lf 9060220952) (lf 104463000387596) (lf 1876165)))) (node (node (node (lf 1335431) (lf 13624713357) (lf 94564442800139) (lf 122055857782806)) (node (lf 1543675923) (lf 129757741859012) (lf 126450682740760) (lf 1543675923)) (node (lf 10805821584) (lf 3547567) (lf 6442893364) (lf 10805821584)) (node (lf 11879686289) (lf 3408225) (lf 125351439925312) (lf 11879686289))) (node (node (lf 188423) (lf 13893198023) (lf 125351036928011) (lf 114359947362336)) (node (lf 86871553228934) (lf 1630363545428901930) (lf 126450682888216) (lf 86871553228934)) (node (lf 125905692565667) (lf 3227927) (lf 126450683084852) (lf 125905692565667)) (node (lf 1414164371814629402) (lf 3539307) (lf 76974940848136) (lf 1414164371814629402))) (node (node (lf 1400971) (lf 52232641372183) (lf 131948912312331) (lf 108864402407486)) (node (lf 10477894764999764770828) (lf 131407076245678) (lf 85767678771228) (lf 10477894764999764770828)) (node (lf 90068884478223274941366282) (lf 3244337) (lf 126450682888246) (lf 90068884478223274941366282)) (node (lf 175926222913568) (lf 3359103) (lf 122054918258696) (lf 175926222913568))) (node (node (lf 1433735) (lf 6510223393) (lf 3624304664) (lf 1433735)) (node (lf 6375858207) (lf 974903) (lf 94565113970732) (lf 6375858207)) (node (lf 3288719399) (lf 3350935) (lf 126450682888250) (lf 3288719399)) (node (lf 113263053914246) (lf 9060483096) (lf 104463537258516) (lf 113263053914246)))) (node (node (node (lf 1409359877) (lf 129756332376204) (lf 3892740107) (lf 7453340374375221149722)) (node (lf 5570256915) (lf 1892455) (lf 6442926104) (lf 5570256915)) (node (lf 11476967587) (lf 3227913) (lf 4832362548) (lf 11476967587)) (node (lf 3691421747) (lf 3391845) (lf 126450683002952) (lf 3691421747))) (node (node (lf 1237127) (lf 62128917192783) (lf 6442975243) (lf 7305676356389798494246)) (node (lf 13745439023113) (lf 1974509) (lf 125351037157400) (lf 13745439023113)) (node (lf 56628540203047) (lf 3440925) (lf 5771837494) (lf 56628540203047)) (node (lf 12684984476) (lf 3441009) (lf 84671522357256) (lf 12684984476))) (node (node (lf 11611021453) (lf 1654938) (lf 131948912394247) (lf 108864805060676)) (node (lf 86322065875085) (lf 132507191877809) (lf 1035913683047809052) (lf 86322065875085)) (node (lf 1417261) (lf 3424565) (lf 125351037157430) (lf 1417261)) (node (lf 5570650179) (lf 3473791) (lf 7010456379322219577356) (lf 5570650179))) (node (node (lf 7600842271574581133446) (lf 7181475939) (lf 5771788312) (lf 7600842271574581133446)) (node (lf 10671579287) (lf 1933500) (lf 94563771875372) (lf 10671579287)) (node (lf 7449468967) (lf 3473729) (lf 125351037157434) (lf 7449468967)) (node (lf 44535120453701) (lf 774704900767711243) (lf 7305604289999667413014) (lf 44535120453701))))) (node (node (node (node (lf 548899) (lf 1477220814650114056) (lf 1035913683047514123) (lf 7305658333195195957270)) (node (lf 5435957257) (lf 15504007363) (lf 131948911951896) (lf 5435957257)) (node (lf 35736342732825) (lf 3162371) (lf 1026915279752052780) (lf 35736342732825)) (node (lf 1450033) (lf 3490121) (lf 7114129472) (lf 1450033))) (node (node (lf 4630814725) (lf 7449731147) (lf 4295409675) (lf 7305676353091263610912)) (node (lf 10182728842672787832836) (lf 13208400238163494748198) (lf 4832362520) (lf 10182728842672787832836)) (node (lf 15235080355) (lf 3244303) (lf 5771952180) (lf 15235080355)) (node (lf 169328347856916) (lf 3359079) (lf 131948912312392) (lf 169328347856916))) (node (node (lf 1138699) (lf 131955422773392) (lf 5771952139) (lf 122056931524646)) (node (lf 10537361555) (lf 1957999) (lf 1035953265466703896) (lf 10537361555)) (node (lf 1368201) (lf 3260711) (lf 4832362550) (lf 1368201)) (node (lf 4228341815) (lf 3391859) (lf 96766150443016) (lf 4228341815))) (node (node (lf 1187975) (lf 6510338127) (lf 1035913683047514136) (lf 130855172161606)) (node (lf 846764701413228684) (lf 811059) (lf 1035913683048071196) (lf 846764701413228684)) (node (lf 1351104630041640972) (lf 3424567) (lf 5771886650) (lf 1351104630041640972)) (node (lf 1613893) (lf 9060122648) (lf 7305676342096147333132) (lf 1613893)))) (node (node (node (lf 1204357) (lf 15906513099) (lf 94561892663307) (lf 7674737329858134196246)) (node (lf 11879456909) (lf 195719848542244) (lf 5771804696) (lf 11879456909)) (node (lf 53330676293657) (lf 3318163) (lf 3892756532) (lf 53330676293657)) (node (lf 11215908654132681342992) (lf 3293533) (lf 7114244160) (lf 11215908654132681342992))) (node (node (lf 11074183301) (lf 14027448523) (lf 4832313351) (lf 104464342564896)) (node (lf 47832447000599) (lf 130857387475110) (lf 7114063896) (lf 47832447000599)) (node (lf 55528894275619) (lf 3227925) (lf 126450683002932) (lf 55528894275619)) (node (lf 11437512784544503578646) (lf 3391851) (lf 131948912312406) (lf 11437512784544503578646))) (node (node (lf 614411) (lf 1613973) (lf 126452897726560) (lf 8781541985277836836906)) (node (lf 18143888236557) (lf 7449927759) (lf 85765799723036) (lf 18143888236557)) (node (lf 96768164659336) (lf 3457325) (lf 126450682822710) (lf 96768164659336)) (node (lf 12819218590) (lf 3187075) (lf 8191246156226359771144) (lf 12819218590))) (node (node (lf 1302667) (lf 14966964382) (lf 94563771711512) (lf 1302667)) (node (lf 2214846487) (lf 1851570) (lf 94562295398444) (lf 2214846487)) (node (lf 8707709976289488486540) (lf 3440955) (lf 5771952186) (lf 8707709976289488486540)) (node (lf 1613957) (lf 4832034823) (lf 108861046964236) (lf 1613957)))) (node (node (node (lf 1597587) (lf 15906463885) (lf 1026915279751708679) (lf 7305649328194964455450)) (node (lf 1812111379) (lf 129757741858980) (lf 4295442456) (lf 1812111379)) (node (lf 10805805200) (lf 3383707) (lf 4295442484) (lf 10805805200)) (node (lf 16174686381) (lf 3490145) (lf 1080989262411497536) (lf 16174686381))) (node (node (lf 319495) (lf 14966972619) (lf 126450682773515) (lf 122056528871456)) (node (lf 10134634630) (lf 1630361895557480490) (lf 7114129432) (lf 10134634630)) (node (lf 15369347237) (lf 3277079) (lf 7114326068) (lf 15369347237)) (node (lf 1414164371814563866) (lf 3285391) (lf 81372987424776) (lf 1414164371814563866))) (node (node (lf 1663115) (lf 14966939803) (lf 1035953265466703883) (lf 114361960628286)) (node (lf 88521223397525) (lf 202317723713616) (lf 85766202408988) (lf 88521223397525)) (node (lf 783720904639398026) (lf 3309873) (lf 7114129462) (lf 783720904639398026)) (node (lf 4765294659) (lf 3383707) (lf 130851011411976) (lf 4765294659))) (node (node (lf 1695879) (lf 1585320401457250336) (lf 3892740120) (lf 1695879)) (node (lf 10805829787) (lf 7986798647) (lf 94562295431212) (lf 10805829787)) (node (lf 7449485359) (lf 3375425) (lf 7114129466) (lf 7449485359)) (node (lf 126457193447558) (lf 6442647563) (lf 7674737328758622568468) (lf 126457193447558)))) (node (node (node (lf 2483101701) (lf 129755929673868) (lf 4295393291) (lf 7305793443383040573466)) (node (lf 10134659219) (lf 61029808365607) (lf 125351036928024) (lf 10134659219)) (node (lf 12013838499) (lf 3178765) (lf 5771886644) (lf 12013838499)) (node (lf 3959857203) (lf 3424613) (lf 7114244168) (lf 3959857203))) (node (node (lf 1368199) (lf 62128917192777) (lf 126450682822667) (lf 104464745218086)) (node (lf 18143619768329) (lf 16175177901) (lf 126450683002904) (lf 18143619768329)) (node (lf 10846928735012479320070) (lf 3178785) (lf 6442926134) (lf 10846928735012479320070)) (node (lf 35738356244535) (lf 3457393) (lf 7305631303900850290696) (lf 35738356244535))) (node (node (lf 11611119757) (lf 794653) (lf 85765396856856) (lf 114362363281476)) (node (lf 103914386186389) (lf 132507124990128) (lf 85767678918684) (lf 103914386186389)) (node (lf 26941055131685) (lf 3473717) (lf 126450683002934) (lf 26941055131685)) (node (lf 13356277955) (lf 3506559) (lf 7305631306099873546252) (lf 13356277955))) (node (node (lf 2214731789) (lf 7181492323) (lf 6442876952) (lf 2214731789)) (node (lf 12819095707) (lf 7449862207) (lf 1026915279751872556) (lf 12819095707)) (node (lf 11879702699) (lf 3522881) (lf 126450683002938) (lf 11879702699)) (node (lf 40136939708425) (lf 85765396856843) (lf 6272613643467817746454) (lf 40136939708425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1663051) (lf 85769020735499) (lf 104463671476246)) (node (lf 3288604689) (lf 15504007331) (lf 3892756504) (lf 3288604689)) (node (lf 53328528777241) (lf 3195139) (lf 1035922479141011500) (lf 53328528777241)) (node (lf 62126769446959) (lf 3342673) (lf 6443155520) (lf 62126769446959))) (node (node (lf 9463472261) (lf 6375989319) (lf 6442893323) (lf 8191120068630932701216)) (node (lf 10537312403) (lf 130857387704518) (lf 5771886616) (lf 10537312403)) (node (lf 12013887651) (lf 3260687) (lf 6443040820) (lf 12013887651)) (node (lf 169328347742228) (lf 3424615) (lf 125351037239382) (lf 169328347742228))) (node (node (lf 106507) (lf 5839151171) (lf 6443040775) (lf 7453340383171314171946)) (node (lf 711654513434574986) (lf 7584211051) (lf 125351439925272) (lf 711654513434574986)) (node (lf 1450149) (lf 3309863) (lf 5771886646) (lf 1450149)) (node (lf 4228309039) (lf 3424627) (lf 104462731952136) (lf 4228309039))) (node (node (lf 1302673) (lf 6376054863) (lf 94561490010136) (lf 130856782774366)) (node (lf 846763051944411276) (lf 679987) (lf 94562832252972) (lf 846763051944411276)) (node (lf 103915460059277) (lf 3522871) (lf 6442975290) (lf 103915460059277)) (node (lf 1459205866317692932) (lf 9060139032) (lf 8191120057635816423436) (lf 1459205866317692932)))) (node (node (node (lf 1597573) (lf 14027415693) (lf 94562295316491) (lf 108861718052886)) (node (lf 14026940553) (lf 1603336999258325028) (lf 6442893336) (lf 14026940553)) (node (lf 87046200935750735069642768) (lf 3449251) (lf 4295409716) (lf 87046200935750735069642768)) (node (lf 11216124826914795126800) (lf 3277151) (lf 131948912230464) (lf 11216124826914795126800))) (node (node (lf 1105927) (lf 14027448519) (lf 4832313355) (lf 107762877497376)) (node (lf 47832447049751) (lf 1630363545429098570) (lf 6443040792) (lf 47832447049751)) (node (lf 55528894341157) (lf 3277077) (lf 7114244148) (lf 55528894341157)) (node (lf 11437512780695877238806) (lf 3441003) (lf 1035953265466703958) (lf 11437512780695877238806))) (node (node (lf 1155211) (lf 1605780) (lf 126450683084811) (lf 7453340386469849055280)) (node (lf 18143888187405) (lf 7449927727) (lf 85766202376220) (lf 18143888187405)) (node (lf 1400875) (lf 3522861) (lf 5771952182) (lf 1400875)) (node (lf 175926223028272) (lf 3219847) (lf 108860778528776) (lf 175926223028272))) (node (node (lf 1695883) (lf 6510338081) (lf 1026915279751708696) (lf 1695883)) (node (lf 6375612447) (lf 974951) (lf 94562832269356) (lf 6375612447)) (node (lf 8707709974640019669132) (lf 3473723) (lf 6443040826) (lf 8707709974640019669132)) (node (lf 56630687899719) (lf 4832034827) (lf 82473304375316) (lf 56630687899719)))) (node (node (node (lf 1597603) (lf 14027366541) (lf 1035922479140667403) (lf 7305658335394219212826)) (node (lf 5570207763) (lf 1062975421309026468) (lf 4832313368) (lf 5570207763)) (node (lf 2617548835) (lf 3178761) (lf 4832313396) (lf 2617548835)) (node (lf 16174686353) (lf 3514795) (lf 6443155528) (lf 16174686353))) (node (node (lf 581639) (lf 14966972615) (lf 131948912001035) (lf 7305658340891777351716)) (node (lf 10604437638) (lf 13355938164155175485482) (lf 131948912115736) (lf 10604437638)) (node (lf 1368103) (lf 3195163) (lf 131948912312372) (lf 1368103)) (node (lf 1414162721943142426) (lf 3375473) (lf 7305586267904576503816) (lf 1414162721943142426))) (node (node (lf 9887580933094851559428) (lf 1818826) (lf 126450951569419) (lf 122058542137406)) (node (lf 88521223397517) (lf 202317723713584) (lf 85766739279900) (lf 88521223397517)) (node (lf 94569476931722) (lf 3375413) (lf 131948912115766) (lf 94569476931722)) (node (lf 5033730115) (lf 3408255) (lf 5903633720499123699724) (lf 5033730115))) (node (node (lf 1433759) (lf 1859683) (lf 4295393304) (lf 1433759)) (node (lf 10805829783) (lf 7986667575) (lf 94562832302124) (lf 10805829783)) (node (lf 3154468903) (lf 3408193) (lf 131948912115770) (lf 3154468903)) (node (lf 126457663250566) (lf 126452897726488) (lf 108861583835156) (lf 126457663250566)))) (node (node (node (lf 2483134469) (lf 129756332327052) (lf 5771788299) (lf 7453376403172240179226)) (node (lf 10403111059) (lf 61029808136231) (lf 126450682773528) (lf 10403111059)) (node (lf 15235063971) (lf 3195149) (lf 6442975284) (lf 15235063971)) (node (lf 3959873587) (lf 3457381) (lf 131948912230472) (lf 3959873587))) (node (node (lf 1630343) (lf 12396644407632502259728) (lf 7114063883) (lf 7453376409769309945894)) (node (lf 18143619751945) (lf 1941733) (lf 7114244120) (lf 18143619751945)) (node (lf 10847144907794593103878) (lf 3244321) (lf 125351036928054) (lf 10847144907794593103878)) (node (lf 4362592315) (lf 3482023) (lf 87970057289736) (lf 4362592315))) (node (node (lf 6346382602072256233604) (lf 23354671132) (lf 85765799510040) (lf 111063962566726)) (node (lf 103914386186381) (lf 132507124760752) (lf 85768350007324) (lf 103914386186381)) (node (lf 26941055131661) (lf 3522869) (lf 125351439925302) (lf 26941055131661)) (node (lf 13624729795) (lf 3539327) (lf 8191075021639542636556) (lf 13624729795))) (node (node (lf 3288473613) (lf 15504023779) (lf 125351036878872) (lf 3288473613)) (node (lf 14966579355) (lf 210014640652382) (lf 94563771940908) (lf 14966579355)) (node (lf 11745452199) (lf 3547567) (lf 125351439925306) (lf 11745452199)) (node (lf 44535120453641) (lf 85765799510027) (lf 6493974572352735019030) (lf 44535120453641))))) (node (node (node (node (lf 1106053) (lf 1663171) (lf 1080949679992307723) (lf 7305793441184017317910)) (node (lf 5436219409) (lf 1876069) (lf 4295409688) (lf 5436219409)) (node (lf 53330676293661) (lf 3227907) (lf 94565114232876) (lf 53330676293661)) (node (lf 35737416605713) (lf 3162451) (lf 125351037157440) (lf 35737416605713))) (node (node (lf 10000343173) (lf 7449731143) (lf 125351036895243) (lf 7305703374689027883040)) (node (lf 10537312389) (lf 130857387704486) (lf 6442975256) (lf 10537312389)) (node (lf 15235113123) (lf 3293455) (lf 131948912115764) (lf 15235113123)) (node (lf 34638307581975) (lf 3457383) (lf 126450683084886) (lf 34638307581975))) (node (node (lf 221195) (lf 5839151123) (lf 9060483144) (lf 8191210146121038413866)) (node (lf 1286173) (lf 7584211047) (lf 131948912394264) (lf 1286173)) (node (lf 1351817) (lf 3326247) (lf 6442975286) (lf 1351817)) (node (lf 1564846) (lf 3252619) (lf 107761266884616) (lf 1564846))) (node (node (lf 1433745) (lf 6376054815) (lf 94561892663320) (lf 1433745)) (node (lf 846764701413179532) (lf 1666396739890462770) (lf 94564442865708) (lf 846764701413179532)) (node (lf 103915460010125) (lf 3359035) (lf 125351036977210) (lf 103915460010125)) (node (lf 1614019) (lf 3892510731) (lf 7453340366678639755276) (lf 1614019)))) (node (node (node (lf 1204359) (lf 15906463941) (lf 94562832187399) (lf 114359276273686)) (node (lf 11879587985) (lf 1603336999258325028) (lf 125351036895256) (lf 11879587985)) (node (lf 10805821596) (lf 3482023) (lf 4832280628) (lf 10805821596)) (node (lf 11879702701) (lf 3375457) (lf 126450683084864) (lf 11879702701))) (node (node (lf 73735) (lf 14966989007) (lf 5771837451) (lf 108862389141536)) (node (lf 84023517438318590189256710) (lf 1630363545429098538) (lf 125351037042712) (lf 84023517438318590189256710)) (node (lf 55528894275589) (lf 3211543) (lf 125351037239348) (lf 55528894275589)) (node (lf 1414164371814629418) (lf 3457387) (lf 131948912394326) (lf 1414164371814629418))) (node (node (lf 1269899) (lf 52232641470487) (lf 7114326027) (lf 104465416306736)) (node (lf 2214830101) (lf 131957436039342) (lf 85766739247132) (lf 2214830101)) (node (lf 58827831877675) (lf 3178801) (lf 6443040822) (lf 58827831877675)) (node (lf 175926223028256) (lf 3416479) (lf 114358336749576) (lf 175926223028256))) (node (node (lf 1302663) (lf 53332689952801) (lf 1035922479140667416) (lf 1302663)) (node (lf 6375596055) (lf 974935) (lf 94563771793452) (lf 6375596055)) (node (lf 8707709976289488437388) (lf 3522875) (lf 125351037042746) (lf 8707709976289488437388)) (node (lf 98531217821735768159698950) (lf 9060401176) (lf 87970862596116) (lf 98531217821735768159698950)))) (node (node (node (lf 7158066364012550996100) (lf 129756332376260) (lf 3624304651) (lf 7305676349792728727578)) (node (lf 5570224147) (lf 129757741613220) (lf 5771837464) (lf 5570224147)) (node (lf 2886000675) (lf 3211529) (lf 7114014772) (lf 2886000675)) (node (lf 1080961229026328720) (lf 3375461) (lf 125351037157448) (lf 1080961229026328720))) (node (node (lf 1122439) (lf 1712209) (lf 5771886603) (lf 104464611000356)) (node (lf 18143619768341) (lf 16175177957) (lf 6443155480) (lf 18143619768341)) (node (lf 56628540137507) (lf 3277083) (lf 4832313398) (lf 56628540137507)) (node (lf 12684992669) (lf 3408241) (lf 82472499068936) (lf 12684992669))) (node (node (lf 9887652990688889487364) (lf 1818778) (lf 1080990361923141643) (lf 130854635290686)) (node (lf 103914654638235) (lf 202317723467824) (lf 85767678853148) (lf 103914654638235)) (node (lf 95668988559498) (lf 3391797) (lf 6443155510) (lf 95668988559498)) (node (lf 5570601027) (lf 3441023) (lf 82472767504396) (lf 5570601027))) (node (node (lf 1695903) (lf 6913040483) (lf 4832264216) (lf 1695903)) (node (lf 14966595743) (lf 1941693) (lf 94562832351276) (lf 14966595743)) (node (lf 7449468971) (lf 3440961) (lf 6443155514) (lf 7449468971)) (node (lf 1035941177349128326) (lf 7113736203) (lf 114359142055956) (lf 1035941177349128326)))) (node (node (node (lf 4630618117) (lf 5436465223) (lf 126450682724363) (lf 108861986488346)) (node (lf 1220629) (lf 13208400242012121219142) (lf 7114014744) (lf 1220629)) (node (lf 11476983971) (lf 3244301) (lf 126450682822708) (lf 11476983971)) (node (lf 12013813906) (lf 3506533) (lf 125351037239368) (lf 12013813906))) (node (node (lf 9739988966106397196292) (lf 16174948559) (lf 5771952135) (lf 108862791794726)) (node (lf 1269787) (lf 15906676909) (lf 131948912230424) (lf 1269787)) (node (lf 15503515811) (lf 3277089) (lf 126450682773558) (lf 15503515811)) (node (lf 35738356211743) (lf 3539313) (lf 90169080578056) (lf 35738356211743))) (node (node (lf 81605370723245044590002182) (lf 1826911) (lf 85766739034136) (lf 114362497499206)) (node (lf 103914386137229) (lf 132506990543024) (lf 85768350122012) (lf 103914386137229)) (node (lf 26941055082509) (lf 3359031) (lf 131948912394294) (lf 26941055082509)) (node (lf 15235342531) (lf 126452897726475) (lf 6272640659568023879692) (lf 15235342531))) (node (node (lf 2214731785) (lf 15369789635) (lf 126450682724376) (lf 2214731785)) (node (lf 14966579351) (lf 210014640652350) (lf 94564443029548) (lf 14966579351)) (node (lf 16040452267) (lf 3178821) (lf 5771952192) (lf 16040452267)) (node (lf 44535120437257) (lf 85766202163211) (lf 87970996813846) (lf 44535120437257))))))
set_option maxRecDepth 524288 in
private def p11298 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c0e985b30b6e094433280ef0b7a170401a82d90b8605c417c80df015216c406d8045003e032c2dc4035807a00ec01b82ab0ba600b40bc829d08960fd41ef80350702042419146b58bee1ab401e80370b9a171c0fc85ce81bf037c007800701511ab635a86ad07c600f42fa825f001e001c17c80a901b6095a1d2c0bb074a00fa35ac6b503fe1ab401e86610cbd1ad62fb86ad007a1962148c27d05211ab635a81fb0bee00e435680bb0c111ad61f185f703f61aac1f7c25107dd1aae01c86088bef092c1f1825f0d6a1aac2fb46b58d6a07f401b85b28d6b00f412585f48277045409d46b3829e199a358c2c7053d1abe16381c108650c6e0ba831a8d5b199431646ab84120952354c03d006e1732353c27d05251a96160805b0439022608a80888d4709dc14446a1861a1a3234fc039006e16da34ec0370b790cee0cc833a8d2b1a541e0463385da1746163867487c701cc037826b0ba20f8a308c66105f1174601b86650ba2184405d86328ccb01bc03181108cc301cc03182b90485184601c86108c87190c330829d0cc917b60e0868107d307341f2c37b07b90f8e01d803707c60fa41f2819903820bc418083d507ba0d5c1bd81a10bda0732201c1b7080517b6094818302950c9e05d80bd0bd902260b88326804b0094044804083c30784175469b84f20a2234bc2c504f21a5c156416b836e0b0402d816a877307040e7437d86fa0ee234cc27905161a5634a83a08d2319ac17f4679856e0be233bc28b06b70e141ad4457833202840d1445585ea19e2229c38906d911360c08360887719dc1eb412787260f5a092c125024e0baa0aac033022a0552219c2ed05fd083e10782f8883f0ae416d431f84ee09ec2ae431986320c7a041c08300350d4e0188352846b08d40fa441586fe0dda201c05b01cd0f0613b828a86e30dc41cb434d858a0bfa0dac1b50806096c22641b5836a0be416084150782107c22b83b1069a1a4421d441f874e06d6023804b008a012417b81b7082a107c219819b036a0db419b838902c604a409684530526115413a82b28d2f0a241be83ac8d2b0d740d04693837a06ca348c04500920582342c1e9049919c60cc81c103550a560f4829489970dac1bf868c87a7097c12b43cd858a0ac21e5c0a7049909fe140827f002d05860c4816087930cdc1b643c7869a058a1e2c19b03690f0615e845508a60ef6025804904f20aca190c04b04460c821d9c2c104350ebe0348067059d077e0ef82ea874f0ae417c43a58d0a04321d1c23503e10e760cd81ae873708b40f8433b83420d5c1ba81cc865b0c8419d432b821a0cac19e400581460cb40024319863200fa194c019065200fa195c32b01450e561bd81ce86cb0d641aa432780660c9a0f7c0eb06c900fe017803e827700cc09d415180920542060c047018100d601a81ee815f00c40574055808a01521c9c3c907890e361e483a486c70f241b1437d87920e6a181c3c706050cae1e3832a84930f2c124432187960c820aac3cb02a90dee1be837a86df0df41b7435d86fa0d721a6c37d06990e2e1ca839287070e541c14389877a0eba1c3c3bd074d0e161de839c85cf0f4c173437187a60e8a19fc37107090c261d9838c860f0ecc19f4157879a055a173c3c105cd09761c4825c860b0e2c12e4249870e0922002c30900090c0e183800482af0c14002415586060012028c05102ad054e0288152818b01440aa40b5807202d202ec04d00b902ce01c80b2816300e4058404f809e03120f9c03d03e507d601e81f483e300f40f8411383ba044a1a5c2bd05f10ca618b83cd0652028a19bc3bd069507de01e81f682fb05f419b4325805219c209ec0330279017e192805e819701ec06543cf89960704269432d87660cb21dfc3bf06fa0dec0e8435380be0d4c05743218642017a193c32702790f0e1e783c305cd006e017801b007d0da608c816a823f014408f4349837a07320e5c3d503030f3c1b4417d87660d2207dc0fb0302072a08fc11f02fa055a347c0b703451a360cd81a286cf0734189c31306cd1a2e177826106011a260cd81a08d0f06740e181b08d07066c3414685867a0c661e383188d07068409181b082bf0f4c1b34057808a057c02b431d879a0c721a7c34f031919f6335839687570b9c1d58396863700cc33e40cb81d2032c02f805506420f2c18d43238646017a1c0c3c7070119f608b813c86630f1c198435386620f1c191430b86160d4a1b2c031003601fc05d8343807e017c1b28314866b0f3419a433b86760432199c33307660d0a1ddc3cd06510eae1e983c0868b0f3c1d54327868a017c18583268317062c1a7c05f069e0d961e58320861f0c3c1dd41c983d20a420e3c1c900ea071a188c31106c9048e33e83668243048409182ea86af0f3c1ab4373813e068a08dc11b002d0c4e18983728d030bc4180467f8216073a1afc37306b30f4c1af430d86b2073c186837687a30f4433ec3d306a919ee0cc81a28cf302ac0d543c5878a0b9a33bc30d06c606aa1bfc3c906b107960f2800506fe0f2c181467585fa0b4c1e883d30769047617881c10351046e08d811d05d5044e01e823103e1010601b8040821f044c032810e8ce708bc1214671806e0234020466f836e0be21ccc3cf073119b616082f88cd70f4c1e842e185c20682334c18905ad199e0ce81bb035d) (ReplayFast.packedGroup 6 0x145c199c1bd0d150ba6075810c855f077c0f84295858a0c62146c56d021615820d7c2af08a606ba12cc3b50a8903f607e8258840b06441e8810882fb0d6c146415185d20b52078c27701e1030618e868702a205f4060413d83c6081414a40af857e04cc353400d879607040e184928007003402040018002000c0578333027912962658440890f121c2a481c30acd121e0e081bd0a79118e23181c1037a14fa07cc0f909d6070c27943e98a8e070c2b243cb87d2121a1dfc68f039d0ece0de81c10a75023604683ee85c307041df428185de0b82026c2bd03d2013210ec3cb0075067e0c982da802b0054009819e84330aec17c4207843a08640f182050d2d079e0f38207076504c6140813100f90a160de828507890f8e1f183c487570eac144423d82e204f210fc21f0479083613b820c82cf06ec33381cd029a059a0e4c2bd03910a4e15f829286570244075832a863b070c0ce81ae803b0d0418e801c852f0af414b44638ad2070c2a5417f82fe014221dc22d03e90d9e33381bb06cd0f2e1f283b8836306740d8437d81fe02d2198c029008108c62718463021613620fbc47b04c211e2005c0b501660194005804083bb08c40ee81f686070984110c2210216041c2304221894a041426b41c586620c0c12283ca8137026c0594127824e0c02078c2d306fa0a22043c0f1038a021a0c5c06f0cfa0f02043c0870442062a065c0cb05590d96178836481d30bc421d86808127024c07480c0888f18a431382510bf90f8e2748374800f111c00383e28a1b0bbc21d868a89df0f941e244e9830211060cd81b087c70f8c1308440888f001c223444b816e073a1fcc0b9016e16f21fac19d037606a21f8c0b707e10a5602d83b280fb0af414a401d80fa00721f8c0eb07950fbe013804080a706dc336404d809a014c10d4335833606f41864317866a0c5a1f4c1bd0909037e0de80df0d110f7e0ad81cc81f307040de84e8816308bc135409d81f2027405843cb812202ba186c30d034108ce1198258878f0bc433843c5837a073a1b2c19106ca19c2077c14f01dd0efe0de853685bb0b4416e43bb837a0c040e581b280ab06f402a81b2876b06f40e08538874b06f40d7439b86c60f5a1cac06900ee04421c0c0f704d503be34481bd01dd0de60cd81990a750dce0de806e867714340e1851286530b1433a420b84160be20edc1db03e50b8e13c82ac81530e64054428f85e20704162818905210a161f282fe850707040a98108805b0a0c016413f850a04fa0e8c1890cd209c40e841a5834a068404f82e3051e0932184c691076907be0e082c503dd09a602f830904d10bf609682fc81c302fc070428f83c60a3a16bc23b05ad0c8601d83d1032101c6038831984f20aba187c12d0d310b5e1df82d685d30ba40e642fd83321a52179c06904d50ba61878378842f08140f1821685cb0b1408442e185da1662154c18905a904fe09f82a885b30adc35342b5856e05d2008c2f1002108ce119826a84870b94121429187d20bfa121c373049908ae15e81e90521033605081030199089615b829081130214044422383820cea10ac37f05c108360cc82f305cd06560ca82de83df0fa408441eb820e040c23d41d5825a13ba0e9c12d032306640d0417582521a9a0b3c18302d103360e080cc82cb064c16f4153872a0f72091c22b0485045e0f583ca82130bc40e082fe81df048c1ce40df87a20bfa066c30d0cf5032e1a280a9876e0b4a051c2ed058e0bf203dc3c502461a22039c27b05920ad2038c38907b20bfa037c2c70865018e085845a80bb06440b7405783861a1c02ac1cb05fd013e17686b0803b007402b403d806601ea01dc1c10d0100de0228049080a0fe401b84008073011c02483c4806f0ef409683c7076100d617482a8805b0a1400b401f83b60e6a008c2c705fe0f5c1b1838d03520b8c1504007805a001c01c8037002207ec2db4011805a001c00f8011005a1a7a008c03903fa183c01c86650d5617fc01c8215003201fc05e80110bad00b600f8035007602e4016403b800e0fbc1f14035806a09b41f14035803e02dc1f8402d8cca1a7200dc0eb010a0d4a003c665000d003e04f824c800f001c01e862e800f001c0658035001e007c03f8019005a006a003c00f000e00d400f8039007a182c04880bd00fe0ca2007c00f018e01bc00f804f019200f430f402d81d60e92003c00701d6006e01c803d0c19001e3088007006a007c05e807f003200f42f5801186320152003c07300c6090c01a801f017a01fc00c803d00e200e40088215041a001c01f8315062e0eec00d816702a600b43038091014500b600c803d007600e4016863f0c1a197432480910151006e03f803d00e200b4008805d03260b640a9801b019a198c190865c819b05e40ba864a80bb00ec01b814a803700f401d80390c0618f431c86350c82012c0bb822303dd001e03180c7000e017406480bd00fe0064037803d007600e4016800f02ca059c027861d0c26185c30d86150bf2075400d809100f60c5a065c26f07c502a60ea807a80ab033402a407b8092045c0ab405580f6015201ac01f006e00f401c85b500de018c1f180350b9202a408885ba815302dc13783f0806b0f8c12f809f04aa0824126401f87c617dc35686b50d5200dc2e3822500e6018c3308243007600e401b802d001e)) (q (ReplayFast.packedGroup 6 0xd6a037c6a307320edc1cb866b058e01bc07880a30d5e021c16a41db893214ec2bb80ab013a05fc0e38604835f18bc31681fb0b7906a612d845c82d705ac241847708f611e40fb82ef035e0d6a0b5c1a906b6013423e816b074d07262ee85db04a217520ddc2c906b5063e176829081530b1416080a8809b07240f4804d031d06be11d832882d705ac161854908f6060c23a847302e211e20b5c16b035314b422d416b80a611d4232847306320ec41b786b308e1057e2e2821b0c5501f613d82c900f904ce289844d0d6504660e0829080fb053c0ce807c81ff066411f867a815309e402d8207046e02a2009c1bb002503ce07f80b081270b14049816b0252053414a8071042a0eb2072c093023205aa05ac133048102ce079827e8027004c04f868d06aa0d5c0af8375062e0e72009c05b036e100c07281010a65000e05580b50006076c0f9843b002602cc0f540b58c1a02d404d800b0c5e17d405e85cc82d30aec0b441858a3e11fc085853082af12d429381570ae9059e17881a907361a020abc5a30336155400081c30a19024600084ef0665000629180010afd01f60e181ae800315ac000828100fa165c0cd81bd0122037c17f812907aa0f740c0837b01920e941a484db029a060c0ad84fd057e05a2048c0010b320b242cd407d8ad615fc03e812d01de166a03ec0010b320a042b5857f0122167403e84fc812306f40cd827700de054c16983d507ba09c41cc835707860324144868d012a075c124825c80fb15ac2bf82bb032e15341618205021204a41ea83dd03020dec0648167036e136a01ec1a5055100062bf854d03ea167403e8597007a0b0c14c8443087e148c08483dd06f60f5c1b183d506ae070410281990cf60f1c0e681cf025604bc08e868f01d60fc40488185065e00040ab41f583ea165412d821909b507d603e8597007a0b0c27e8523025a1534102857e80fb02bc27e82250b3a15fc2a6827d00fa06242918129044500f62cd8523053215fc118859704f207d42ce82c5046a04bc2a6819905e2070417281f100e20f5418d8357068a0f0c1a0867b05c6076404a803c846b15fc29182050a9907d611885970a46065c27e812d03e908c62bf859b0a4609f405782a709fa153409a8199038204740f883610b3a0d5c0c88129025a0b642cb41f589fa15fc2cd80ef0ad507c6178854103510186287812d09d90026004806081930dec1ae836f019105c61308308827705c409d41078b3e042c2c040f38462041c082858e805b00b4126402b805607c2073c221096d023e073808f01c9000e0fa81f300d2000a047c0f3011d04f611a81dd04a9032e08184de815302a409e80ca83c304b411e4077825a142203ac07500ee0b420e2c35703020382088c2c5069a04440e283d481c31a34070844080c7194414e863a80830f0428b8396804f01041988026806300c40314015802a07820c7c18f04990a7e12c812503da118a05dc6210c0202ec2df407980f20b7a014c029029501860308040847b07b414f41c5846e07120bfc3b307d1047e08f817e843702ec3024217822609520cac23d042e16ca014c029064a0654020409d813a0df412b41238246086a14fc277053e0dc4145432785e20bfc27983d684b309640e183b50ac509fe08384a8846708cc12b423d864e0f120f5c1eb0b6d085e1fc85b683d7183c0ff860882230b14088401d822a007411e41c587320d1434d821705c5032624080c90d1906fe0e1806e815b06fc05681aa831f029c052827e82db1a3c1e3413189ae096c2c24051826604c40284063812e071202ec1eb00c6132202cc2c100b20172028c16d0126063c028417f82fe0aaa2a0c39b06990d663448540848307a414b423f86aa0d6408e41078462040c08384c080f3090411f807885e701941794027804e09322a4c2f705b503f607e826a8a8b096c26b44158d1210541a444e9817e13a2195c0b7065506c6055819d038606c422a450d815614320d8c361036203a229fc3df0d0d06c612f818107be06c226ac14f05290f7e05f8256824b0b842a182e103861582062c12501890c660a78318855f133c12d854e81eb135412d856c816b03d405a416d836e05b2015c015055d001e003802a805b001c016427f800e09fa03cc00700f1005e00380168687040c05086a0862f07340a6818302d505b6160805b02d9067e16181978576067a045c08b032d0aa61db82a8844f06ec1ef866682d306dc0b44093836e016c160816e810306740cd851080ff0b0c102403f81260c5c01f402f810200bc0b98227068500fe00c807f017a00fa29ec049008a178a0a9c15300dd0f4e05f83d28a6702fc1f1435f86be073a296c25b08f50f3e1e781bd03861332285c1c1037a142a290c1bd0cfd145e3358432878b17bc1fc85fe819303241e24481837a110208dc1c30d01024e0648092805700ac08d402d814e0294016435b8a4214cc240810b06b5144e0dd83e489e70d8c0d444eb815613aa08cc11902fd0d6e29085330a2e13bc1ad44eb838606742864219836e08621f2c19d08a90c2617781bd06920f9418040e1813e0382169c2c705da0442112c1e9044902a616280a90d35044618482d281e30b1c078408f811e04420efc01503bd06b605581ac87a304d408e435f86be06a21e5c19d07850696096839906ae06921adc52d0a42) (ReplayFast.packedGroup 6 0xf601e806d00ba0bf428c403d80da017413b8049037601b402e8277009207041768109052201041ea815b03020c7428a40058582024c02e80050a32145427281bd007a055c0c481cd06ea0d14043409385ee19e40ab80050a321454272835b029e06241b3850e800b0014049403d85ee0e9a002c2c1000a13dc2c1830f03361582002c2f7000a0e9c0ab4005858200f4207850104f20b142768199000900f601e812d031210541628572800b0b940e0820501420f541ee812f02560d5c1bd83bf00090286172839b078d024e15e805c811f06f4070406d816a0d2c02681b880c7018c32b406b80d601b4135408b8126000a009c55b0b1214ac045857b0026138406684ba811712ec282852b0b12169c2ad81990116068c0e9809f0d0a16b2045c10b06ae0dd41dc408985da0b1c13b8385070e0f0409d82a0806f089c0c84005806e001203dc03703c901e601b832c805f00dc0174073806e0222037c03704d100c601b8030803700dc00d405f806e055202dc03706a5015e01b805e80ab00dc191404b806e0d3a024c12d0cee0642023c2b900f101161788056808701bc01bc043006e096c21c4043806e010c12d83f28087010c04580370206011c02280a101a20ce41bf845704b6109201cc313069100de02183fb008600e401b81b905f100e602a805b0072096c227403980aa016c025803904b6011c02484190d2610e201cc04b00aa016c01c825b03b5012e02a805b009601241b68389077a01cc0da808f00f610d41128430811f010c045c123000501ee03d825b089101ee0238049057e1a9c094807a80b7010c023804b00920ff4202840700b60aec1b68389077a01cc20081b50d4e04a403d83fa80ab010c025804900aa096c202813300b5015602a844e80b7010c023804907fa1a4c1ff40558872012c02483cd07620dbc023869303b5010e02a8043008e012c0228049038e016c047840b0842070430c86450bce03741d38435031219340bd808a811f010c02a805b038e012c02481bd018a191202dc0470852108c0e1868706de0f74340825f04a90156023805504be016c21484230d0e072c08d405b80aa097c023804900b610640a6841680b7010c02a825f00b6071c129808f03b61084061821c811f011c0228049077606f403d82ed05e21764094812d036a084c353842680b7011c024815d081501560218047008a012412b80d900aa179406e805b0872076c04786930cf20db42248389077a113a02dc04901b2015412b80450bca0354312805b0852030e08583e680b7015402480d9008e016c17783bb0092030a02dc05b086d030e0e384230386191a02dc0550092011c34983bb06da0604176838906ea030c0da40558086011c024805508221034205869303020dd429083e080ab01540ed8261085d015602d8055036a010c0238045009206cc1b683370712038c047844f077a058c15a844881c701540da805b008e01240d9818106ea0db41c480c38096012406182b3056209d416181130549030e21e852107ed016e07b826105f6016a02ac0c300b6011c024826105da10bc02a84368187036412b829903ba030c02280490a7a0a742ef82fb01f6178206cc0430189030e06c82110499023e0238045009210e40ed841108a21a4c1e4816080b7011c02580490872076c227869308a60ac2021c21900b606dc02182c103ce038c08b80c3002e04440c1808f013e05140ed8429086a01c4216810b05ad05160a28003083605c420e40f7886e06f421740e381c6095c07b823282bb10240a6c2f10775051626580388267114c1e64037857a00da046c08d0499048e12d83fa823305ac346807081e303c4001411580b6048c352411186d205ba083c0ab00fd03c634681da815f0724223815d0c46189412885fa815b0aec0b240938d12076a038c093093605ac242819900e2119c187849e80e3024c24d816b092602b4250848505e200340ed8193032e0b0c24f820500e204a40a6825b02d21172056c1db015a119c0ed825b08ba02a424f40ad834a0dd41db81d0812708ac24e80ad0126128415c82ed03b606a417c804d00fe125c0db849b02d6078423340ad893a0b2424f409383b6024c13084968127076c03f82ed0476174203fc4b302d6128c03f828707da0fac04881c10332024c0ab82c505ca07bc0f8820507aa062408a812906ae11a4149867b04ea0084002409380fe0a1c0b5809109460adc04982c305920b6c258814505b1024e15b82f103320814084811902520f5c0c1829706c60f44014407f815e01fc22f825b095901fe251807f037a125203fc16b00ba128c03f8157058a02b414881830125001616281c105ca066417883d507ba0d5c1a283c306f619ec15681d9012a073c067800480ff01fc09484a302d602b402e8193032e122416181c105e2042403883d507ba05341ab837b02d219ec0e780cf08bd01fe25180ad02d603c40ab819700fe1222078c4a302d60b1424a80df015f0bbc00040ad80ba05ac234812d094603bc24a40a385ea02b2048c05d009a0aba02ec5810ade167c25781070121000e0018531014602bc28e851103820bc405182c100ba14d4088835a815f02bc297405d81460864051851d0a52017417781db033e0a12001c5250a5207b42888299000611ea051c35b03b6139c288851d02d604cc294408789aa))) (q (q (ReplayFast.packedGroup 6 0x274302401b845e01fa002c00300360de40ed82ef0042023c0ed81c704ae027405f805500860f8c220836b06de0d8c1ee82ff060208a400280ed00e60fd424680b70c0900862a384a708aa095c27483608037097c1bc801b0a8e03a405584a68037076c12f81c705de023c18083d507ba0d5c1bd80c9011603c40e78021010a0cac1be86048023003c25f801108d60a3c25e4011896e096c0298460801f003c15d8197015a064c1618011038206641028327025204d4014808d029500460c981970aae096c07284d0801f01b4007848b0aae00f408583350a71003e03681c1002212e42d2805d0cfe00ec1ba800f0af100460e0801107aa01741ab81d308d500460e082f105fe00ec161825f04aa044c1558141083d003e12f818107be1202002c001058e0014164855e800b0b241ad82c3032e01b400082c90aba0c7c278812d05160e841ae8358800306ec00d8037053a001400782770532012412282470066078c3518023073e0e84097805f07060d7418a867b027a0004008809d012100ce121824d06aa026c335813d0c1a069c1278680801f09dc0cc82ed041a0eac1aa81e3001e19ea011c17d0321004603d80830001001601b80330046006c13b819905960b1c16682ed038200141e380a900220dd41e1824f00c100de00d8199059a00dc0e0811d01fe02241b0836306ae0ddc0c881cd019e00c201bc01b04ee066416482ed0092014415183a906220104255402385fa006e164801b00da164200dc06d01320664164801b023a00dc2be401b8382066416582cd05da0a6c011836b03020dfc1b18375078e073c347801a80470bb416682cb013200cc14d802300de01c418e805b02b617b2037c1c10592017401d857d00b7097c29f40238332068401183650642088c1aa80ed030e0b9c04b824f00b6042c037401b838206641b5836f03020dfc1c983dd06ea19ec04a803b039e006c0e6403786c20d8c1ab818106ee00da04cc2c7058602640368593032e13ea04cc2c3058e0b2405080988023073c00881cc8143066416482cb058e0b3417682c30142028a054c21d002217b2050c06d0382065c23684130141028e0e084c708b202860028454813316bc03681970a05018617e82c9058e0b0c2d781970a0d00460758010800b0c441b183dd06ee0c040e78005039901760cc83d507ae0f741ab836306f6068c22583c680af16cc02e85f4803b18ec2f48637003a193a02ac00302fe1a0c0ed404b827205cc193403184ee0154095812f010a00c409681c10332012c0198327058e0634185826d0609012e042805501da066402580570d5e0c1c13683d507ae04341ab836302d900c6076819905e208a4131810907aa0f5c1ab83c306c619ec1e380b700620cf4174405584ee07040cc82f1064200ec0b380e9024e0874095812d025e0f54019813901d602141ab867b0d1e00c419e835100aa04340c682390c65016602c806081270124073822101950186030865a80f3142c19d405980b2171c03c85cc80c3197c03085ce812302e4306405980b2017432c408f86120f4c01c408983320bc41af407d898611b4262807d091d021e318862f00ba16f203fc20901f901de009807f0b1e000c26080cd0156138c1b2821900ed01fe130807f016609cc1c8838f06ae19ac01d84a90a3e115c26c407f84c20864231868b07aa0f6c1ab838b04e606140cc850d03a611ba000c203000101ee100800080f307e4000406183f6000202ec1fd000101660ff800080a307b4000404f835e0002021c043000501361f7824c805b00b4175403980721202024c51b009a16340248587009e04b427c82190261013e024804f0b0d013602485870a36013427c812d009f158c0cd86990b15013602485870b0a096c26b80a90b1501262c2804d0a89010e25281da80830bd40d6403d83aa1562011c19903820c32008c0850095001604280ed0095000600285430ac201fc0d88000800b008c01e800509ba000c066807e800b008c01e800303320104063844500220014000804906ae010c0c8817500b901260e0836106ea0f5408e84550146073401d810902f2021413280788087008c01e8003008204041ab818103a613fc0db808f03b5010601e80230382073c1bb836300060f1c0838000807b008c03f810b043a098400040238a1e0124276855300da017409680ef0a6d004600885a10aa2000403f84eb0ae1006e127801a80230044020850e802300440208514802301b40e1819d008200f4176805d00220004272807f032e02ac16181ab073610ca008c277038600f41768157058e06fc0c58011008a0f5401981370796010c0eb8099004601ea020c03d0082013c036805d00fe000413b81c303320bb41f280ab06c20c44074835703020f2c1ee82670322115c1ce8247086604ac0bb82c90181013e01e84f5008200f407a804f02ae10ac002805900a2017202cc1b703321a54021812903c6016408a404f832e01fc2b082c3051a0a0a020c537007a01040ab84ed05da065c03f8543024a0b0c1428433068604041ea84cf036e0712020c03d009213dc01e804909ea06f402080908093001433782ae808309dc163843302a6054416983d707b202140448271071a0d1c027833f043d00f601e850f0082066c29b40418a860564036805d00c2143c0d083550cd600042a782e10d15) (ReplayFast.packedGroup 4 0x8bc036802b01fa006c00a824d009a013c0028079001a121c08283cf014a014c00380f9025a02ea002c003003608bc01582f3009a013c12680fd002a19cc058806b01e608dc0e3815f013e01b400081c700e204641aa866b000a02940538053002e048409f807500fa018c03b8490800b1a2c049400380060bcc0138003000200241be82f3038e0164043824b000a003413886528013077c1d14005800a0932001c003042e003c006800900b2092c005c09d032900260018217001e003412c813f0002002c0a480250012050c1558035002200b402683af023e0f3c0568105015e03e2007c2990002071c0078149004a051c0a1801c80230024198806700ca01a402382ce801f003c043400586620652001c13d0002071c002824d0006021c007829f001a00442e480bd0be500461378057017a172a007c65304de1952001c001038e05240018330800b00040e3824b00b205240268003828e00940a1806700d20b74167800300c60072001c25908c60984321400182fe0044002804900da0004007800280030014009804903b6155c00180810b4a0bc4000818f08660a1406f804b07ba03240184011800a01242ab82f10006076c2d58029002201741a685a8805316ac2ab804900260dcc02e84b6804708b40154021803e194400d865504a2)) (q (ReplayFast.packedGroup 2 0x4125800b0006000400f824b000a071c006807102d6008432a86510c5617c42e28049091603b400c803f007200bc0224001800a000c0e38009001e003432a8001000e0c0a007c00300120014000810b020a012400384d309d61332004c023009d001e12b8255049a036c105400580060004079806b05e6) (ReplayFast.packedGroup 0 0x408783950702095c12a80d301ae083c126400180060004192808c8003))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11298 : (runProg 5 (evenMask 217) (s11298,get4 s11298 0) p11298).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h76 h84 h92 h93 h102 h106 h108 h109 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u91 := (R u124 (R u92 (R u84 Z1429 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1435 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1438 84) 92) 124)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u106 Z2271 106) 108) 124)
  have u112 := (R u124 (R u108 (R u106 Z2280 106) 108) 124)
  have u100 := (R u124 (R u108 (R u106 Z2282 106) 108) 124)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u108 (R u92 Z3107 92) 108) 124)
  have u128 := (R u124 (R u108 (R u92 Z3116 92) 108) 124)
  have u116 := (R u124 (R u108 (R u92 Z3117 92) 108) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s11298 := ⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z1839 u44 44) u52 52),Z4099,(R (R Z7213 u52 52) u116 116)⟩,⟨(R u7 Z340 7),(R u121 Z2542 121),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u7 Z340 7)⟩,⟨Z758,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5254 u100 100) u117 117),Z758⟩,⟨(R u71 Z1172 71),Z3645,(R (R Z5592 u96 96) u100 100),(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z43 1),(R u7 Z1986 7),(R (R Z4315 u91 91) u93 93),(R (R Z7409 u52 52) u116 116)⟩,⟨Z452,(R Z2635 u52 52),(R (R Z4823 u76 76) u93 93),Z452⟩,⟨(R u65 Z851 65),Z3382,(R (R (R Z5348 u90 90) u96 96) u117 117),(R u65 Z851 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z3783,(R (R Z5688 u100 100) u112 112),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R u102 Z2072 102),(R (R Z4478 u100 100) u107 107),Z7617⟩,⟨(R Z621 u45 45),(R u126 (R u102 Z2818 102) 126),(R (R Z4884 u76 76) u112 112),(R Z621 u45 45)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z3500,(R (R (R Z5427 u91 91) u93 93) u117 117),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u63 Z1560 63),Z3833,(R (R Z6816 u52 52) u116 116),(R u63 Z1560 63)⟩⟩,⟨⟨(R u71 Z318 71),(R u63 Z2407 63),(R (R Z4742 u76 76) u107 107),(R (R Z7830 u52 52) u116 116)⟩,⟨(R Z701 u110 110),(R u57 Z2941 57),(R Z5024 u107 107),(R Z701 u110 110)⟩,⟨(R (R Z1100 u30 30) u54 54),Z3574,(R (R (R Z5509 u93 93) u96 96) u100 100),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u65 Z1704 65),(R Z3983 u76 76),Z6973,(R u65 Z1704 65)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u102 Z1951 102),(R Z4195 u91 91),(R (R Z7270 u52 52) u116 116)⟩,⟨(R u71 Z361 71),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z4801 u76 76) u91 91) u100 100),(R u71 Z361 71)⟩,⟨Z776,Z3323,(R Z5293 u112 112),Z776⟩,⟨Z1197,Z3742,(R (R Z5620 u96 96) u107 107),Z1197⟩⟩,⟨⟨(R u65 Z65 65),(R u7 Z1997 7),(R (R Z4371 u93 93) u96 96),Z7441⟩,⟨(R (R Z487 u76 76) u90 90),(R (R Z2663 u116 116) u123 123),(R (R Z4833 u76 76) u96 96),(R (R Z487 u76 76) u90 90)⟩,⟨Z864,Z3413,(R (R (R Z5383 u90 90) u107 107) u112 112),Z864⟩,⟨(R Z1363 u28 28),Z3792,(R (R (R Z5798 u107 107) u112 112) u117 117),(R Z1363 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z2105 u42 42) u45 45),(R Z4651 u112 112),(R (R Z7671 u52 52) u116 116)⟩,⟨Z653,(R u63 Z2836 63),(R (R Z4945 u90 90) u112 112),Z653⟩,⟨(R u92 (R u84 Z1013 84) 92),Z3522,(R (R Z5437 u91 91) u96 96),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),Z3861,Z6864,(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z2423 u45 45),(R (R Z4772 u76 76) u100 100),(R u71 Z322 71)⟩,⟨(R u7 Z707 7),(R u121 Z2962 121),(R (R Z5208 u91 91) u93 93),(R u7 Z707 7)⟩,⟨Z1124,Z3591,(R (R Z5516 u93 93) u96 96),Z1124⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z3998 u76 76) u96 96),(R (R Z7007 u52 52) u116 116),(R u106 (R u102 Z1755 102) 106)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u102 Z1957 102),(R Z4227 u112 112),(R (R Z7290 u52 52) u116 116)⟩,⟨(R u1 Z389 1),(R (R Z2607 u116 116) u122 122),(R (R Z4808 u76 76) u91 91),(R u1 Z389 1)⟩,⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z3339,(R (R (R Z5320 u90 90) u91 91) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨(R u84 Z1220 84),Z3759,(R (R Z5639 u96 96) u117 117),(R u84 Z1220 84)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z2016 71),(R Z4399 u93 93),(R (R Z7481 u52 52) u116 116)⟩,⟨(R (R Z541 u76 76) u107 107),(R (R Z2743 u54 54) u61 61),(R (R Z4844 u76 76) u100 100),(R (R Z541 u76 76) u107 107)⟩,⟨Z897,Z3425,(R (R Z5398 u90 90) u112 112),Z897⟩,⟨(R (R Z1470 u30 30) u61 61),Z3809,(R (R Z6729 u52 52) u116 116),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2207,(R Z4663 u112 112),(R (R Z7780 u52 52) u116 116)⟩,⟨(R Z673 u30 30),(R (R Z2877 u117 117) u127 127),(R (R Z4957 u91 91) u107 107),(R Z673 u30 30)⟩,⟨Z1046,Z3547,(R (R Z5449 u91 91) u100 100),Z1046⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3880,(R (R Z6881 u52 52) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R u46 Z2469 46),(R (R (R Z4784 u76 76) u90 90) u91 91),(R u71 Z328 71)⟩,⟨(R u7 Z725 7),(R u63 (R u57 Z3031 57) 63),(R (R Z5218 u91 91) u117 117),(R u7 Z725 7)⟩,⟨(R u7 Z1135 7),Z3613,(R (R Z5527 u93 93) u100 100),(R u7 Z1135 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z4022 u76 76) u112 112),(R (R Z7143 u52 52) u116 116),(R (R Z1813 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R u102 Z1974 102) u110 110),(R (R Z4259 u90 90) u93 93),Z7364⟩,⟨(R u1 Z405 1),Z2613,(R (R (R Z4819 u76 76) u93 93) u112 112),(R u1 Z405 1)⟩,⟨(R u65 Z843 65),Z3353,(R (R (R Z5340 u90 90) u96 96) u100 100),(R u65 Z843 65)⟩,⟨(R u57 Z1239 57),Z3776,(R (R Z5675 u100 100) u107 107),(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2038,(R (R Z4443 u96 96) u112 112),Z7571⟩,⟨Z548,(R u126 (R u102 Z2812 102) 126),(R (R Z4870 u76 76) u107 107),Z548⟩,⟨Z935,Z3454,(R (R (R Z5422 u91 91) u93 93) u107 107),Z935⟩,⟨(R (R (R Z1547 u90 90) u93 93) u96 96),Z3828,(R (R Z6777 u52 52) u116 116),(R (R (R Z1547 u90 90) u93 93) u96 96)⟩⟩,⟨⟨(R u102 Z289 102),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z4709 u117 117),(R (R Z7801 u52 52) u116 116)⟩,⟨Z683,Z2914,(R Z4986 u96 96),Z683⟩,⟨Z1076,Z3566,(R (R Z5475 u91 91) u107 107),Z1076⟩,⟨(R u1 Z1677 1),Z3884,Z6923,(R u1 Z1677 1)⟩⟩,⟨⟨(R u71 Z333 71),(R u57 Z2512 57),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u71 Z333 71)⟩,⟨(R u71 Z742 71),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R Z5238 u96 96) u107 107),(R u71 Z742 71)⟩,⟨(R u7 Z1148 7),Z3617,(R (R Z5553 u93 93) u107 107),(R u7 Z1148 7)⟩,⟨Z1819,Z4055,Z7181,Z1819⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1842 u44 44) u52 52),Z4103,Z7220⟩,⟨(R u7 Z341 7),(R u121 Z2547 121),(R (R Z4796 u76 76) u90 90),(R u7 Z341 7)⟩,⟨Z770,Z3317,(R Z5279 u107 107),Z770⟩,⟨Z1182,Z3658,(R (R (R Z5594 u96 96) u100 100) u117 117),Z1182⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1993 7),(R (R Z4319 u91 91) u96 96),Z7427⟩,⟨(R Z462 u42 42),(R Z2637 u52 52),(R (R (R Z4826 u76 76) u96 96) u100 100),(R Z462 u42 42)⟩,⟨(R u65 Z853 65),Z3385,(R (R (R Z5354 u90 90) u100 100) u107 107),(R u65 Z853 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z3784,(R (R Z5690 u100 100) u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨Z194,(R (R Z2081 u100 100) u112 112),(R (R Z4479 u100 100) u107 107),(R (R Z7630 u52 52) u116 116)⟩,⟨(R u109 Z632 109),Z2825,(R Z4889 u76 76),(R u109 Z632 109)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z3503,(R (R (R Z5431 u91 91) u96 96) u100 100),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u63 Z1566 63),Z3835,(R (R Z6837 u52 52) u116 116),(R u63 Z1566 63)⟩⟩,⟨⟨(R u71 Z319 71),(R u63 Z2409 63),(R Z4746 u76 76),(R (R Z7832 u52 52) u116 116)⟩,⟨(R Z702 u110 110),(R u57 Z2946 57),(R Z5037 u112 112),(R Z702 u110 110)⟩,⟨(R (R Z1101 u30 30) u54 54),Z3575,(R (R (R Z5512 u93 93) u96 96) u107 107),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1712,(R (R Z3986 u76 76) u90 90),Z6975,Z1712⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u102 Z1953 102),(R Z4199 u93 93),Z7273⟩,⟨(R u71 Z363 71),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z4804 u76 76) u91 91) u107 107),(R u71 Z363 71)⟩,⟨Z777,Z3326,(R (R (R Z5313 u90 90) u91 91) u93 93),Z777⟩,⟨(R Z1203 u20 20),Z3747,(R (R (R Z5621 u96 96) u107 107) u117 117),(R Z1203 u20 20)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z2007 71),(R (R Z4373 u93 93) u100 100),(R (R Z7459 u52 52) u116 116)⟩,⟨Z503,(R (R Z2664 u116 116) u123 123),(R (R (R Z4834 u76 76) u96 96) u117 117),Z503⟩,⟨Z873,Z3415,(R (R Z5385 u90 90) u107 107),Z873⟩,⟨(R Z1364 u28 28),Z3803,(R (R Z5799 u107 107) u112 112),(R Z1364 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u108 (R u106 Z2177 106) 108),(R Z4654 u112 112),Z7672⟩,⟨Z654,(R u63 Z2842 63),(R (R Z4952 u91 91) u93 93),Z654⟩,⟨(R (R u84 Z1019 84) u116 116),Z3531,(R (R Z5438 u91 91) u96 96),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z3866,Z6866,(R (R (R Z1603 u93 93) u96 96) u127 127)⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R Z4775 u76 76) u107 107),(R u71 Z324 71)⟩,⟨(R u7 Z710 7),(R (R (R (R u121 (R Z2964 u105 105) 121) u122 122) u123 123) u125 125),(R (R Z5209 u91 91) u96 96),(R u7 Z710 7)⟩,⟨Z1126,Z3593,(R (R (R Z5523 u93 93) u100 100) u107 107),Z1126⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z4001 u76 76) u100 100),(R (R Z7020 u52 52) u116 116),(R u106 (R u102 Z1756 102) 106)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u102 Z1960 102),Z4229,Z7313⟩,⟨(R u1 Z392 1),(R (R Z2608 u116 116) u122 122),(R (R (R Z4813 u76 76) u93 93) u96 96),(R u1 Z392 1)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z3341,(R (R (R Z5327 u90 90) u93 93) u96 96),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u84 Z1221 84),Z3762,(R Z5640 u96 96),(R u84 Z1221 84)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z2018 71),(R Z4403 u93 93),(R (R Z7486 u52 52) u116 116)⟩,⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z2744 u54 54) u61 61),(R (R (R Z4845 u76 76) u100 100) u117 117),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u84 Z903 84),Z3427,(R (R (R Z5399 u90 90) u112 112) u117 117),(R u84 Z903 84)⟩,⟨(R (R Z1471 u30 30) u61 61),Z3823,(R (R Z6746 u52 52) u116 116),(R (R Z1471 u30 30) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u109 Z2336 109),Z4675,(R (R Z7789 u52 52) u116 116)⟩,⟨Z679,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4966 u93 93) u96 96),Z679⟩,⟨(R Z1072 u117 117),Z3550,(R (R (R Z5450 u91 91) u100 100) u117 117),(R Z1072 u117 117)⟩,⟨(R u1 Z1663 1),Z3881,(R (R Z6883 u52 52) u116 116),(R u1 Z1663 1)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z2479 u44 44) u64 64),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u71 Z329 71)⟩,⟨(R u71 Z733 71),(R u57 Z3033 57),(R (R Z5222 u93 93) u96 96),(R u71 Z733 71)⟩,⟨(R u7 Z1139 7),Z3614,(R (R (R Z5528 u93 93) u100 100) u117 117),(R u7 Z1139 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z4023 u76 76) u112 112),Z7153,(R (R Z1815 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u102 Z1975 102) u110 110),(R (R Z4263 u90 90) u96 96),Z7370⟩,⟨(R u65 Z415 65),Z2626,(R (R Z4820 u76 76) u93 93),(R u65 Z415 65)⟩,⟨(R u65 Z845 65),Z3372,(R (R (R Z5343 u90 90) u96 96) u107 107),(R u65 Z845 65)⟩,⟨(R u57 Z1242 57),Z3778,(R (R (R Z5676 u100 100) u107 107) u117 117),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2047,(R Z4451 u96 96),(R (R Z7603 u52 52) u116 116)⟩,⟨Z551,(R u126 Z2813 126),(R (R Z4871 u76 76) u107 107),Z551⟩,⟨(R Z938 u20 20),Z3469,(R (R (R Z5424 u91 91) u93 93) u112 112),(R Z938 u20 20)⟩,⟨Z1554,Z3829,Z6786,Z1554⟩⟩,⟨⟨(R u102 Z293 102),(R u62 (R u46 Z2364 46) 62),(R (R Z4735 u76 76) u90 90),(R (R Z7810 u52 52) u116 116)⟩,⟨Z684,(R (R Z2926 u116 116) u128 128),(R (R Z4993 u100 100) u107 107),Z684⟩,⟨Z1077,Z3568,(R (R Z5476 u91 91) u107 107),Z1077⟩,⟨(R u65 Z1689 65),Z3885,Z6939,(R u65 Z1689 65)⟩⟩,⟨⟨(R u7 Z336 7),(R u57 Z2518 57),(R (R (R Z4792 u76 76) u90 90) u112 112),(R u7 Z336 7)⟩,⟨(R u71 Z745 71),(R u63 Z3231 63),(R Z5241 u96 96),(R u71 Z745 71)⟩,⟨(R u71 Z1158 71),Z3619,(R (R Z5554 u93 93) u107 107),(R u71 Z1158 71)⟩,⟨Z1822,(R Z4059 u90 90),Z7190,Z1822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1871,(R Z4107 u117 117),(R (R Z7263 u52 52) u116 116)⟩,⟨(R u7 Z342 7),(R u121 Z2548 121),(R (R (R Z4799 u76 76) u91 91) u93 93),(R u7 Z342 7)⟩,⟨Z771,Z3319,(R Z5280 u107 107),Z771⟩,⟨Z1191,Z3696,(R (R (R Z5618 u96 96) u107 107) u112 112),Z1191⟩⟩,⟨⟨(R u65 Z62 65),(R u7 Z1995 7),(R (R Z4343 u91 91) u112 112),Z7431⟩,⟨(R u106 Z473 106),(R (R Z2660 u116 116) u123 123),(R (R (R Z4829 u76 76) u96 96) u107 107),(R u106 Z473 106)⟩,⟨(R u65 Z854 65),Z3386,(R (R (R Z5356 u90 90) u100 100) u112 112),(R u65 Z854 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z3787,(R (R Z5796 u107 107) u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u57 Z2097 57),(R (R Z4485 u100 100) u112 112),Z7654⟩,⟨(R Z646 u93 93),(R u63 Z2827 63),(R (R Z4890 u76 76) u117 117),(R Z646 u93 93)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z3505,(R (R (R Z5434 u91 91) u96 96) u107 107),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u63 Z1571 63),Z3837,(R (R Z6854 u52 52) u116 116),(R u63 Z1571 63)⟩⟩,⟨⟨(R u71 Z320 71),(R u63 Z2418 63),(R (R Z4768 u76 76) u90 90),(R (R Z7852 u52 52) u116 116)⟩,⟨(R Z703 u110 110),(R u57 Z2947 57),(R (R Z5196 u90 90) u100 100),(R Z703 u110 110)⟩,⟨Z1110,Z3579,(R (R (R Z5514 u93 93) u96 96) u112 112),Z1110⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z3990 u76 76) u91 91),Z6979,(R (R Z1734 u38 38) u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u102 Z1954 102),(R Z4203 u96 96),(R (R Z7276 u52 52) u116 116)⟩,⟨(R u71 Z367 71),(R (R Z2584 u52 52) u58 58),(R (R (R Z4806 u76 76) u91 91) u112 112),(R u71 Z367 71)⟩,⟨Z780,Z3333,(R (R (R Z5314 u90 90) u91 91) u96 96),Z780⟩,⟨(R Z1205 u20 20),Z3754,(R (R Z5622 u96 96) u107 107),(R Z1205 u20 20)⟩⟩,⟨⟨Z88,(R u71 Z2010 71),(R (R Z4375 u93 93) u100 100),(R (R Z7466 u52 52) u116 116)⟩,⟨Z512,(R (R Z2740 u54 54) u61 61),(R (R (R Z4842 u76 76) u100 100) u112 112),Z512⟩,⟨Z882,Z3417,(R (R (R Z5386 u90 90) u107 107) u117 117),Z882⟩,⟨(R Z1365 u28 28),Z3805,(R Z5802 u107 107),(R Z1365 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z4655 u112 112),Z7699⟩,⟨Z663,(R u63 Z2843 63),(R (R Z4953 u91 91) u96 96),Z663⟩,⟨Z1023,Z3534,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1023⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3868,(R (R Z6867 u52 52) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R u46 Z2458 46),(R Z4778 u76 76),(R u71 Z326 71)⟩,⟨(R u7 Z714 7),(R u63 (R u57 Z3029 57) 63),(R (R Z5210 u91 91) u100 100),(R u7 Z714 7)⟩,⟨Z1127,Z3594,(R (R (R Z5525 u93 93) u100 100) u112 112),Z1127⟩,⟨Z1773,(R (R Z4003 u76 76) u100 100),(R (R Z7051 u52 52) u116 116),Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u102 Z1963 102),Z4235,Z7325⟩,⟨(R u1 Z396 1),(R Z2611 u122 122),(R (R (R Z4814 u76 76) u93 93) u100 100),(R u1 Z396 1)⟩,⟨(R u1 Z814 1),Z3351,(R (R (R Z5328 u90 90) u93 93) u100 100),(R u1 Z814 1)⟩,⟨(R u84 Z1227 84),Z3763,(R (R (R Z5673 u100 100) u107 107) u112 112),(R u84 Z1227 84)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z2021 71),(R Z4411 u93 93),Z7494⟩,⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z2745 u61 61),(R (R Z4846 u76 76) u100 100),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z917,Z3443,(R (R Z5400 u90 90) u112 112),Z917⟩,⟨(R (R Z1472 u30 30) u61 61),Z3826,Z6757,(R (R Z1472 u30 30) u61 61)⟩⟩,⟨⟨(R Z269 u38 38),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z4695 u117 117),(R (R Z7794 u52 52) u116 116)⟩,⟨Z680,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4967 u93 93) u100 100),Z680⟩,⟨(R (R Z1074 u93 93) u117 117),Z3563,(R (R Z5451 u91 91) u100 100),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u1 Z1666 1),Z3882,Z6902,(R u1 Z1666 1)⟩⟩,⟨⟨(R u71 Z330 71),Z2507,(R (R (R Z4786 u76 76) u90 90) u96 96),(R u71 Z330 71)⟩,⟨(R u71 Z736 71),(R u57 Z3034 57),(R (R Z5223 u93 93) u100 100),(R u71 Z736 71)⟩,⟨(R u7 Z1141 7),Z3615,(R (R Z5529 u93 93) u100 100),(R u7 Z1141 7)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z4030 u76 76),(R (R Z7156 u52 52) u116 116),(R (R Z1816 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u102 Z1976 102) u110 110),(R (R Z4279 u90 90) u107 107),Z7377⟩,⟨(R u65 Z424 65),Z2632,(R (R Z4821 u76 76) u93 93),(R u65 Z424 65)⟩,⟨(R u65 Z847 65),Z3373,(R (R (R Z5345 u90 90) u96 96) u112 112),(R u65 Z847 65)⟩,⟨(R u57 Z1248 57),Z3780,(R (R Z5677 u100 100) u107 107),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2052 u38 38),(R (R Z4455 u96 96) u117 117),Z7612⟩,⟨Z557,(R u126 (R u102 Z2815 102) 126),(R (R (R Z4872 u76 76) u107 107) u117 117),Z557⟩,⟨(R Z940 u20 20),Z3471,(R (R Z5425 u91 91) u93 93),(R Z940 u20 20)⟩,⟨(R u63 Z1557 63),Z3830,(R (R Z6791 u52 52) u116 116),(R u63 Z1557 63)⟩⟩,⟨⟨Z294,(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),(R (R Z4737 u76 76) u93 93),(R (R Z7821 u52 52) u116 116)⟩,⟨Z686,(R (R Z2929 u116 116) u128 128),(R (R Z4995 u100 100) u112 112),Z686⟩,⟨Z1079,Z3570,(R (R Z5495 u91 91) u117 117),Z1079⟩,⟨(R u65 Z1698 65),Z3886,Z6943,(R u65 Z1698 65)⟩⟩,⟨⟨(R u7 Z337 7),(R u121 Z2535 121),(R (R Z4793 u76 76) u90 90),(R u7 Z337 7)⟩,⟨(R u71 Z746 71),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5249 u100 100) u107 107),(R u71 Z746 71)⟩,⟨(R u71 Z1167 71),Z3620,(R (R Z5573 u93 93) u117 117),(R u71 Z1167 71)⟩,⟨Z1825,(R Z4067 u93 93),Z7191,Z1825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u102 Z1902 102) 109),Z4111,Z7265⟩,⟨(R u7 Z344 7),Z2560,(R (R (R Z4800 u76 76) u91 91) u96 96),(R u7 Z344 7)⟩,⟨Z774,Z3321,(R (R Z5281 u107 107) u117 117),Z774⟩,⟨Z1196,Z3697,(R (R Z5619 u96 96) u107 107),Z1196⟩⟩,⟨⟨(R u65 Z63 65),(R u7 Z1996 7),(R Z4347 u91 91),Z7437⟩,⟨(R u106 Z484 106),(R (R Z2661 u116 116) u123 123),(R (R (R Z4831 u76 76) u96 96) u112 112),(R u106 Z484 106)⟩,⟨(R u65 Z856 65),Z3388,(R (R Z5360 u90 90) u100 100),(R u65 Z856 65)⟩,⟨Z1358,Z3789,(R (R Z5797 u107 107) u112 112),Z1358⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u57 Z2099 57),(R (R Z4486 u100 100) u112 112),Z7657⟩,⟨Z652,(R u63 Z2830 63),(R (R Z4898 u76 76) u117 117),Z652⟩,⟨(R u92 (R u84 Z1010 84) 92),Z3506,(R (R (R Z5436 u91 91) u96 96) u112 112),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),Z3854,(R (R Z6861 u52 52) u116 116),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R u63 Z2420 63),(R (R Z4770 u76 76) u93 93),(R u71 Z321 71)⟩,⟨(R Z704 u110 110),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5201 u90 90) u112 112),(R Z704 u110 110)⟩,⟨Z1119,Z3589,(R (R Z5515 u93 93) u96 96),Z1119⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z3995 u76 76) u93 93),Z7003,(R u106 (R u102 Z1743 102) 106)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u102 Z1956 102),(R Z4205 u100 100),(R (R Z7285 u52 52) u116 116)⟩,⟨(R u71 Z368 71),(R (R Z2585 u54 54) u58 58),(R (R Z4807 u76 76) u91 91),(R u71 Z368 71)⟩,⟨(R (R (R Z807 u76 76) u96 96) u112 112),Z3335,(R (R (R Z5315 u90 90) u91 91) u100 100),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u84 Z1209 84),Z3758,(R (R Z5633 u96 96) u112 112),(R u84 Z1209 84)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z2012 71),(R (R Z4387 u93 93) u107 107),(R (R Z7472 u52 52) u116 116)⟩,⟨Z515,(R (R Z2741 u54 54) u61 61),(R (R Z4843 u76 76) u100 100),Z515⟩,⟨Z884,Z3424,(R (R Z5397 u90 90) u112 112),Z884⟩,⟨(R (R Z1469 u30 30) u61 61),Z3806,(R (R Z5811 u107 107) u117 117),(R (R Z1469 u30 30) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2202,(R (R Z4659 u112 112) u117 117),(R (R Z7703 u52 52) u116 116)⟩,⟨(R u46 Z665 46),(R (R Z2875 u117 117) u127 127),(R (R Z4954 u91 91) u100 100),(R u46 Z665 46)⟩,⟨Z1032,Z3545,(R (R (R Z5447 u91 91) u100 100) u112 112),Z1032⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3875,(R (R Z6876 u52 52) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z2463,(R Z4779 u76 76),(R u71 Z327 71)⟩,⟨(R u7 Z723 7),(R u63 (R u57 Z3030 57) 63),(R (R Z5213 u91 91) u107 107),(R u7 Z723 7)⟩,⟨Z1128,Z3596,(R (R Z5526 u93 93) u100 100),Z1128⟩,⟨Z1791,(R (R Z4014 u76 76) u107 107),(R (R Z7080 u52 52) u116 116),Z1791⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u102 Z1971 102) u110 110),(R (R Z4255 u90 90) u91 91),Z7336⟩,⟨(R u1 Z402 1),(R (R Z2612 u116 116) u122 122),(R (R (R Z4817 u76 76) u93 93) u107 107),(R u1 Z402 1)⟩,⟨(R u1 Z823 1),Z3352,(R (R (R Z5336 u90 90) u93 93) u117 117),(R u1 Z823 1)⟩,⟨(R Z1232 u96 96),Z3775,(R (R Z5674 u100 100) u107 107),(R Z1232 u96 96)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2030,(R (R Z4435 u96 96) u107 107),(R (R Z7537 u52 52) u116 116)⟩,⟨Z547,(R u126 Z2809 126),(R (R (R Z4869 u76 76) u107 107) u112 112),Z547⟩,⟨Z932,Z3446,(R (R (R Z5419 u91 91) u93 93) u100 100),Z932⟩,⟨(R u126 Z1546 126),Z3827,(R (R Z6762 u52 52) u116 116),(R u126 Z1546 126)⟩⟩,⟨⟨(R Z270 u38 38),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z4699,(R (R Z7796 u52 52) u116 116)⟩,⟨Z681,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4982 u96 96) u107 107),Z681⟩,⟨(R (R Z1075 u93 93) u117 117),Z3564,(R (R (R Z5474 u91 91) u107 107) u112 112),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u1 Z1668 1),Z3883,(R (R Z6915 u52 52) u116 116),(R u1 Z1668 1)⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z2509 57),(R (R (R Z4787 u76 76) u90 90) u100 100),(R u71 Z331 71)⟩,⟨(R u71 Z740 71),(R u126 Z3208 126),(R (R Z5235 u96 96) u100 100),(R u71 Z740 71)⟩,⟨(R u7 Z1145 7),Z3616,(R (R (R Z5552 u93 93) u107 107) u112 112),(R u7 Z1145 7)⟩,⟨(R Z1817 u107 107),(R (R Z4035 u76 76) u117 117),(R (R Z7165 u52 52) u116 116),(R Z1817 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u7 Z1984 7),(R Z4295 u90 90),(R (R Z7381 u52 52) u116 116)⟩,⟨Z440,(R Z2634 u52 52),(R (R (R Z4822 u76 76) u93 93) u117 117),Z440⟩,⟨(R u65 Z849 65),Z3375,(R (R Z5347 u90 90) u96 96),(R u65 Z849 65)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),Z3782,(R (R Z5687 u100 100) u112 112),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩⟩,⟨⟨(R Z162 u20 20),(R u102 Z2059 102),(R (R Z4477 u100 100) u107 107),(R (R Z7616 u52 52) u116 116)⟩,⟨Z599,(R u126 Z2816 126),(R (R Z4873 u76 76) u107 107),Z599⟩,⟨(R u84 Z947 84),Z3472,(R (R Z5426 u91 91) u93 93),(R u84 Z947 84)⟩,⟨Z1559,Z3832,(R (R Z6804 u52 52) u116 116),Z1559⟩⟩,⟨⟨(R u7 Z317 7),Z2401,(R (R Z4739 u76 76) u100 100),(R (R Z7825 u52 52) u116 116)⟩,⟨Z695,(R (R Z2930 u116 116) u128 128),(R (R Z5022 u107 107) u112 112),Z695⟩,⟨Z1088,Z3572,(R (R Z5503 u91 91) u117 117),Z1088⟩,⟨(R u65 Z1701 65),Z3955,Z6959,(R u65 Z1701 65)⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z2541 121),(R (R Z4794 u76 76) u90 90),(R u7 Z339 7)⟩,⟨(R u71 Z749 71),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5251 u100 100) u112 112),(R u71 Z749 71)⟩,⟨(R u71 Z1171 71),Z3632,(R (R (R Z5589 u96 96) u100 100) u107 107),(R u71 Z1171 71)⟩,⟨Z1831,(R Z4071 u96 96),(R (R Z7200 u52 52) u116 116),Z1831⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11298 ok11298)
