import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s36850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 130856380727406) (lf 57349)) (node (lf 53328528793625) (lf 9150422813661565763608) (lf 53328528793625) (lf 53328528793625)) (node (lf 6644359235) (lf 9371954898024021098554) (lf 6644359235) (lf 6644359235)) (node (lf 17114718415) (lf 5903624713299868942348) (lf 17114718415) (lf 17114718415))) (node (node (lf 84122371432581) (lf 981879282806915083) (lf 84122371432581) (lf 84122371432581)) (node (lf 7046832165) (lf 864785692092792876) (lf 7046832165) (lf 7046832165)) (node (lf 120960038027460) (lf 1144040757645852744) (lf 120960038027460) (lf 120960038027460)) (node (lf 1153058410315186360) (lf 7305586274501646270484) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11879456905) (lf 1035930177937129530) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 1035933474257109044) (lf 16040583343) (lf 16040583343)) (node (lf 12765696389844703002698) (lf 765696606900404250) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3244303) (lf 828755800259641370) (lf 3244303) (lf 3244303))) (node (node (lf 119309428007049) (lf 139647037456470) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548475) (lf 136347495497782) (lf 1548475) (lf 1548475)) (node (lf 6913024067) (lf 7453178234893030866952) (lf 6913024067) (lf 6913024067)) (node (lf 3195205) (lf 855785095410728998) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597573) (lf 3408255) (lf 1044957173837004894) (lf 1597573)) (node (lf 15100813465) (lf 9150503878454858579992) (lf 15100813465) (lf 15100813465)) (node (lf 47833655337027) (lf 9150503900445091135552) (lf 47833655337027) (lf 47833655337027)) (node (lf 974947) (lf 7453160222693544607756) (lf 974947) (lf 974947))) (node (node (lf 9887652990688889487364) (lf 9060384820) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 8265060173910305767468) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 9371954907919625748556) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529086) (lf 855785094202769428) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12013756563) (lf 1035933474257109003) (lf 12013756563) (lf 12013756563)) (node (lf 864788446912544912) (lf 1117004865827602484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1810651) (lf 122058139721822) (lf 1810651) (lf 1810651)) (node (lf 3293467) (lf 7305649331493499338784) (lf 3293467) (lf 3293467))) (node (node (lf 14698111123) (lf 1144037459110920203) (lf 14698111123) (lf 14698111123)) (node (lf 96114251522628260181950494) (lf 123151745466422) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 65427854647335) (lf 6494001586253917896712) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342673) (lf 1044953871946678310) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 83571943850008) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 9372062965723380514840) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 9371927879724791709760) (lf 57729259987013) (lf 57729259987013)) (node (lf 958517) (lf 7305676342096147333132) (lf 958517) (lf 958517))) (node (node (lf 647215) (lf 105562176487478) (lf 647215) (lf 647215)) (node (lf 103915728511147) (lf 8486511174787770613804) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396644405983100600336) (lf 1035947767908483158) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 17249067233) (lf 828750302432985110) (lf 17249067233) (lf 17249067233))) (node (node (lf 47832447049751) (lf 139647037456456) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633159703) (lf 1144034160575987764) (lf 65424633159703) (lf 65424633159703)) (node (lf 105785658228184424664121374) (lf 5534689829625983565832) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391789) (lf 7305793446681575456800) (lf 3391789) (lf 3391789))) (node (node (lf 12684894349) (lf 9150359763266782461976) (lf 12684894349) (lf 12684894349)) (node (lf 175926223028272) (lf 864793388674187322) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365720617126) (lf 7231916385199915925512) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162463) (lf 999900284157935664) (lf 3162463) (lf 3162463)))) (node (node (node (lf 13221798021) (lf 1008889885857349643) (lf 13221798021) (lf 13221798021)) (node (lf 6912663591) (lf 94563771793452) (lf 6912663591) (lf 6912663591)) (node (lf 13758980291) (lf 126450682986568) (lf 13758980291) (lf 13758980291)) (node (lf 2039929) (lf 8191210129628363997196) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 136348502523958) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 139646432886836) (lf 7449485359) (lf 7449485359)) (node (lf 47834326425623) (lf 9372063008604333998182) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 1044936278686892054) (lf 3514795) (lf 3514795))) (node (node (lf 88520954929301) (lf 126452897726548) (lf 88520954929301) (lf 88520954929301)) (node (lf 11585104749883086422042) (lf 1144016568389681206) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 5903633718300100444168) (lf 1843297) (lf 1843297)) (node (lf 3440955) (lf 972874287541518372) (lf 3440955) (lf 3440955))) (node (node (lf 4228112411) (lf 83567715991576) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 8265060181606887161914) (lf 106115288670369) (lf 106115288670369)) (node (lf 15973564586) (lf 7305793433487435923464) (lf 15973564586) (lf 15973564586)) (node (lf 3285391) (lf 1044939579503476798) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548871) (lf 3539321) (lf 972886383914434622) (lf 548871)) (node (lf 53330676293649) (lf 8043645190834743672856) (lf 53330676293649) (lf 53330676293649)) (node (lf 13624729795) (lf 918839882200711232) (lf 13624729795) (lf 13624729795)) (node (lf 1144045712428351662) (lf 6493920523659648335884) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 83572078723204) (lf 1116987274648551468) (lf 83572078723204) (lf 83572078723204)) (node (lf 1333122667527847972) (lf 8486367059599694495788) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 120960037978252) (lf 1035940071327039564) (lf 120960037978252) (lf 120960037978252)) (node (lf 1040507) (lf 828750302298767380) (lf 1040507) (lf 1040507))) (node (node (lf 1543675923) (lf 1144016568994218042) (lf 1543675923) (lf 1543675923)) (node (lf 401455) (lf 5637734452) (lf 401455) (lf 401455)) (node (lf 104576584825607806998102042) (lf 101166210834470) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195157) (lf 7453250302382673575962) (lf 3195157) (lf 3195157))) (node (node (lf 7969822186296669536392) (lf 1035947770123173978) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564735) (lf 981896874993221686) (lf 1564735) (lf 1564735)) (node (lf 1900740) (lf 6493974564656153624584) (lf 1900740) (lf 1900740)) (node (lf 3227975) (lf 118759605190694) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 3539327) (lf 1597575) (lf 1597575)) (node (lf 106113677861009) (lf 981868287690981400) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630687883331) (lf 1008911876090396736) (lf 56630687883331) (lf 56630687883331)) (node (lf 1007699) (lf 7010456379322219577356) (lf 1007699) (lf 1007699))) (node (node (lf 11611021453) (lf 119855827861556) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 981879282807242796) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 119852807929940) (lf 16040714439) (lf 16040714439)) (node (lf 141304358887615) (lf 1044936278552674324) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801122323) (lf 112159246352456) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691421747) (lf 123151745450036) (lf 3691421747) (lf 3691421747)) (node (lf 1826911) (lf 122060287205470) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 8560036935707285307424) (lf 3244321) (lf 3244321))) (node (node (lf 8043618172539877081226) (lf 1117019160754192486) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117039) (lf 1008926169741606966) (lf 140200686117039) (lf 140200686117039)) (node (lf 135805726957799) (lf 7305658325498614562824) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490133) (lf 8781695105466144456742) (lf 3490133) (lf 3490133)))) (node (node (node (lf 2483200005) (lf 864774700399067160) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 918828887084269612) (lf 12013854883) (lf 12013854883)) (node (lf 57729259986953) (lf 9150620994035402981440) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147479) (lf 828759097855049740) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302673) (lf 112155286749195) (lf 1302673) (lf 1302673)) (node (lf 103915460059277) (lf 9371981911925203976236) (lf 103915460059277) (lf 103915460059277)) (node (lf 5704933443) (lf 1117019159478976598) (lf 5704933443) (lf 5704933443)) (node (lf 17248821441) (lf 972867689532129302) (lf 17248821441) (lf 17248821441))) (node (node (lf 84023517546408279781031942) (lf 112155958018059) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184537) (lf 1117019159478976564) (lf 136902151184537) (lf 136902151184537)) (node (lf 140202833862875) (lf 6124985639985762959368) (lf 140202833862875) (lf 140202833862875)) (node (lf 3375413) (lf 999917875270238240) (lf 3375413) (lf 3375413))) (node (node (lf 846764701211852940) (lf 864774695634239512) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 106115691421881) (lf 8486367067296275890234) (lf 106115691421881) (lf 106115691421881)) (node (lf 860263) (lf 8560081958509419560968) (lf 860263) (lf 860263)) (node (lf 3342687) (lf 8560145030894435418160) (lf 3342687) (lf 3342687)))) (node (node (node (lf 319495) (lf 1116976279800709144) (lf 319495) (lf 319495)) (node (lf 95668720124038) (lf 1116987273641377836) (lf 95668720124038) (lf 95668720124038)) (node (lf 14698504387) (lf 123151745466440) (lf 14698504387) (lf 14698504387)) (node (lf 206716307144808) (lf 8191246158425383026700) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 3288473613) (lf 864793387331960843) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 102260219002932) (lf 4228243495) (lf 4228243495)) (node (lf 12618104422856248672326) (lf 675614719150833672) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211529) (lf 972885281718435862) (lf 3211529) (lf 3211529))) (node (node (lf 119307817394327) (lf 136348770959444) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916399583387) (lf 105558888153142) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025212065) (lf 6493929528659879837704) (lf 123710025212065) (lf 123710025212065)) (node (lf 3162431) (lf 118759605174308) (lf 3162431) (lf 3162431))) (node (node (lf 6375858207) (lf 1008889885857595416) (lf 6375858207) (lf 6375858207)) (node (lf 7121298999747529801888) (lf 1008908577555513402) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 892973) (lf 8191246156226359771144) (lf 892973) (lf 892973)) (node (lf 3408241) (lf 118760410644548) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286739) (lf 3391869) (lf 972886384317087812) (lf 286739)) (node (lf 87046201075363972919787536) (lf 981868287690866712) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1613893) (lf 1008911876090298432) (lf 1613893) (lf 1613893)) (node (lf 909417) (lf 7305577262904345001996) (lf 909417) (lf 909417))) (node (node (lf 221195) (lf 3624304651) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 94563771940908) (lf 1400875) (lf 1400875)) (node (lf 778319) (lf 1035940071327055948) (lf 778319) (lf 778319)) (node (lf 208915397509228) (lf 7305649324896429572116) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 5570224147) (lf 918839882200645643) (lf 5570224147) (lf 5570224147)) (node (lf 35737416605713) (lf 126450682888244) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245001371) (lf 101166881923120) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 7453277323980437848090) (lf 3227927) (lf 3227927))) (node (node (lf 10404224882845061103626) (lf 1144034161180262490) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356211759) (lf 1144026463994478646) (lf 35738356211759) (lf 35738356211759)) (node (lf 15570862244) (lf 972865489569316872) (lf 15570862244) (lf 15570862244)) (node (lf 3162443) (lf 972881984257245222) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 102263641554955) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624741008) (lf 8265123213309972791320) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217821735768226848774) (lf 981890277923536960) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 6493974566855176880140) (lf 679987) (lf 679987))) (node (node (lf 13758472325) (lf 126450682724363) (lf 13758472325) (lf 13758472325)) (node (lf 26941055082509) (lf 1144008871808499756) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510190665) (lf 1117012562409111636) (lf 6510190665) (lf 6510190665)) (node (lf 140204310257855) (lf 8191246162823429537812) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10182981044251920580612) (lf 119852807815175) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550824083) (lf 119852807929908) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701911) (lf 6051162634893771505672) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 8781442900588476366880) (lf 3260711) (lf 3260711))) (node (node (lf 14832378011) (lf 774702702281457688) (lf 14832378011) (lf 14832378011)) (node (lf 864796144299262110) (lf 1035951066443415606) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805324288167) (lf 8560036922513145774088) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424599) (lf 1044936280029069354) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 918817891967762443) (lf 10000343173) (lf 10000343173)) (node (lf 3557138469) (lf 1035922479140732972) (lf 3557138469) (lf 3557138469)) (node (lf 7047028745) (lf 112155958018120) (lf 7047028745) (lf 7047028745)) (node (lf 8523800631) (lf 8560081960708442816524) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433739) (lf 9060401206) (lf 1433739) (lf 1433739)) (node (lf 846773498580123812) (lf 4832280628) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 8191102048734865047574) (lf 3227907) (lf 3227907))) (node (node (lf 86871620378758) (lf 1035940071326973963) (lf 86871620378758) (lf 86871620378758)) (node (lf 16644513944) (lf 102259413696566) (lf 16644513944) (lf 16644513944)) (node (lf 140202699612367) (lf 7231790284410349322248) (lf 140202699612367) (lf 140202699612367)) (node (lf 3506485) (lf 6494001601647080685604) (lf 3506485) (lf 3506485))) (node (node (lf 990895282450497676) (lf 83568655499288) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115691389089) (lf 102260353335354) (lf 106115691389089) (lf 106115691389089)) (node (lf 991337) (lf 909828288926007304) (lf 991337) (lf 991337)) (node (lf 3490145) (lf 8560181059691454447664) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 837764092583575563) (lf 1368199) (lf 1368199)) (node (lf 1035923583015338118) (lf 7527109346167288709164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5167996941) (lf 1008926169741606984) (lf 5167996941) (lf 5167996941)) (node (lf 136905775456473) (lf 8781559983183671934988) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 139273) (lf 918836583665713163) (lf 139273) (lf 139273)) (node (lf 11879702695) (lf 1116994970222805044) (lf 11879702695) (lf 11879702695)) (node (lf 16644833497) (lf 891787501265010696) (lf 16644833497) (lf 16644833497)) (node (lf 3178765) (lf 8560181045397803286550) (lf 3178765) (lf 3178765))) (node (node (lf 101715631349909) (lf 119852807929867) (lf 101715631349909) (lf 101715631349909)) (node (lf 102816351084699) (lf 1116998268757737526) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890961569) (lf 7453160220494521352200) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 972886382169604132) (lf 3350935) (lf 3350935))) (node (node (lf 14966595743) (lf 7084387477402337886232) (lf 14966595743) (lf 14966595743)) (node (lf 9445602264933327044768) (lf 1008908577555529786) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449927759) (lf 8560199052099731406856) (lf 7449927759) (lf 7449927759)) (node (lf 3359091) (lf 909835988728627270) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1044953874094161990) (lf 1106053)) (node (lf 106113677910169) (lf 1143997876692123672) (lf 106113677910169) (lf 106113677910169)) (node (lf 13758931139) (lf 918839882737614912) (lf 13758931139) (lf 13758931139)) (node (lf 860209) (lf 8559955859918876213260) (lf 860209) (lf 860209))) (node (node (lf 1269899) (lf 105557411659787) (lf 1269899) (lf 1269899)) (node (lf 10994520702000933650442) (lf 1116987273641525292) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7449731147) (lf 9150566957436944203852) (lf 7449731147) (lf 7449731147)) (node (lf 17181671612) (lf 972868788909555732) (lf 17181671612) (lf 17181671612))) (node (node (lf 14161191059) (lf 105558888153099) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 112155958018100) (lf 106114751766673) (lf 106114751766673)) (node (lf 999920078253801626) (lf 1044931878425788464) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162395) (lf 8191210137324945391642) (lf 3162395) (lf 3162395))) (node (node (lf 10671579283) (lf 1117015860944044039) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148527) (lf 126450682986550) (lf 34638576148527) (lf 34638576148527)) (node (lf 57731273252903) (lf 6493992579054663139336) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178833) (lf 972886382303821862) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 126452897726475) (lf 1089541) (lf 1089541)) (node (lf 2886000675) (lf 8486511163792654336024) (lf 2886000675) (lf 2886000675)) (node (lf 126457193447558) (lf 1144019866924793920) (lf 126457193447558) (lf 126457193447558)) (node (lf 1728691) (lf 7453232280287582666764) (lf 1728691) (lf 1728691))) (node (node (lf 90119) (lf 139646432870411) (lf 90119) (lf 90119)) (node (lf 11068532859376786292748) (lf 8265123224305089069100) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 794697) (lf 1144037459110920276) (lf 794697) (lf 794697)) (node (lf 1153061708849987774) (lf 828747003898052630) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1237015) (lf 123151745351691) (lf 1237015) (lf 1237015)) (node (lf 11363716796102272647188) (lf 139646433148980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909938767) (lf 7231754255613330292744) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162411) (lf 118759605141536) (lf 3162411) (lf 3162411))) (node (node (lf 14832328845) (lf 774702703623634968) (lf 14832328845) (lf 14832328845)) (node (lf 1144019871287591070) (lf 1144040757645852726) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1108016365787996358) (lf 7305676339897124077576) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3440987) (lf 855785096081817648) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11074117765) (lf 981868287690473479) (lf 11074117765) (lf 11074117765)) (node (lf 94569074278532) (lf 864785690750533676) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175202411205714526218) (lf 1117004865827602504) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114800375) (lf 909828289194442764) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695879) (lf 123154362794038) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 119852807667764) (lf 1433647) (lf 1433647)) (node (lf 12544308434414017740820) (lf 9372063002007264231514) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326211) (lf 882806692101259286) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 9060401236) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 981886979388424246) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479582) (lf 8191020976244990836744) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3424567) (lf 8560036937906308562980) (lf 3424567) (lf 3424567))) (node (node (lf 2214846487) (lf 1116976278525083672) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744801) (lf 1116994970222919738) (lf 141300197744801) (lf 141300197744801)) (node (lf 16644907238) (lf 1071957875511640072) (lf 16644907238) (lf 16644907238)) (node (lf 3309923) (lf 882809992917844030) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1677860873) (lf 94567060373548) (lf 1677860873) (lf 1677860873)) (node (lf 3288653833) (lf 9150422824656682041388) (lf 3288653833) (lf 3288653833)) (node (lf 121509793849541) (lf 1035951066443415624) (lf 121509793849541) (lf 121509793849541)) (node (lf 141303956185273) (lf 8781650055176219508748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731940489) (lf 102263641784378) (lf 9731940489) (lf 9731940489)) (node (lf 12819226795) (lf 105558753935412) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007576) (lf 909808496441638932) (lf 136354476007576) (lf 136354476007576)) (node (lf 3293453) (lf 7453223280784909303834) (lf 3293453) (lf 3293453))) (node (node (lf 119309428007061) (lf 126450683002891) (lf 119309428007061) (lf 119309428007061)) (node (lf 846779546229620890) (lf 5771952182) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9445746397716005191840) (lf 5903651732698609958920) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473729) (lf 828759099599880230) (lf 3473729) (lf 3473729))) (node (node (lf 12819095703) (lf 837753099346460696) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 9150566947541339553850) (lf 5033730115) (lf 5033730115)) (node (lf 13503584176538181550126) (lf 8560289124092278980616) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539315) (lf 1071965575314260038) (lf 3539315) (lf 3539315)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 1044957171689521246) (lf 90117)) (node (lf 53330676293663) (lf 9371783742546483036184) (lf 53330676293663) (lf 53330676293663)) (node (lf 13356277955) (lf 9150620990736868098106) (lf 13356277955) (lf 13356277955)) (node (lf 17114718383) (lf 6051198665889813790732) (lf 17114718383) (lf 17114718383))) (node (node (lf 684626317392527492) (lf 1008900883591462956) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046733833) (lf 864785692227010604) (lf 7046733833) (lf 7046733833)) (node (lf 112713499443340) (lf 1144050653250650184) (lf 112713499443340) (lf 112713499443340)) (node (lf 1153058410315055288) (lf 972859992816402452) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 11879587985) (lf 1035930175722176523) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1116998268757737524) (lf 1450033) (lf 1450033)) (node (lf 12765696389844703002650) (lf 101165808181280) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260687) (lf 7010528444612839030810) (lf 3260687) (lf 3260687))) (node (node (lf 6789122479188201341064) (lf 139646433148939) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559213) (lf 139646433034294) (lf 12953559213) (lf 12953559213)) (node (lf 6913024035) (lf 972862191034384392) (lf 6913024035) (lf 6913024035)) (node (lf 3227973) (lf 882806693175001126) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1138823) (lf 3441023) (lf 1071984269159415912) (lf 1138823)) (node (lf 12953329809) (lf 9371864807339775852568) (lf 12953329809) (lf 12953329809)) (node (lf 47834058006599) (lf 9371864829330008408128) (lf 47834058006599) (lf 47834058006599)) (node (lf 974931) (lf 8191029985643268849676) (lf 974931) (lf 974931))) (node (node (lf 9887797105876965343236) (lf 5637570571) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550791339) (lf 8486421102795223040044) (lf 12550791339) (lf 12550791339)) (node (lf 14966972619) (lf 9150621000632472748108) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902398014) (lf 882806691967041556) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14161240211) (lf 1116998269764829248) (lf 14161240211) (lf 14161240211)) (node (lf 105564995960976) (lf 1144026463994478644) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101305037) (lf 118760007491646) (lf 15101305037) (lf 15101305037)) (node (lf 3326235) (lf 828753601639006240) (lf 3326235) (lf 3326235))) (node (node (lf 14698373275) (lf 1144037459983581280) (lf 14698373275) (lf 14698373275)) (node (lf 106115691405487) (lf 126450683002934) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214782563847118798918) (lf 828753600028393480) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375445) (lf 1071975469710950438) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 837753097467133959) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 94561624293420) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 8486511185782886891584) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023543) (lf 7453250294686092181516) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 105557411676171) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 9150593961442522431532) (lf 97318390292621) (lf 97318390292621)) (node (lf 1728595) (lf 1144034160575987798) (lf 1728595) (lf 1728595)) (node (lf 17249067201) (lf 972865490508840982) (lf 17249067201) (lf 17249067201))) (node (node (lf 84022336846697872777953286) (lf 139646433034251) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578662) (lf 1035951066443415604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658228184424395685918) (lf 5682263782215928414216) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3440941) (lf 972886381901168672) (lf 3440941) (lf 3440941))) (node (node (lf 14832377997) (lf 9371720692151699734552) (lf 14832377997) (lf 14832377997)) (node (lf 175926223028256) (lf 864793388808405050) (lf 175926223028256) (lf 175926223028256)) (node (lf 1908841) (lf 7305703361494888349704) (lf 1908841) (lf 1908841)) (node (lf 3244383) (lf 1044936280431722544) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1105927) (lf 1035911486239457304) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 981879282806997036) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698520779) (lf 136347495596104) (lf 14698520779) (lf 14698520779)) (node (lf 1693419988264583272) (lf 8191237151226128269324) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1187857) (lf 136347495350283) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 864793387331960884) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 666607519493423112) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 972881983183503382) (lf 3547567) (lf 3547567))) (node (node (lf 101715094462613) (lf 126450682986507) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124557991190806554) (lf 105557948629046) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510338081) (lf 6051207670890045292552) (lf 6510338081) (lf 6510338081)) (node (lf 3473723) (lf 8560081973902582349860) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 918817891968008216) (lf 6375596059) (lf 6375596059)) (node (lf 141300197695665) (lf 8486421110491804434490) (lf 141300197695665) (lf 141300197695665)) (node (lf 1654954) (lf 972885280778911752) (lf 1654954) (lf 1654954)) (node (lf 3309935) (lf 1071961177267748926) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 8560181067388035842110) (lf 155659)) (node (lf 10625612834976808763408) (lf 9150449835259330035736) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14161600707) (lf 105558754000960) (lf 14161600707) (lf 14161600707)) (node (lf 7449976937) (lf 828743704692031500) (lf 7449976937) (lf 7449976937))) (node (node (lf 83572548509830) (lf 1116987273641295883) (lf 83572548509830) (lf 83572548509830)) (node (lf 1333122666856742920) (lf 9150449846254446313516) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1695823) (lf 1117004865827668044) (lf 1695823) (lf 1695823)) (node (lf 1007707) (lf 972865490374623252) (lf 1007707) (lf 1007707))) (node (node (lf 1812111379) (lf 1144016568389681163) (lf 1812111379) (lf 1812111379)) (node (lf 4362477615) (lf 5771952180) (lf 4362477615) (lf 4362477615)) (node (lf 122610379350219) (lf 118758396878886) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227925) (lf 972870988335497242) (lf 3227925) (lf 3227925))) (node (node (lf 7969822190145161576584) (lf 1035947767908483083) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35738356244535) (lf 1008918473160097846) (lf 35738356244535) (lf 35738356244535)) (node (lf 1900708) (lf 828750301493461000) (lf 1900708) (lf 1900708)) (node (lf 3260743) (lf 999900283486847014) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 83571943604235) (lf 1204363) (lf 1204363)) (node (lf 123705863905425) (lf 1008889885857857560) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630687948871) (lf 1035933474257272896) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007667) (lf 7453178237092054122508) (lf 1007667) (lf 1007667))) (node (node (lf 13758505101) (lf 119852807651339) (lf 13758505101) (lf 13758505101)) (node (lf 26941055131685) (lf 1008900880974118956) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 136347495612500) (lf 16040845519) (lf 16040845519)) (node (lf 141304358756543) (lf 972881983049285652) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 46732801155093) (lf 112155286896651) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857203) (lf 126450682986548) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034775) (lf 5460866824533992112136) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277089) (lf 828759099197227040) (lf 3277089) (lf 3277089))) (node (node (lf 10805797013) (lf 1144040758250029158) (lf 10805797013) (lf 10805797013)) (node (lf 140200686117023) (lf 1035947767908483126) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407277777095) (lf 7453232278088559411208) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539285) (lf 828759099868315690) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4630683653) (lf 864774695634010123) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 94563637559340) (lf 12013887651) (lf 12013887651)) (node (lf 7047028805) (lf 9371981922920320254016) (lf 7047028805) (lf 7047028805)) (node (lf 8121147447) (lf 7453277316283856453644) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433745) (lf 9060384822) (lf 1433745) (lf 1433745)) (node (lf 103915728511141) (lf 9372062976718496792620) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107619411) (lf 1144040757645852758) (lf 6107619411) (lf 6107619411)) (node (lf 1157564758855778496) (lf 828753600967917590) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 711652314142883974) (lf 981896874993221643) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12886417560) (lf 1144040757645852724) (lf 12886417560) (lf 12886417560)) (node (lf 123710025195679) (lf 6493920521460625080328) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391797) (lf 1044953871544025120) (lf 3391797) (lf 3391797))) (node (node (lf 990879889287708812) (lf 83567715975192) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 106115691421873) (lf 9150449853951027707962) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121032807) (lf 855785093397463048) (lf 8121032807) (lf 8121032807)) (node (lf 3375457) (lf 7305793455477668479024) (lf 3375457) (lf 3375457)))) (node (node (node (lf 581639) (lf 1143997877296545816) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 1144008871808253996) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8043708269824413548682) (lf 126450683002952) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141303956300009) (lf 8781541968785162420236) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 139277) (lf 102263641669690) (lf 139277) (lf 139277)) (node (lf 7449468967) (lf 981886979388424244) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672278) (lf 101164197519368) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227913) (lf 8560172038198548529174) (lf 3227913) (lf 3227913))) (node (node (lf 101715094462601) (lf 139647037456468) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015911276715) (lf 981890277923356726) (lf 105015911276715) (lf 105015911276715)) (node (lf 141302345490649) (lf 828744803935240200) (lf 141302345490649) (lf 141302345490649)) (node (lf 3244351) (lf 999900283352629284) (lf 3244351) (lf 3244351))) (node (node (lf 10805829787) (lf 1035911484024471576) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545776) (lf 1035930175722389562) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7315497005) (lf 8560181037701221892104) (lf 7315497005) (lf 7315497005)) (node (lf 3441009) (lf 999906881764573252) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548883) (lf 3416479) (lf 8560181070686570725444) (lf 548883)) (node (lf 10805829785) (lf 1008889885857742872) (lf 10805829785) (lf 10805829785)) (node (lf 46734412161093) (lf 1035933474257174592) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944113) (lf 7453151215494289850380) (lf 7449944113) (lf 7449944113))) (node (node (lf 352267) (lf 102263641554996) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 981879282807144492) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 909391) (lf 1117004865827684428) (lf 909391) (lf 909391)) (node (lf 2105565) (lf 8191093040436098662420) (lf 2105565) (lf 2105565))) (node (node (lf 10134659219) (lf 105562176651328) (lf 10134659219) (lf 10134659219)) (node (lf 4362477613) (lf 136347495497780) (lf 4362477613) (lf 4362477613)) (node (lf 120410684874907) (lf 891809491497566256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 8191147086930162090010) (lf 3277079) (lf 3277079))) (node (node (lf 10404368998033136959498) (lf 1144034160575987723) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356211743) (lf 5772050486) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892455) (lf 8191075019440519381000) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 8191210143922015158310) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 9060286475) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 8486484142194890063896) (lf 2617548835) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 1008911876090413120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 111830139851395718072385586) (lf 8781370831999322030092) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13758734477) (lf 136348502523956) (lf 13758734477) (lf 13758734477)) (node (lf 59926672416805) (lf 981879282807259180) (lf 59926672416805) (lf 59926672416805)) (node (lf 630857) (lf 1144034160575987796) (lf 630857) (lf 630857)) (node (lf 140203773386943) (lf 8560181044298291658772) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10268876947) (lf 119852807815179) (lf 10268876947) (lf 10268876947)) (node (lf 102266595197074) (lf 123151745466420) (lf 102266595197074) (lf 102266595197074)) (node (lf 53332690001951) (lf 6124949611188743929864) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 855785095008075808) (lf 3309863) (lf 3309863))) (node (node (lf 10403094669) (lf 774702702415675416) (lf 10403094669) (lf 10403094669)) (node (lf 1144019871287689390) (lf 1117015860944044086) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 128108608413863) (lf 8781397851398063046664) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490135) (lf 7453340383171314171946) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 83571944095768) (lf 11074084997) (lf 11074084997)) (node (lf 29140078338053) (lf 1116987273641361452) (lf 29140078338053) (lf 29140078338053)) (node (lf 12101532526851584983048) (lf 981896874993221704) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7986798679) (lf 8781442889593360089100) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695883) (lf 5771804683) (lf 1695883) (lf 1695883)) (node (lf 846773498580123788) (lf 112155286749236) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 119860928987282) (lf 9371954915616207143002) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260675) (lf 8560036930209727168534) (lf 3260675) (lf 3260675))) (node (node (lf 86871553228934) (lf 1117004865827602439) (lf 86871553228934) (lf 86871553228934)) (node (lf 136352328261784) (lf 918836583665713206) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202699612319) (lf 7305577260705321746440) (lf 140202699612319) (lf 140202699612319)) (node (lf 3522869) (lf 828753601907441700) (lf 3522869) (lf 3522869))) (node (node (lf 990895282853150860) (lf 981868287690702872) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 141300197744825) (lf 981886979388538938) (lf 141300197744825) (lf 141300197744825)) (node (lf 860233) (lf 118759604944904) (lf 860233) (lf 860233)) (node (lf 3514795) (lf 999917876343980080) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 864785690750451723) (lf 1630343) (lf 1630343)) (node (lf 3288653861) (lf 837764094328520748) (lf 3288653861) (lf 3288653861)) (node (lf 7315497029) (lf 1035947767908483144) (lf 7315497029) (lf 7315497029)) (node (lf 136905775456441) (lf 999917873928060940) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3288604689) (lf 918836587893719098) (lf 3288604689) (lf 3288604689)) (node (lf 12819243183) (lf 1144016568389681204) (lf 12819243183) (lf 12819243183)) (node (lf 15034163352) (lf 118756383563784) (lf 15034163352) (lf 15034163352)) (node (lf 3195149) (lf 999917874599149590) (lf 3195149) (lf 3195149))) (node (node (lf 119307817394325) (lf 123154362794070) (lf 119307817394325) (lf 119307817394325)) (node (lf 855787295844221098) (lf 1144019866924613686) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345441441) (lf 972859992011096072) (lf 141302345441441) (lf 141302345441441)) (node (lf 3375425) (lf 999917875538673700) (lf 3375425) (lf 3375425))) (node (node (lf 10671579287) (lf 837753098406936600) (lf 10671579287) (lf 10671579287)) (node (lf 9445602263833815416992) (lf 1035930175722405946) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449927727) (lf 999917873659625480) (lf 7449927727) (lf 7449927727)) (node (lf 3391859) (lf 118760544862278) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 8560289158177139441734) (lf 1138821)) (node (lf 123708011454623) (lf 8043699234030272217112) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931077) (lf 918839882871832640) (lf 13758931077) (lf 13758931077)) (node (lf 1657385143260479536) (lf 8781316788803793485836) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1400971) (lf 9060286516) (lf 1400971) (lf 1400971)) (node (lf 11745468587) (lf 1144008871808401452) (lf 11745468587) (lf 11745468587)) (node (lf 6375989319) (lf 9371927886321861476428) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 8191102047635353419796) (lf 2089087) (lf 2089087))) (node (node (lf 10403111059) (lf 981890277923356683) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 981896874993221684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990912328639266970) (lf 1044931878828441648) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195163) (lf 972886381498515482) (lf 3195163) (lf 3195163))) (node (node (lf 12550660251) (lf 1117015861950873696) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 136347495596086) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808365639) (lf 828752500516749320) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211601) (lf 8191246172719034187814) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 136348502523915) (lf 872488965) (lf 872488965)) (node (lf 3422871587) (lf 9150593950447406153752) (lf 3422871587) (lf 3422871587)) (node (lf 126457663250566) (lf 8265123235300205346880) (lf 126457663250566) (lf 126457663250566)) (node (lf 16510501042) (lf 8191102043237306908684) (lf 16510501042) (lf 16510501042))) (node (node (lf 253963) (lf 139647305891892) (lf 253963) (lf 253963)) (node (lf 11068532857727317475340) (lf 8486484153190006341676) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510157841) (lf 1117019159478976596) (lf 6510157841) (lf 6510157841)) (node (lf 1153061708313116862) (lf 7010456384819777716246) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 47830836387863) (lf 126452897726536) (lf 47830836387863) (lf 47830836387863)) (node (lf 1387172460461588500) (lf 1008926169741606964) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451415) (lf 7305541231908302716936) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195179) (lf 999900283084193824) (lf 3195179) (lf 3195179))) (node (node (lf 10805747853) (lf 7527046284777389129752) (lf 10805747853) (lf 10805747853)) (node (lf 1144019321196232862) (lf 1144050653250650166) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1108016365787996326) (lf 972870987127537672) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3473755) (lf 882806693846089776) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 981868290710913048) (lf 13221601413) (lf 13221601413)) (node (lf 3691307043) (lf 94562832269356) (lf 3691307043) (lf 3691307043)) (node (lf 12175256455500821782538) (lf 1144026463994478664) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16712130791) (lf 1044936278015803404) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 123151745204235) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 123151745204276) (lf 3288719403) (lf 3288719403)) (node (lf 1531287650685190164) (lf 9150621011627589025888) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3350935) (lf 891813891356016662) (lf 3350935) (lf 3350935))) (node (node (lf 18143619768329) (lf 5772050443) (lf 18143619768329) (lf 18143619768329)) (node (lf 11585104751532957909034) (lf 1008908577555300406) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9371954918371161129118) (lf 8559955857719852957704) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522871) (lf 828755800930730020) (lf 3522871) (lf 3522871))) (node (node (lf 4228128799) (lf 1143997876691959832) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 1144016568389795898) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040681643) (lf 7305766411889671651336) (lf 16040681643) (lf 16040681643)) (node (lf 3359079) (lf 891817192172601406) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4899086345) (lf 94563637493771) (lf 4899086345) (lf 4899086345)) (node (lf 7046832167) (lf 9371783753541599313964) (lf 7046832167) (lf 7046832167)) (node (lf 112713566560397) (lf 1117015860944044104) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303956054201) (lf 8781695091172493295628) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10805715085) (lf 102260353220619) (lf 10805715085) (lf 10805715085)) (node (lf 16040452267) (lf 105558888153140) (lf 16040452267) (lf 16040452267)) (node (lf 136354476007576) (lf 882787998591647766) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326221) (lf 828753601236353050) (lf 3326221) (lf 3326221))) (node (node (lf 101715631349897) (lf 136347495612423) (lf 101715631349897) (lf 101715631349897)) (node (lf 855786745484361882) (lf 119852807815222) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 6493947543058389352456) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522881) (lf 7305703377987562766374) (lf 3522881) (lf 3522881))) (node (node (lf 14966579351) (lf 8043618169236979400728) (lf 14966579351) (lf 14966579351)) (node (lf 6644342851) (lf 9371927876426256826426) (lf 6644342851) (lf 6644342851)) (node (lf 17114718439) (lf 8781650052977196253192) (lf 17114718439) (lf 17114718439)) (node (lf 3252619) (lf 1044946176573243466) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 1071984267011932264) (lf 155653)) (node (lf 35736342700049) (lf 864774696171208728) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 9371981919621785370682) (lf 13624713411) (lf 13624713411)) (node (lf 140203773452495) (lf 6124985642184786214924) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 684626317392527492) (lf 1008900880973791243) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046832137) (lf 8043645201829859950636) (lf 7046832137) (lf 7046832137)) (node (lf 120960038027404) (lf 981896874993287244) (lf 120960038027404) (lf 120960038027404)) (node (lf 1121531562716496056) (lf 8559964871516177481748) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 792721505079361672) (lf 1116994971229945914) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3288719405) (lf 1144019866924613684) (lf 3288719405) (lf 3288719405)) (node (lf 12765696389844702937114) (lf 909815093511405600) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3293455) (lf 7231889373497756303386) (lf 3293455) (lf 3293455))) (node (node (lf 7969714099905612644488) (lf 1008926169741606919) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1581245) (lf 112155823800374) (lf 1581245) (lf 1581245)) (node (lf 1594330349826490402) (lf 6051252706886319079432) (lf 1594330349826490402) (lf 1594330349826490402)) (node (lf 3162439) (lf 891813892429758502) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 3473791) (lf 8781695136252470034526) (lf 1204359)) (node (lf 15100813457) (lf 981868287690965016) (lf 15100813457) (lf 15100813457)) (node (lf 56630151028807) (lf 105558888316992) (lf 56630151028807) (lf 56630151028807)) (node (lf 974899) (lf 8781325796003048243212) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 9060401204) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550758563) (lf 9150503889449974857772) (lf 12550758563) (lf 12550758563)) (node (lf 16040714443) (lf 9371981929517390020684) (lf 16040714443) (lf 16040714443)) (node (lf 141304358953199) (lf 891813891221798932) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 7748434236364146507923) (lf 1144019867529101376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105564995944592) (lf 5772050484) (lf 105564995944592) (lf 105564995944592)) (node (lf 1843421) (lf 118760544362566) (lf 1843421) (lf 1843421)) (node (lf 3178785) (lf 7305658338692754096160) (lf 3178785) (lf 3178785))) (node (node (lf 120409073901723) (lf 1117019160485757030) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405471) (lf 136347495612470) (lf 106115691405471) (lf 106115691405471)) (node (lf 108203214782563847118798886) (lf 7010510420318724866056) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391829) (lf 8560289140584953397286) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 837753102634795032) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 864785690750517292) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 9150593972437638709312) (lf 7047028807) (lf 7047028807)) (node (lf 8523817079) (lf 8191120057635816423436) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 9060286518) (lf 1187979) (lf 1187979)) (node (lf 103915460059301) (lf 9371954890327439704108) (lf 103915460059301) (lf 103915460059301)) (node (lf 5839167571) (lf 1035951066443415638) (lf 5839167571) (lf 5839167571)) (node (lf 17249018081) (lf 8191075027137100775446) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517438318590189256710) (lf 112155823800331) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512784544503578646) (lf 1117015860944044084) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105785658223678075989245982) (lf 5903624711100845686792) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3457325) (lf 8191246169420499304480) (lf 3457325) (lf 3457325))) (node (node (lf 12684796045) (lf 83566508015640) (lf 12684796045) (lf 12684796045)) (node (lf 1441187619047604256) (lf 8043645209526441345082) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8121032807) (lf 7453277314084833198088) (lf 8121032807) (lf 8121032807)) (node (lf 3277151) (lf 7453340386469849055280) (lf 3277151) (lf 3277151)))) (node (node (node (lf 73735) (lf 1116976279532273688) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 1008900880973873196) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 139646433132616) (lf 13893198019) (lf 13893198019)) (node (lf 1693419988264583272) (lf 7453376395475658784780) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1140957193) (lf 139647037456438) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 102259413696564) (lf 4228243499) (lf 4228243499)) (node (lf 65427317907479) (lf 666607519896076296) (lf 65427317907479) (lf 65427317907479)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707))) (node (node (lf 119307280507029) (lf 136348502523988) (lf 119307280507029) (lf 119307280507029)) (node (lf 105016045559979) (lf 918839882200645686) (lf 105016045559979) (lf 105016045559979)) (node (lf 193520556818464) (lf 6124994647185017716744) (lf 193520556818464) (lf 193520556818464)) (node (lf 3506491) (lf 855785095276511268) (lf 3506491) (lf 3506491))) (node (node (lf 4228112407) (lf 83568655515672) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695649) (lf 9150503897146556252218) (lf 141300197695649) (lf 141300197695649)) (node (lf 15973564586) (lf 8560172030501967134728) (lf 15973564586) (lf 15973564586)) (node (lf 3342703) (lf 891820490707484740) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 999917877283504190) (lf 286731)) (node (lf 10625756950164884619280) (lf 9371810764144247308312) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161633475) (lf 105558888218688) (lf 14161633475) (lf 14161633475)) (node (lf 909421) (lf 7010429357724455305228) (lf 909421) (lf 909421))) (node (node (lf 1138699) (lf 1144008871808172043) (lf 1138699) (lf 1138699)) (node (lf 1333122667527847944) (lf 9371810775139363586092) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 647243) (lf 1144026463994544204) (lf 647243) (lf 647243)) (node (lf 1007675) (lf 8191075026037589147668) (lf 1007675) (lf 1007675))) (node (node (lf 1812127763) (lf 105562176553024) (lf 1812127763) (lf 1812127763)) (node (lf 4362477613) (lf 119852807815220) (lf 4362477613) (lf 4362477613)) (node (lf 122610245066955) (lf 1044926381270302758) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 8191120065332397817882) (lf 3162391) (lf 3162391))) (node (node (lf 7969822190145161560200) (lf 1117012563415990362) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35738356244527) (lf 1035940071326974006) (lf 35738356244527) (lf 35738356244527)) (node (lf 15570862244) (lf 7231844327605877866504) (lf 15570862244) (lf 15570862244)) (node (lf 3342663) (lf 1044936279760633894) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335435) (lf 9060122635) (lf 1335435) (lf 1335435)) (node (lf 123708011454617) (lf 1035911484024733720) (lf 123708011454617) (lf 123708011454617)) (node (lf 98530627489893313900199942) (lf 1116998268757901376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811091) (lf 8191048000041778364428) (lf 811091) (lf 811091))) (node (node (lf 112711552868493) (lf 123154362794036) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 1035922479140995116) (lf 26941055131661) (lf 26941055131661)) (node (lf 647241) (lf 1008926169741606996) (lf 647241) (lf 647241)) (node (lf 140204310388959) (lf 7305793440084505690132) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 46732801122309) (lf 9060384840) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959873587) (lf 136347495596084) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701915) (lf 5534653800828964536328) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326241) (lf 972874287273082912) (lf 3326241) (lf 3326241))) (node (node (lf 10805797005) (lf 1144040757645852683) (lf 10805797005) (lf 10805797005)) (node (lf 140200551866543) (lf 1117012562409111606) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777063) (lf 972868788104249352) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359063) (lf 972874287944171562) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 83571943997464) (lf 4630814725) (lf 4630814725)) (node (lf 1351717) (lf 981879282806980652) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 9372062987713613070400) (lf 4899512329) (lf 4899512329)) (node (lf 8523800679) (lf 972874285930905612) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695889) (lf 5637586955) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 102258474139700) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 1144050653250650198) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 7305658333195195957270) (lf 3162371) (lf 3162371))) (node (node (lf 711652314142883974) (lf 1008918475777507404) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16644571321) (lf 1144050653250650164) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862863) (lf 828743704423596040) (lf 140202833862863) (lf 140202833862863)) (node (lf 3424565) (lf 1071975469308297248) (lf 3424565) (lf 3424565))) (node (node (lf 990895282853200020) (lf 918817891967991832) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 106115691421857) (lf 918836583665827898) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274569) (lf 882806691161735176) (lf 7047274569) (lf 7047274569)) (node (lf 3408225) (lf 972885283463266352) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122439) (lf 94561490010123) (lf 1122439) (lf 1122439)) (node (lf 126455045701766) (lf 7084387488397454164012) (lf 126455045701766) (lf 126455045701766)) (node (lf 1679437) (lf 136347495612488) (lf 1679437) (lf 1679437)) (node (lf 141303956299993) (lf 8191264172823892541452) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2214731785) (lf 102259413696523) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 1008908577555300404) (lf 7449600047) (lf 7449600047)) (node (lf 12618104419007622332438) (lf 101164197568520) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260681) (lf 972886381230080022) (lf 3260681) (lf 3260681))) (node (node (lf 119307280507017) (lf 139646433132555) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015911276699) (lf 1008911876090232886) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179297) (lf 7231799291609604079624) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277119) (lf 1044936279626416164) (lf 3277119) (lf 3277119))) (node (node (lf 10805829783) (lf 1116976278525100056) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595545760) (lf 1116994970223018042) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 972888579313844232) (lf 1957999) (lf 1957999)) (node (lf 3457393) (lf 1044942878038360132) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548899) (lf 3441021) (lf 1044953873959944260) (lf 548899)) (node (lf 12953329823) (lf 1035911484024619032) (lf 12953329823) (lf 12953329823)) (node (lf 97926090784102505085681668) (lf 1116998268757803072) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 909361) (lf 972858892767887372) (lf 909361) (lf 909361))) (node (node (lf 614411) (lf 102258474123275) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 1008900880974020652) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 8265123241897275113548) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 828753600833699860) (lf 2105533) (lf 2105533))) (node (node (lf 10403094675) (lf 105558753935371) (lf 10403094675) (lf 10403094675)) (node (lf 532529) (lf 139646433034292) (lf 532529) (lf 532529)) (node (lf 999920078253867210) (lf 118759067918384) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326231) (lf 891813891624452122) (lf 3326231) (lf 3326231))) (node (node (lf 10404369013426501148682) (lf 1035951068658057312) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 69823350956087) (lf 119852807913526) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029942616135) (lf 8560009900915381501960) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244363) (lf 7305793449980110340134) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 112159246352395) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 9150566928849641881624) (lf 2885984291) (lf 2885984291)) (node (lf 113263053914246) (lf 1035933474257289280) (lf 113263053914246) (lf 113263053914246)) (node (lf 2023635) (lf 828752500785184780) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 136347495333899) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068262641749675245580) (lf 1035922479141011500) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5167980561) (lf 1035951066443415636) (lf 5167980561) (lf 5167980561)) (node (lf 1153061708850118878) (lf 999917874464931860) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10268876933) (lf 119856096297032) (lf 10268876933) (lf 10268876933)) (node (lf 1387172460461703204) (lf 126450683002932) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701903) (lf 6493884492663606050824) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424553) (lf 882806692772347936) (lf 3424553) (lf 3424553))) (node (node (lf 14832328853) (lf 6862963498122637312024) (lf 14832328853) (lf 14832328853)) (node (lf 1144019871287689374) (lf 1144037459110920246) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 135805726941383) (lf 828755799051681800) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359067) (lf 8191210146121038413866) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 83568521052171) (lf 13221568645) (lf 13221568645)) (node (lf 11611185315) (lf 1144008871808237612) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 1008918473160097864) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 882806691430170636) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 119855827861558) (lf 1302663) (lf 1302663)) (node (lf 846771849111306380) (lf 5637586996) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531287650685304900) (lf 9150621008329054142554) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3293443) (lf 972874286601994262) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 1117004865827602443) (lf 1253401) (lf 1253401)) (node (lf 136352328261784) (lf 102260219002934) (lf 136352328261784) (lf 136352328261784)) (node (lf 1144037465621479630) (lf 7453151213295266594824) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3359031) (lf 7305658340891777351716) (lf 3359031) (lf 3359031))) (node (node (lf 1302559) (lf 1008889885857579032) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1008908577555415098) (lf 106115691323553) (lf 106115691323553)) (node (lf 8121032777) (lf 999900281473581064) (lf 8121032777) (lf 8121032777)) (node (lf 3539297) (lf 1044953872617766960) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1122313) (lf 94562832187399) (lf 1122313) (lf 1122313)) (node (lf 2617548809) (lf 8043618180232095678508) (lf 2617548809) (lf 2617548809)) (node (lf 5167947789) (lf 1117012562409111624) (lf 5167947789) (lf 5167947789)) (node (lf 136905775325369) (lf 1044953870201847820) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 270353) (lf 102263641767994) (lf 270353) (lf 270353)) (node (lf 16040468655) (lf 105557948629044) (lf 16040468655) (lf 16040468655)) (node (lf 136354476007576) (lf 999876090942701580) (lf 136354476007576) (lf 136354476007576)) (node (lf 3244301) (lf 1044953870872936470) (lf 3244301) (lf 3244301))) (node (node (lf 101715094446217) (lf 123151745466379) (lf 101715094446217) (lf 101715094446217)) (node (lf 855787295844221082) (lf 112155286896694) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564942040) (lf 8191029983444245594120) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408193) (lf 1071975469576732708) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 7527109335172172431384) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1144016568389910586) (lf 1597507) (lf 1597507)) (node (lf 8523735087) (lf 1044953869933412360) (lf 8523735087) (lf 8523735087)) (node (lf 3424627) (lf 999907981276201030) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 8781650087062056714310) (lf 1204357)) (node (lf 10805780625) (lf 8265060162915189489688) (lf 10805780625) (lf 10805780625)) (node (lf 112163408068740) (lf 8043699256020504772672) (lf 112163408068740) (lf 112163408068740)) (node (lf 958547) (lf 6272568601973985820684) (lf 958547) (lf 958547))) (node (node (lf 1663115) (lf 4832264203) (lf 1663115) (lf 1663115)) (node (lf 11611234467) (lf 918828887621337132) (lf 11611234467) (lf 11611234467)) (node (lf 7449731143) (lf 8486511192379956658252) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 8560036929110215540756) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013723795) (lf 1008911878707740736) (lf 12013723795) (lf 12013723795)) (node (lf 105564995961004) (lf 1008918473160097844) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101305051) (lf 1071953476592713776) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 8781650062872800903194) (lf 3244315) (lf 3244315))) (node (node (lf 14698143899) (lf 1117015860944044043) (lf 14698143899) (lf 14698143899)) (node (lf 96111964126363120197550110) (lf 139646433132598) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 56631493189671) (lf 972867688592605192) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 8560181054193896308774) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 774702701744422923) (lf 1409359877) (lf 1409359877)) (node (lf 6644097059) (lf 9371954879332323426328) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 8486484164185122619456) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991349) (lf 828755799320117260) (lf 991349) (lf 991349))) (node (node (lf 385035) (lf 102263641554998) (lf 385035) (lf 385035)) (node (lf 11068532859376786243596) (lf 9150566939844758159404) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 598033) (lf 1144050653250650196) (lf 598033) (lf 598033)) (node (lf 1148553160883421374) (lf 8191048005539336503318) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 47832447000599) (lf 126450682888203) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 1035947767908483124) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825364451407) (lf 972854494452875272) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244331) (lf 1044936279357980704) (lf 3244331) (lf 3244331))) (node (node (lf 12684894357) (lf 774702704563159064) (lf 12684894357) (lf 12684894357)) (node (lf 1581121) (lf 864793387868880954) (lf 1581121) (lf 1581121)) (node (lf 1071984270166769830) (lf 8560054936911655288840) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3490139) (lf 891813893100847152) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074183301) (lf 981868287690473483) (lf 11074183301) (lf 11074183301)) (node (lf 6912532515) (lf 918828887084285996) (lf 6912532515) (lf 6912532515)) (node (lf 12175256455500754599946) (lf 119852807913544) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114783975) (lf 7305766414088694906892) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695903) (lf 126452897726518) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 126450682740788) (lf 3288719399) (lf 3288719399)) (node (lf 52232641470535) (lf 9371981940512506298464) (lf 52232641470535) (lf 52232641470535)) (node (lf 3449251) (lf 118759605059606) (lf 3449251) (lf 3449251))) (node (node (lf 18143619751945) (lf 119852807913483) (lf 18143619751945) (lf 18143619751945)) (node (lf 11585104751532957909018) (lf 1035930175722176566) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1144037465621381278) (lf 8781316786604770230280) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359035) (lf 828759099465662500) (lf 3359035) (lf 3359035))) (node (node (lf 6375612447) (lf 837753097467379736) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 918836584202731578) (lf 106115557171361) (lf 106115557171361)) (node (lf 1949898) (lf 972881982243979272) (lf 1949898) (lf 1949898)) (node (lf 3424615) (lf 118760007991358) (lf 3424615) (lf 3424615)))) (node (node (node (lf 4899151881) (lf 94567060389932) (lf 4899151881) (lf 4899151881)) (node (lf 7046750217) (lf 864785691287486508) (lf 7046750217) (lf 7046750217)) (node (lf 121509793849485) (lf 1144037459110920264) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835801273) (lf 6124994653782087483412) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 11879456909) (lf 981886979388424203) (lf 11879456909) (lf 11879456909)) (node (lf 12819226791) (lf 981890277923356724) (lf 12819226791) (lf 12819226791)) (node (lf 1794139) (lf 909809595953266710) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 7453232287984164061210) (lf 3162383) (lf 3162383))) (node (node (lf 119307817394313) (lf 136348502523990) (lf 119307817394313) (lf 119307817394313)) (node (lf 12953559227) (lf 123151745351734) (lf 12953559227) (lf 12953559227)) (node (lf 1153045214564909216) (lf 828747002958528520) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3547567) (lf 972874287675736102) (lf 3547567) (lf 3547567))) (node (node (lf 14966841503) (lf 8264979098121896673304) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 8486511182484352008250) (lf 5033746499) (lf 5033746499)) (node (lf 16040911055) (lf 5534689831825006821388) (lf 16040911055) (lf 16040911055)) (node (lf 3375481) (lf 122060287705182) (lf 3375481) (lf 3375481)))))) (node (node (node (node (node (lf 548869) (lf 3506553) (lf 7305793463174249873470) (lf 548869)) (node (lf 53330676293657) (lf 7527136356769936703512) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 9372062984415078187066) (lf 14161584323) (lf 14161584323)) (node (lf 140203773452463) (lf 6272559594774731063308) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79174032212100) (lf 1035922479140667403) (lf 79174032212100) (lf 79174032212100)) (node (lf 1333091880531165192) (lf 8265006130714777223212) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 990904631520952460) (lf 1008918473160163404) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153058409375531192) (lf 6125039689778361270292) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 1204243) (lf 1116994970222805003) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 112155286896692) (lf 35737416622125) (lf 35737416622125)) (node (lf 12765696388194831515674) (lf 101166210785318) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3326223) (lf 7305676349792728727578) (lf 3326223) (lf 3326223))) (node (node (lf 7969822190145161576596) (lf 1008926169741606923) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548461) (lf 112155958018102) (lf 1548461) (lf 1548461)) (node (lf 15637979301) (lf 6125039683181291503624) (lf 15637979301) (lf 15637979301)) (node (lf 3211591) (lf 909828290939273254) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 3506559) (lf 1335431) (lf 1335431)) (node (lf 15101075617) (lf 1116976278525345816) (lf 15101075617) (lf 15101075617)) (node (lf 56630687899719) (lf 981890277923520576) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007715) (lf 6272586616372495335436) (lf 1007715) (lf 1007715))) (node (node (lf 9887797121270329483274) (lf 5771788299) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 6862972516324592599178) (lf 9371864818334892130348) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972615) (lf 9372062994310682837068) (lf 14966972615) (lf 14966972615)) (node (lf 141304358887647) (lf 118759605043220) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1220629) (lf 1144019866924613643) (lf 1220629) (lf 1220629)) (node (lf 1466419) (lf 119852807913524) (lf 1466419) (lf 1466419)) (node (lf 1810637) (lf 122060287156318) (lf 1810637) (lf 1810637)) (node (lf 3211553) (lf 8191102054232423186464) (lf 3211553) (lf 3211553))) (node (node (lf 120409073868947) (lf 1117019159478976523) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117051) (lf 139646433148982) (lf 140200686117051) (lf 140200686117051)) (node (lf 108203214782563847118569510) (lf 7231871349203642138632) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3424597) (lf 8781650069469870669862) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630618117) (lf 837753097467133963) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 94562832252972) (lf 11476983971) (lf 11476983971)) (node (lf 4899528713) (lf 9371954901322555981888) (lf 4899528713) (lf 4899528713)) (node (lf 8121147495) (lf 8781415867995595816972) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 9328721974) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 9150620983040286703660) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107603027) (lf 1117015860944044118) (lf 6107603027) (lf 6107603027)) (node (lf 17249018049) (lf 8560009908611962896406) (lf 17249018049) (lf 17249018049))) (node (node (lf 84023517546408279848181766) (lf 112159246434380) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512780695877238806) (lf 1144037459110920244) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195727) (lf 6051198663690790535176) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522861) (lf 8560181050895361425440) (lf 3522861) (lf 3522861))) (node (node (lf 14832279693) (lf 837753097467363352) (lf 14832279693) (lf 14832279693)) (node (lf 175926222913568) (lf 8265006138411358617658) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047274569) (lf 972874285662470152) (lf 7047274569) (lf 7047274569)) (node (lf 3318163) (lf 972881984928333872) (lf 3318163) (lf 3318163)))) (node (node (node (lf 188423) (lf 1116976278524854283) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 1035922479140749356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14698537163) (lf 119852807929928) (lf 14698537163) (lf 14698537163)) (node (lf 206716307161204) (lf 972886380558991372) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214731789) (lf 139646432886795) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 918836583665713204) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 675614718748180488) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 7305793441184017317910) (lf 3178761) (lf 3178761))) (node (node (lf 101715631349911) (lf 136347495596043) (lf 101715631349911) (lf 101715631349911)) (node (lf 105016045559963) (lf 105558753935414) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212121) (lf 6272568599774962565128) (lf 123710025212121) (lf 123710025212121)) (node (lf 3522875) (lf 891813892295540772) (lf 3522875) (lf 3522875))) (node (node (lf 6375596055) (lf 981868287690719256) (lf 6375596055) (lf 6375596055)) (node (lf 141300197630113) (lf 9371864826031473524794) (lf 141300197630113) (lf 141300197630113)) (node (lf 893005) (lf 972886380290555912) (lf 893005) (lf 893005)) (node (lf 3375473) (lf 909834889216999492) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 548875) (lf 3375485) (lf 1044953873557291070) (lf 548875)) (node (lf 10625756967207516225552) (lf 918817891968155672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 945866985711370435) (lf 981890277923422272) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 7449976881) (lf 7231790286609372577804) (lf 7449976881) (lf 7449976881))) (node (node (lf 106507) (lf 9060139060) (lf 106507) (lf 106507)) (node (lf 1333122667527831560) (lf 94563637723180) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 647239) (lf 981896874993303628) (lf 647239) (lf 647239)) (node (lf 1007725) (lf 8560009907512451268628) (lf 1007725) (lf 1007725))) (node (node (lf 3422740499) (lf 105557948629003) (lf 3422740499) (lf 3422740499)) (node (lf 401453) (lf 123151745351732) (lf 401453) (lf 401453)) (node (lf 122610245066907) (lf 101166881873968) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 828759098794573850) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 1117012562409111563) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 1117004865827602486) (lf 69823350956091) (lf 69823350956091)) (node (lf 1605796) (lf 7305631303900850290696) (lf 1605796) (lf 1605796)) (node (lf 3490121) (lf 1071957877524906022) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597579) (lf 9060139019) (lf 1597579) (lf 1597579)) (node (lf 123708011454609) (lf 1143997876692238360) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 1144019866924777536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 8781343810401557757964) (lf 811059) (lf 811059))) (node (node (lf 11610988677) (lf 123154631229492) (lf 11610988677) (lf 11610988677)) (node (lf 24741897609229) (lf 1116987273641623596) (lf 24741897609229) (lf 24741897609229)) (node (lf 794703) (lf 1035947767908483156) (lf 794703) (lf 794703)) (node (lf 140204310388927) (lf 972886381095862292) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10182836929063844724740) (lf 9060401224) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824099) (lf 139646433132596) (lf 12550824099) (lf 12550824099)) (node (lf 53332690001999) (lf 5903588682303826657288) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227943) (lf 8560081971703559094304) (lf 3227943) (lf 3227943))) (node (node (lf 12684894363) (lf 1144050653854679160) (lf 12684894363) (lf 12684894363)) (node (lf 140200551866527) (lf 1144034160575987766) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805324288199) (lf 8191102041038283653128) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408215) (lf 118759605223466) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 918817895927611416) (lf 9463472261) (lf 9463472261)) (node (lf 3557072931) (lf 1008900880973856812) (lf 3557072931) (lf 3557072931)) (node (lf 57729259970569) (lf 112155823800392) (lf 57729259970569) (lf 57729259970569)) (node (lf 8523800663) (lf 8191147079233580695564) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302667) (lf 9328820278) (lf 1302667) (lf 1302667)) (node (lf 103915460010125) (lf 105557411676212) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698569923) (lf 8486511200076538052698) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 972868789043773462) (lf 3195139) (lf 3195139))) (node (node (lf 83573018345606) (lf 1008918473160097803) (lf 83573018345606) (lf 83573018345606)) (node (lf 136352328261784) (lf 864793387331960886) (lf 136352328261784) (lf 136352328261784)) (node (lf 140202833862815) (lf 7010429355525432049672) (lf 140202833862815) (lf 140202833862815)) (node (lf 3473717) (lf 8781695102167609573408) (lf 3473717) (lf 3473717))) (node (node (lf 990895282853200012) (lf 83568521281560) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 106115691389105) (lf 102260219117626) (lf 106115691389105) (lf 106115691389105)) (node (lf 8121032777) (lf 891813890416492552) (lf 8121032777) (lf 8121032777)) (node (lf 3440993) (lf 972886382974910512) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 94561624227851) (lf 1237127) (lf 1237127)) (node (lf 126455515504774) (lf 837764093523214380) (lf 126455515504774) (lf 126455515504774)) (node (lf 5167996997) (lf 139646433149000) (lf 5167996997) (lf 5167996997)) (node (lf 141303956299961) (lf 8560199054298754662412) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 3288473609) (lf 102263910105146) (lf 3288473609) (lf 3288473609)) (node (lf 11879702699) (lf 1035930175722176564) (lf 11879702699) (lf 11879702699)) (node (lf 136904298930329) (lf 891787500862357512) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326217) (lf 8191246163922941165590) (lf 3326217) (lf 3326217))) (node (node (lf 119309428007063) (lf 119855827861590) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015911211163) (lf 1035933474257109046) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345490593) (lf 7305586267904576503816) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309887) (lf 7305766427282834440228) (lf 3309887) (lf 3309887))) (node (node (lf 12819112095) (lf 1143997876691976216) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933595480224) (lf 1144016568389894202) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8523735143) (lf 8191264170624869285896) (lf 8523735143) (lf 8523735143)) (node (lf 3482023) (lf 1071964475802632260) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 999917877820375110) (lf 77978150488493595035746308)) (node (lf 15100813471) (lf 1116976278525247512) (lf 15100813471) (lf 15100813471)) (node (lf 11953832472922519257092) (lf 1144019866924679232) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892977) (lf 8191020978444014092300) (lf 892977) (lf 892977))) (node (node (lf 1155211) (lf 105562176487476) (lf 1155211) (lf 1155211)) (node (lf 10994520702001000833034) (lf 1035922479140896812) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6375989323) (lf 8486484170782192386124) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 7305658332095684329492) (lf 1810621) (lf 1810621))) (node (node (lf 12013707411) (lf 105562176667712) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 112155823800372) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253867162) (lf 118759067967536) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3408153) (lf 999900282681540634) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897410068490) (lf 1035951066443415563) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 123151745450038) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029942616103) (lf 6125057697579801018376) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342667) (lf 972885282792177702) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 9060401163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6644080675) (lf 9371927857734559154200) (lf 6644080675) (lf 6644080675)) (node (lf 1035941177349128326) (lf 1116998268757917760) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023603) (lf 828753600296828940) (lf 2023603) (lf 2023603))) (node (node (lf 139275) (lf 139647037456436) (lf 139275) (lf 139275)) (node (lf 11068532859376786292772) (lf 1116987273641639980) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 794701) (lf 1117015860944044116) (lf 794701) (lf 794701)) (node (lf 1153061708850118846) (lf 1044953870738718740) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 83572884127876) (lf 123154362794056) (lf 83572884127876) (lf 83572884127876)) (node (lf 1387172460461703188) (lf 136347495612468) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701855) (lf 828739306377019400) (lf 69825498701855) (lf 69825498701855)) (node (lf 3457321) (lf 891813892027105312) (lf 3457321) (lf 3457321))) (node (node (lf 12684845197) (lf 7084324427007554584600) (lf 12684845197) (lf 12684845197)) (node (lf 9371810785588751483038) (lf 1117019159478976566) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143297191) (lf 7231889363602151653384) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 1044953872215113770) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 83571944112152) (lf 10000375941) (lf 10000375941)) (node (lf 11611185285) (lf 837764092583657516) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 1035940071326974024) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986667575) (lf 891813890684928012) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 119852807667723) (lf 1433735) (lf 1433735)) (node (lf 846773498580074636) (lf 5771804724) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531287650685304852) (lf 9371981937213971415130) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163))) (node (node (lf 18143619768341) (lf 1144026463994478603) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 102260353220662) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 972858892499451912) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408183) (lf 972868789983297572) (lf 3408183) (lf 3408183))) (node (node (lf 2214846491) (lf 1035911484024455192) (lf 2214846491) (lf 2214846491)) (node (lf 141300197744817) (lf 1035930175722291258) (lf 141300197744817) (lf 141300197744817)) (node (lf 16712016103) (lf 1044936277747367944) (lf 16712016103) (lf 16712016103)) (node (lf 3195235) (lf 1071975470382039088) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1677795333) (lf 918828887084204043) (lf 1677795333) (lf 1677795333)) (node (lf 7046750245) (lf 8264979109117012951084) (lf 7046750245) (lf 7046750245)) (node (lf 7315496973) (lf 1144034160575987784) (lf 7315496973) (lf 7315496973)) (node (lf 141303956185305) (lf 1071975467966119948) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 401425) (lf 102260219002891) (lf 401425) (lf 401425)) (node (lf 11745452199) (lf 918839882200645684) (lf 11745452199) (lf 11745452199)) (node (lf 16644776088) (lf 675621316220600340) (lf 16644776088) (lf 16644776088)) (node (lf 3260685) (lf 6272613645666841002010) (lf 3260685) (lf 3260685))) (node (node (lf 119307280490633) (lf 126452897726550) (lf 119307280490633) (lf 119307280490633)) (node (lf 855787295844155546) (lf 5637734454) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1013431976714764448) (lf 8559964864919107715080) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440961) (lf 828755801064947750) (lf 3440961) (lf 3440961))) (node (node (lf 14966579355) (lf 837753099212242968) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 8265123232001670463546) (lf 4765294659) (lf 4765294659)) (node (lf 69826438291535) (lf 1071975467697684488) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506547) (lf 1044943977549987910) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1044953874362597450) (lf 1335429)) (node (lf 12953329817) (lf 8486421091800106762264) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 8265060184905422045248) (lf 1630279) (lf 1630279)) (node (lf 1007735) (lf 7010438364923710062604) (lf 1007735) (lf 1007735))) (node (node (lf 1155085) (lf 112155286732811) (lf 1155085) (lf 1155085)) (node (lf 12550774955) (lf 8043699245025388494892) (lf 12550774955) (lf 12550774955)) (node (lf 7449862223) (lf 9150593979034708475980) (lf 7449862223) (lf 7449862223)) (node (lf 14093884496544902529118) (lf 972874286467776532) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161207443) (lf 1008911876090232843) (lf 14161207443) (lf 14161207443)) (node (lf 97318457409680) (lf 1035940071326974004) (lf 97318457409680) (lf 97318457409680)) (node (lf 14832853197) (lf 14497022075) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 828752502127362080) (lf 3277083) (lf 3277083))) (node (node (lf 12550627475) (lf 1144037459715145824) (lf 12550627475) (lf 12550627475)) (node (lf 96114251527134608588390430) (lf 119852807929910) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808136231) (lf 8560027915313891016712) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 999917875672891430) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483101701) (lf 83571943833624) (lf 2483101701) (lf 2483101701)) (node (lf 3422904355) (lf 9150620972045170425880) (lf 3422904355) (lf 3422904355)) (node (lf 4899528773) (lf 9150566950839874437184) (lf 4899528773) (lf 4899528773)) (node (lf 958549) (lf 7010528436916257636364) (lf 958549) (lf 958549))) (node (node (lf 385055) (lf 102258474139659) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 9371927868729675431980) (lf 97318390292645) (lf 97318390292645)) (node (lf 794641) (lf 1008926169741606998) (lf 794641) (lf 794641)) (node (lf 17249067257) (lf 6125039690877872898070) (lf 17249067257) (lf 17249067257))) (node (node (lf 47832446984211) (lf 136348502523976) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 1117012562409111604) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 8559919828922833928200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 972881983854592032) (lf 3309867) (lf 3309867))) (node (node (lf 14832378005) (lf 8043555118842196099096) (lf 14832378005) (lf 14832378005)) (node (lf 35738356162593) (lf 7527136375461634375738) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108013067185733798) (lf 828759097586614280) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3539291) (lf 118759605272624) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221666949) (lf 1008889888475185176) (lf 13221666949) (lf 13221666949)) (node (lf 3691372583) (lf 94563637575724) (lf 3691372583) (lf 3691372583)) (node (lf 13893214411) (lf 123151745450056) (lf 13893214411) (lf 13893214411)) (node (lf 139654621749478) (lf 7453340366678639755276) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1695919) (lf 136347495350279) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 136347495350324) (lf 4228259887) (lf 4228259887)) (node (lf 52232641470487) (lf 9372063005305799114848) (lf 52232641470487) (lf 52232641470487)) (node (lf 3482023) (lf 999900282413105174) (lf 3482023) (lf 3482023))) (node (node (lf 1261021641035644936) (lf 123154362794068) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11585104751532957843482) (lf 1116994970222805046) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1144036915530023070) (lf 5682272789415183171592) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391803) (lf 7305703376888051138596) (lf 3391803) (lf 3391803))) (node (node (lf 2080595991) (lf 864774695634255896) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 8043699252721969889338) (lf 106115557105825) (lf 106115557105825)) (node (lf 1949866) (lf 8191210127429340741640) (lf 1949866) (lf 1949866)) (node (lf 3457383) (lf 999903583229689918) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760533807327459983364) (lf 94563771711499) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288637449) (lf 7527136367765052981292) (lf 3288637449) (lf 3288637449)) (node (lf 121509793800333) (lf 1117019159478976584) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153058410315186392) (lf 828744804740546580) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805715081) (lf 1008908580172857402) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 1008911876090232884) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 118757323137046) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 6494019610548032061466) (lf 3211535) (lf 3211535))) (node (node (lf 119309428072601) (lf 136347495612427) (lf 119309428072601) (lf 119309428072601)) (node (lf 12685107373) (lf 126450682888246) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214430691488) (lf 7305604282303086018568) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3178821) (lf 8560081975002093977638) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 8486340027006813945880) (lf 1318945) (lf 1318945)) (node (lf 5570617411) (lf 9150593969139103825978) (lf 5570617411) (lf 5570617411)) (node (lf 16040911023) (lf 5682263784414951669772) (lf 16040911023) (lf 16040911023)) (node (lf 3408249) (lf 127557845844072) (lf 3408249) (lf 3408249)))))))
set_option maxRecDepth 524288 in
private def p36850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3342af47038e760a62061c703018546ce018802702a5446688c80a4a3630bd419151af85e60eea8d6c3bf041546ae0499122a3531e1437346db80ca025436d9196a2170ff422e4793901a1e4a3c4c09b05de0382380c0c32216051237ec0c30dfa1c0440587fb0dce1e2403f80070859469e03882f101c1469622684c0a33f0784048919ea34703348d0c0df063d467e086833f224509be038826ea33b00ec052519b819a0c8a8cbc48d00ca0ff48cb519980ca465e223842e8e0f1c1c061519582e613ca8c9c06502b605128c8c38b0415463e375879ca31b036c06a8268a2b7056c8ad518b8dfa030a3f9c8130fe618ca8c4c4030839113e0328041089e01fa8c3c3bd06451db63f0876ca1db030c8768210a30b0aa418d50fb802e030c87d86ce8e7f1f1c39f5183822601bc0fd814ca2f70784048917a8f071fec3c1518184860b4a0a7c06f029d1e363b8878ca2ff0f3c191517d8cc20d428bdc39d03221dbc3e38720a2334464061517982aa0d428bbc059058e45d612182588dff1bfc06150fd86b2030c87e81908e1300f403280ed00fe1c240975173a29a0f1a8b8c0fd063545be03280e5014201fc8b6c6eb0de90a4e1ac8292a2d7132c2958502a28301c48a0516985e60eda8acc0db22b1459e0498292a2cb0a248b1c737100944fe31e913ea2c30c341e3515f871e0f028aec8210ebf204c3af515b80ca03b40ec820b02861c44394515981920c8a8a5c0fd2295455e0818322a2ab1e843b886faa2a7017409b46f98e7e1f1c37c515181fa0b3418d514f85e20c8a8a6c8010eed452e166831ea2930bc413446658cca451e34887ff102620428a2c74f0e6f1fbc39b514380de044c0a746678c7a131c33346e18dc21ea28a0c2f121cd425e84b8564a27f1914332513d90421ede40987b68ebb1d7440f877322770c541e050c3a1861d72400c80310011c1638280c2a2731ecc3e988268f4b204c3d251378c820cac19b50cb8782432c3ae46a38c9e14c4351513586560cd2899c32d07360d7240ec81f103a4352384c709101a1ba2898c1f5077544be14a873b818643ec39d473990161ce2896c053011144ae06e912981be0eea893c2390b3e099a397c7fb0e5d449639486eb8ff61baa891c0670186442c0a45121903e1d72379c80d0de5447e37286a2a23b203439d511b83ae030c05191198dfa202c3785117809e01440e846db8f1a030c36d8706a22b1c0406151138ff61e22888c1ef0775443e029905aa21b442c0615109a212030a388c7fb0e21442e38887fb0e014426381907902851c36405870ca20f0bf4882c07104d11c7e3f0871ea2071e14392510183be050a041c06d01051c6e406871aa1ff128c2af478590161e1287ec71b21f7203437f50f98e4a083287bc20b018643b687687248e630eec17983f28297044c0a547138e261f8439850f58e1a202c37350f38e4e1cce40687088daf1b5c39950f185e603f418f50ef8e66030c36b87048353026408d81a8a1db202c37e50eb8192032c1dd50e980e20bf4873c24104d11fb630d86df8dbe1fb2872c6450d42438e81c8662a1c301cc2018438a1bf008401a8258a1bb1a84372c81d0dca203e4078690a1b7040418f503b813206a23adc64520750ed6253857487670ed406d83b28dc71b8c3ad50b9a1721d7286cc2490c75199e26b87a90cce1b863708806a1af02ac24450d58c8a42f2869c7ff0e97204c3a546dd90021b743bb83c0a1a318fc26284d6a19f194c21384e8a19b41c401b50cb8dca1dca864c5650c7e13143e787a709ad431e32886a2a18b081c1e150c38dca1dcc1e150c18ee61d5640f8754a17f0c5482850bd8d121a8a85dc81d2173207c3a45073866e1d3634890730e9942de31e8666a16b147c34c50b3827a0d12858c32904c20d0a3fac7f50c651e9e40187a6a15f196435b50ad8f7a1f4c3b250ab8f461ed640f87b4a1531ed440f87fca14f1b743ac8344a14b18cc3dc88030fe9428e3d187ad903e1eb2850c8030e99427e29380ab044a073a84ec657027a13aa84dc2f9054d426628f84630901425e40088030f9d425635f8680a12719441ca8342a12318fc26284d4a11f0074019841ca11b09141218378a117090c16282a6a1130e9c1ba508780da0404041408980da0222829c40920a542162228de6a1070dfc1bc5081819203342ab476990161da283fc6c320fb0e0c34c443580e610d283dc78b20f31f843894437886e41de2d7863aa0eb034c06c8036a0e7200c40a5071848a18ea837c073094210d2836c6590aa941ae33e817f09f541a625580e0a0cf148c242506583e2155a042c0ff00da05f4042506382e613ea3e0c80b0f8141862918488a0bf1964341505d80da0404043505b80da021a82cc10307c20c8a82bc4c10f0a202c3cc505585ea1822829c09d094211aa2acc073080610da2aac55901ba1552828c691078220444098774a09f149c826c3870d31412e2938698a0931404823c6910f6a207c4075045848e0a9a821c2b720831a443a287ef102d40fe2918698a07b18f432286890b7e17042e185ed2077199435090398ffa40de40f881ca06b18f43248666a06718f43258666a06318f43338625066940be346832d07160d6a138c24705ee09c2816c68b0a56132c280502b862617a415b502984c20a22331c63d0cc5409e25984b9193d) (ReplayFast.packedGroup 6 0x180407082250af549ee048809524f54a1604880950a3a4a2a458d2851162149c944528ba4f6262a944c5e712a14a1e14f85dea50b22c434c9275870e17a444349038f7a141a458d2751162240c941c3810d314a060bc81cca4e71a4430f90b6916349cc3468091012622c493fc80f065644841b0527d86fa1a6293dd25b12c549e61c08902a4ef0a7c1b952758a4e12dc4a852738c7e258a938c37d24df240c936c8b124d70cac1b05269a28e42da933c6b106e949968b5925f0f71498e2088588a4c307fc1f6525f900242da92ec6c90d310d8e196839b06c5496e2638506a2630be41b79130a40f025c07d80e09e33007412c4ee58a3e146a75ec20b240e028275dcebb03be3b9275dcebd1d76079c78c4ebd83ca07840f48ebc9dcb078c0f08ee4a4b31c34378439d85be0efc38283f10739495e29281d2a3530104221842f1f9b46a403f457d9f9e110c7e645778afa1a4c2bb52558202494e02a905aa4a3079419f8142a49f03ac023847501494936064831ea49713f42ab52498ace1a622dac5b50c75491e0e08698a48b070c0e092438ae61a62920c6c50d3148fe205863aa47b024c17290fc8e07024c17283590e0548ee899841ca4730f9c1ef8698a46f0f2c1905235898e1402919c52b041948560819214a46312443c8522f80de07e4070522d87b61a62915c03b089a11d403f9229a2da028a913d0c10781489630086b4a3b704048ed5223803a020a87cc70d21f148861c381d0a3b701448ed521f85ea0c6a90ec2f5063d46d603791b4a4370f5490cc2f322ad485e1739114a42b0f541915213879e0bcc19143a5874a0382908c1fd20d1483e1fb842ca41b044c0a9520b806610d2904c20d0146481e3798726a3fb12ac8fe5205894e10f2834c30120d1480e253843aa403449410651ff894e10d28fec6b323bd1be601d80e50df147ee195835aa3f311d405151f7819603241d84e6f9cca166473751f5866a1d2c3ba83c0a3e716ac21e51f18e26099a8f7c1450da741e436951ed859e1a621e9c3d30d3147ae196835d23d3448440751e7880610d28f2c67d09ed478e2718148a3c31e4487c51df860218228eed08d04b1476e0ba8082a3a7474c1d851d9804e09628ebc357032147560298082a3a70c0435a51bb87ee10ba8d2c0df0761467e3bd8690a33b0e140e651998d660c041dc5193877a0d328c5c1f902a11be605086f9052945be348877b078544ce203863aa24f078c3c8511f86021aa41dc505f8d7e417a372c6e50d3d446e0288082a233044c0a6510b898e104c26a50e58cfa1762863c08f2231207e344911e9037039c88d443780e610da36dc4950db50a4e0498292903303c48d24817812a442a40ac2e9233d204e03591268e13042c384480d811e45ba3adc6890eb5202e0ec91ba810f01cc043480383b2464a3fdc48f23311fe6047919c8feb1a3489947ef80ba09623f2c68921c91f8e34490c680ff019403f45098d161422282c68b0a0914063458500832302440c840a5811e029214ac0930529064e0488192832f02440cb442f80d610ba050c08f0141116604a8458885b01ac216443380d610ca218c06b08610656048819484cf01a4133414980ce05220a2c0670289051e03381468287019c0a14457812a115a22dc09508b5028e04780a2814f023c05343398c820ce219bc641066d0cee320833a89b718fc26d44d98c7e136226bc63f09ad0cd632083348533024c14c445d812a117234fc6890d3d0d6e346835a8a0f1a2c28345038d16140a1b1c68d06c50d86346836086bf1a341af435d8d1a0d72334c63d0cd1135631f84d48d431a24350429781260a5a3efc8030fe91f7640187dc8f63200c3d8475990061d6239ac8030e691f4e40987f88e83204c3a046d18ff61b42385c7fb0e151e46405918a8d9b202c366477d90161e423bdc77d0ef51d9e3be87668ea71df43a947478efa1d1a3e8c7d30fa11ef63e987bc8f671f4c3d947a98fa61ea23c7c7d30f1d1f6e3f787de8faf207c3eb47c9903e1f6a3b8c7710fc91f1e3b887c88f431dc43d045858f8e16123f0c7c70fc51f163f087c48e571f8439546d9901a1b62367c80d0d9d1e0640687808d23206c348481190321a423fcc8110d211fde40b86908fe3205434846338ff218ca3ecc7f70c651f5e3f886328b0b1f642c246d98fae161200bc6d9002d1b5636a80168da71b4c00b46d18da2005a367c6cf002d1b363668016a3a30d640f082e5073944060868067220147260eb91c8a39f03e40278082a29301c48a451358c8244d28b5c68b22d51a8e34486a2a137026c84d508b8136422a235c09d08d502d604b80b484db01c4136426b80e209aa153c09b054d411604d904482a701bc0a9408b80da022a0a6c06f029910e60398438887701cc21d506f881241ba82ec05320b9473602a808484e301c413851cb8d821a628a1c7290415058e0b1914282c305548a1414b83da01bc0b0814aa39302440858190a38f1d3c3a2c7ef0e8947160f6815180de05420e5c6c9207d07260e586970391470e3648383207d10f6039843ca38319f427c476f8ada07c42ae43f18f8e1dba1f4c3f10d2a0fa23cbc7710f2d421e0299086a37f1bc438cc80b0e3146f6877826684d301c40188268a37704240ab8142a1cf01c487351b9848246de17f9104a36b07b4070473b8192)) (q (ReplayFast.packedGroup 6 0x1bc744806d1b153a26744815b02ba39fa744ce8902b23b020a4c2670e260522812c025003204da80ec15b1e753e9e06a80c7070a08c27d2d01d1f4a3e6c2ca8fa6a03b409480d8597203940962cc859f20494fae32d85bea7d301cc7fa53e7872a15747ef53e58bde1a7a9f1c3bd279d4f861ca87e327bf0f049eec77b10514f6e1398dc8a5570e1c95553d98a42068c0e653d78e960cda9eac13d125d4f4e34c93d18a4e10729e7c0d7018e0c8a9e6c3a706fa0fba747c5210d313a1e038806d1d1e3a1c13e8d44a797366c1398dbea79301c40368da31ef209fc7a953c784f209d47ae53c5918a098449d53c380e601c42e684271f394f061268590a77f01cc03885bea77b01cc0368dcf04ea3d9a9ddc07300da373c13c8fbca77304ac86853b78dda1e2c223842d000e01fa9dac121022e07329d1c1f302da05328dfc0eb03c613fc8fc91bf27454ece29081d2a763015404453af8f061e529d6c4a908794eae2d992fea75317f42dc53a788f64e96202846aa747042c0c953a18a1e40ea9cfd0d922094e7605a939b8702412a9ccc4ff032d4e5e03381e70e094e5606380c5080a017c01b53938a22414a9c8c2e304cd4e3e08f8152a71b03e482d538b870e073c92b9389822a40ea9c3c18f06b94e1632e86b4a707191c33153818d9241f29bfc05101114c8e311862526454df6292857aa6f707bc9625379839e073402b80b4a117178c84585dca6ef118c24353758b1616240308962a6e70a6c2ef53718d26117c242536f8a5a14029b6c38701660b4a9b5c39507854da61f583030c354d9e320874ca6cb09349afc64126bd4d8e32d86c70d014d863a58338a6bf1fc48508334a6bb3ec472d82ad1f854d6e3d684eaa6b3027404b9066a6af0e2435b4e3d856238f29aac09d0132148428c535385c61e429a8c02d22094d3e199863aa5934b242b2534da06e1a823ecc7d90f5213529a5c52709094d263e987ff20654d1e2ab86baa68b17b435053338a3a4cca99bd337066d4d0e04b809b05a54d061948336a67f0ca499b8334a67b18f41cd875a8e9b1d3489a533b8ffe4ce63a59134a66f1d4c40490b6a66b192c9985333813a02642a48518a66318f4934532f8b86162a996c12b066e4c7c994532b82564ca626384d6a167195c85953278ea21ea426b53258ea21ea4868532389ae4c8619b931f8ea61eaa98ec21f06a14c6e04b809b05a94c663f687f6a62b4c5433153178d1a1f4a853d0a710454c163a99304a62b1b8c4045313813a026c2f15311865641ca8b6c03b00fe45b43fc530f843e0fb2986c6e109ad4c2e36f87f6924324843f85309a4f61352983c69707e54c164048662a607016c05a5301849618ea97fc24104d54bf62cf8430a5f7043438052f9850a3e3297bc2e903d2445297ac0fd058602d2979c64d0d414bc608192ef83de0382976c10325d707c407052e9889a3fa2973c4a908754b96177831ea5c70bbc15f92e184860a9a8eac0ff23a94b7e72d80431d5140c61e187750eee1d2c4009030903b20743fe52dd898e140a96dc47108de383a96cc31320a14b5e30d86df10093f367e6842ca5ab44f428152d386961a0a968c03b08e2028a967c4ff08ad3ba62268ee8a59b1c7c37b80a2a597077c0868190a5931f4440852c781e2123438052c581360be407052c3821204346ff52c1824240ea380c0670e014afe0308036a57b1b0435a40ad86320e0c05682d2a5770b6c11a82ab05294ae60f9910d8236054a4cbc4a1132d051e0ec910d028d4ade0fa836f05f20ec295ac36f21354ace3118662a5630e241488372864b03f405a431d864a032c18e52afa1421dda956c3ed037e1a62955c5270166074a954c4ab20a94a9e2f785c90c3549861c49260a53f131494f52a38a621a8c2b287d1104d4a7e35184d70f4e208a2bcc4ef0a4a15e293cc6c70d3149d617c83b8a1170bec845526d8d8e26b61a48682932f102421e493d816612223ddc93d0f7612e44cb49a780b611ec4b1c40508392546194875306691eee49e927912a2269c362869924ea25444d386c5127a258c93c86990c7e1eec4d686890d221d9c936527b8f52204293cc4b90a4a265a4c5c52d0ac9142629d850892f313143d284d492a31eec4d689790ffe1ff43d287b7206e4a8c4a8927b1316258c94f84c309aa104484c526da4da49e2952c38f06bd4a8e4bc88010f7626b431e86890bce1fc2950c1a303a14a7e28f864508c614542ee85ed0a521a7a94ec329072a0d1294dc7a709a94a662c5858900c2101c20e52978ec2428489b526d8122024c93652898a3e4a2294ac5210346145a282c52d0a094a163d48807216d49c6048809524b6131c937c7b912431e9c26b48b18c8a42da443c2f9076d20e63ff90b68f771eec3608997097224f23ddc8b1132e1eec4c5851d10711eee3dd868b250a1ef445889970a4625444b185e70c7e20423ddd2850f761efc3b38745124217a4443926f0d312486048808f01261a64937888705720c4c9388920a4df0244049837f24dd4a4e0478093061e0ae2948c37f0d3145368a683c2a51f089410b80e0a51b2004819528b86260ae2942c8b1132e4a1493d898b107320e4945895092f31744331864912f14a2e259893c907322c44cb854910724a2623185149073118c45889970a9220e404685190c6a1ae40fa86b50602) (q (ReplayFast.packedGroup 6 0x350a9f4c07300e201b49f48dcf27ab3e142288ff70b0e4ef29e5cde719c63a462c382751ee1350e03980711f31338e2289018821f043c039806d1aa611447599419106701c474b858704ea3a422d0c02900321072087c44700da356425c93cb021e093c27c8d56821f01b40388d4900de35046a680d900c64f546a281d91aae5064419848f088a03d433e810f084e338c67285a1011e02540488d2b1aaa350c28893a699cb01b40388d4901ae031c17482dd1a9e45fc6a545a183b2030c382872b0dae1682671c06d00e2352411985871a8d16860ec8267027a0d4c1de821087ff08f411d87d6821f01b467280711a9201bc6a08ce300c620dc4be834107fe0ba419f91152246444c009810f022210cc2d0859d284d0ffe0368d5d19c650a21a0c59f05d644548898433002610041ff912306820cf4a13c6630fae1ff29eac56d1aad4f2e0368d4d279635140bf8d56a79701b40388d491ab201bc6a08d4d00e6018c0ff81d9030a4fd42b3856b09de5064419848f088a10fc07a85871a8e1a6411993d51aba167c17594270b8219749e58d4f067e20bc8de53d580da01bc0ff81850ace15aca0c88330d3200a400c841d01ea10fc222848f09de05546a08d4d01ae031c01280272856109ca1393d509a6143483385e305924e74153542b8bda01b40388d4900de35046718063106e25f40a394299a9e1d6c3598980a84f26944b0897709c2139c26c86e10cc54f562d493d50c7550963c5911320f244540058144a8471d3c39b828aa7b74f6c6d8478f8f1e201a40dc091103550761c28354a8371d2c19d53f381aa031c9f9541382fe3e9aa02c6450d3d4ff623185dc828f0cfc1748146a7f30f4411853f5849e13c29f9c17f04614fa60bc84f8a7cf0e041db52fb83be4bea9eac025004e0ccc1be834ca797035c06a83c907714eee3ff874b06693afe06a80c702aa08c49f6483580da023c04a88351a6e11ec6e84929906e1c02127d3f51252093c33e8ebf01ae031c039807127963e1419193baa797035c063807100da111c21f8da31b9a161c19193caa78b19f448e80d7018e01cc0368323062a36fc2238fbca787505c6e753c18972236275fd3f51252093c33e890d01ae031c0388323062a4f147bc4e8780e601b46e784451bad20ce039806d1ab611146a9424f9d7e093c419815902b6035449480c702aa08c40aa8025003204dc7434ebf9066035449480c7049e0554118807100de4f04763827d1d7d4f060aa807100de009400c815d026e3a1413e8e7c9067035449480c7049e055411880d901ae01c4037806d004a00644198d771aea35942ab813704f609dc6b48d630a420c6c165915103a520ce419824f27aa035449480c7049e055411893c100da035c0638323280a36229e0c929018e093c0aa80d700e201b4012801902ae04dc6ad8d4904f60c8c6a5509580e601bc0368d77088a35ba80dc07300da36542228d8e849f093c419d01b27e612e44b9844fa77e26549fe93c2849f24a406c80d701aa093c14383b9128223149f3890c850f196484a424f92524fd433a890d126e24b4462892f11360ca4262824f27820cd43a887a90fa213542b2874901ea226c19483350e9e1cdc32b883300e601c403187550f5a13a4275848f02820a1c2df893a850f09841a18391077e1e4481482870dce113a127c92d098a195c194883300c6104426a93bf0f461eac3d2893b0eaa1eb43a987cd04c213a42758335066e15941a1848f0852050409f8049049e03d41c890faa1470e049ec4929a7f224a41a4884d12520d249fc940a92531b1c49486810cb64fcc80d893b27d201c4a098f8a92534fe4038806d283a049c2eb90a3126e24b449d84bf096e24bc86884c50ca61e8c3d684e908524f144948da32793010403f84170f021ba2494d0a3126e12dc49480d901ae03540638071278a3e0c7c585870aae4f2428f831f20fe1572851c5d7283a049ca0d90a30972257a851c4b92145506e226941aa843131486750a392e6265426290cf21461362a0ed41d00da01bca0fc21f030550769fc940b1099506e039806d087e373aa0cc0732832111c2268eaca83301cc0368d53087e35429f6c06f00da4fb2a0bc447089a3f92a0ac3851d1d504e2cc9002a81f01cc036807d0ba637aa80dc07300da37e480d84511bd137e622384451bf14fe69fa815509e54fd603793f5281e4fe436394130cfe213446293f3125e04f47795413a81e4fd4038806f109a23149e293d51d9d4fe69fa834b27f150461398d9ca81f4fd40368071281e4fcca0186bf0cfe504403e940aa81f01cc0368df3088e405aa05c4b910bd4fd6a0593f527e6500c1a486bf0cfe01cc038940f2826111c9e28f98a82701c40369411a78a36b2a07c0d7018e01c49e2890d0646503618a8f7ca81701c40368df31f3e09f49e29020a3eb0ca48fa54098646370aa03c315078d4f162eb93c509724ff28d4c3f723513d56039807100da36a47aa827f1ef54f162eb93c4a80b0c54460540184e609d46e34f579b5a50047ab540381b203542ae540184fe3df29ffc96104c2232a9f9c0d901aa4fca9fec8d904c226529fdc06d1be53e4e1ca8f92a7f34fd47fe53f792ee098446853f581b203549fa86bf0ab94fd606c80d50d064fce32c855ca7e301b46e953ed9d124fb46a6806f00da4fbe0ab8d6aa7db) (ReplayFast.packedGroup 6 0x1cc0378d6f07a2376c0f280711b520f846e182dd067e03dc2569123102a023c6bf81ad1a750d06039806d1bce05fc0378d6f0ada37a40f384de867b01b40398de700da01cc1a0810f00de35bc6e7833d02aa055c09d8d8f09bf15c42b984df089f113c34c44df80da01cc2b68de9092215cc2b880711b52035c03180290032009c33e8d49083a1a6423681c107020e1c69d82a7011e010c07580a31b720d9e9a986f0867b01b4039834100de35bc6e7878f06ce15b46f481e709ca137c248833d0cfa19d46f593bf0b8e218a19ec33d10c9113e1ee8354867b20ac27c806d00e6043c0378d6f021201c46d48cf119de373c06b80630096112c33190590ffa370c1ff82dd01ee445488486d1067a0fec3eb43678f1e01b403983410ac2373c0878d8f01ea0d9c227484f8966213a227c4f7089e20ce362903e8f1f01b403983411b9e05fc41985250f1d33ae02591be906701b40398dcf068205fc6c7806f1ade13bc2b58de909ca0d0436086c900da01cc6788cef01ae031ca0486170c2a49a43e98923135e20841df86a08f1f043c03680731b9e0d042b08d8f01ea1a641b3c06d00e601bc6b781d9021201c46d480d701aa083439487270e221c6c9288ddb07920ec41ab8367239235fa227c85300e601b40148019109e10742098de0868301b40398dcf0682379c0bf8d8f0f1e158c419867d0cea113a419c06d00e613c46f3478f80e601b49fa8de689f3173c229c6630f1e114a1a0c06d00e6379c27c867d281e502a087cceb106601cc0368341106633ac0878d489aa301cc0368d8d087e363a6a4c07300da34e46f0844b1bd534e6222895f887e3792087d41912be05e408791c0928f10fc69c487d887e3702087cceb1066257c039806d021e149443e8d8f245a354a43ec52500da10fc6a8922d1b191106039806d0681043e675883300e601b408783419b9e081621f8dcc821f33ac4af807300da043ca148d52821f1494087883319d60b3c2718204859f01bc036843f1ad908164198ceb12be043c6a482cf0d32506436086c90cf6126c0ee898112fa173c4a390610c7a1a2448b883701ae031c036806302f2215c1028341127a06cc3f28321246e20546bd42cf80de01b422082cf1a8235dc0bc867d28391106036844128523542167c4e301ae01b4013858f059e4f546ad8d3f287a0e1c1c08dc9054e21f29eac6970032009c33e825927020d32167c019004e0b3c12c4d4999d6257c038806d1b4650a46a44ceb889a33aa916c1bd24853ab615880a499d7111c419895f08a201cc7f290130cfa3ab40bc84f6906700a400c88330839251e2598946906733ac4af8025003250b44194d5d80e201b407a8d869aab1e4c22c4d4f9c0a352e13c8e089a8f149c6a2d3cf19cb0f8c9164833821e20cc24d8ceb12be01bc0368447088a35046ad84e319ca15842b1906b1a8933960368d4b0b0e351c25e8ce49a97023c04a8d2b08f63552672c06d00e235241198ce500de35040f38063222a1c1c39787c70a8635741338273067e352ca088d4e9abb1a6c06c80d700da164c2f786091ab920ce9ea807300da354c2288eb300e601b44198d52a86319f40bf84f6a8230f3c9e753d599d650a44af46e18dc219a2748c5ef072a4bca6a1c0d5004a0e0481d4ced8ea60cea675c10f1d22126c0148019083a11b46a1806d12be14a4038806f004a111c2228e871a9a368c6758ced1ad620d49ea81e709c6362c07a8563282215ec33b86c1026e018c0aa814712fa510c4c0541180da01bca188d6aa7ab05cc8124e9180da01cc9ea8dce9a8700a400c93d092bf50440878073288250e44af8d4319c611347489010a87314940df844728715046038806d287e51244af85671b8e36b421f8de30b0e5042a24c44700e6350c13c8fcea1a7198c8698336a88f035c06a86c90d820ee2a22c2791f7d510e1a087e4a88301cca2084471d5d51060368d56a87f50fc9f883db87b64f3aa1fd43f27e301cc9f884471fe5159e2238566a87f1a641f193cea87301bc0368d911ae6158ca18c4e312e5257e039806d1bcd159e039806d210a37d2087d431088e043c4af8567286250e4039844d202250d42bf81bd0d3150f616587eea8770c0c13c8f549ebf09d47af5439888e01cc7f986c50d920d32a18c56712be01cc0368de727e201cc036908501ae01c46d68df5087e378ca1a85871b3a50e42bf9059286150e6038806d1b5a1b249e79430a86f207489f543580520064291841c90fb36f4156887ca86309cc6e3542f8cb219fa91bc917062621f22b3d42f021e01b42b394291ba9159e087895f285e50c422284b901ae031c038806d0ada159c2b5902502aa05e46d18d8b0d3250d417182e905ba36d46e58dbf058248daa1ac43f00da37340148019083a11b441a80711b46375c2c38d9b01ea01bc6b581d9091e035c06380630f221c9410883bd04e60c8c6df543381ae031c18f5431a85e043c039806d2852373aa17c10f00e650bc0bc941727ab01cc038844727a950be812810ea85b05e409b542982f240929e5c0250032055409b495fa7ea4f2c036942912be50ae21f8de292bf12e4127899b12be01b4a14806f1ae64f2c0398411210a19a43ff87a509b213844b95429888e4f2e039806d27964fd4a13cde727d311348084883870e220a9e5c10f049e01cc03693e92796)))) (q (q (ReplayFast.packedGroup 6 0x11ec23c846d07ba33c41b3817f067a043c093806d09f23624697848f203603dc2d081e703be364c6bc85111a86074a2d0c04300da01c46c382dd00c6431c15885871b0913e6220847b08da33c40aa810f02120cf4038806d00c6076427c8d331a6a03d425c82dd0acf108c10644f983b20554087804301ce12e490444e58d2a031c00c837f273912ee0ec80f30e01110619e8cf1088201b425d887d05ba0f741b3817f1aa203cc0ec8155021e042403184e5128e13e421f84b90422108c0498db722ee163a27cc06d19e212ec19e831510f9139619e8cf1088201b425d887d05ba0f741b3817f1aa203cc0ec8155021e0424031808f09ca108e39487250e221e442118144897733c41ee836702fe055419e810f00da35440ec9433279e163c15483bd059a251c02184b581ce3af2220c07100da10fc6d343dd867a111c087833d024e01bc03683dd0882061425a842310ad12d61ee806d021e049c0378441030a36440388dad06ce12d419f8ddd00da043c093806f030a0cf421f84b91bc6217ca1a94470afd12d641581d90212018c25a80f5221112d6038806d1b5a0b741748dc728223772220c3dd06ce0cf4087806d087e123c6f18835088212ec25a810900da018c884808f012a34f46f6847b0b4112ee03680d701ee1d6a25ac06d067a10fc6f184b5286a077c6c181af0acd1106036833d087e378c25a943506ce043c08483dd091e11040388dad01aa0cfc6ee94470aea466427c84bb1b8d13e63c78366897701b430a8df6896b0d9c19e8835021e04241ee806d091e110406c80d701aa018c27c84bb1bba12d41d88357115a030c380871f09c64fec96590650346360a456c8ad028212e44b948ad86ce0cf4036810f02120f742478441096a12ec27c883503fe01c46d680632212079c0ef84b9049e360c48e899b036235144568dc704e640c241ac07100da36b406b82dd0eb741646e344b580da12d225dc06d09f201c46d6806305d20cfc0f29109096b12ec25a80f7129a351c6e344f9811e024469e81ad1b051106038806d1b5a018c1f083d11b8e377416e80f7067e079427c43dd80da0cf4a15806d021e055c6c8815506ce0354063802900320f741188fa707ca4f4a1eec10f06ce01b40ab8d91286a11041f283dd0d311106a1a833d00da043c0ab8d910882159e19e806d091e01cc842856719e601c46d6810f02120d9c34c8d450cf21b042b78dc71be60b7407b81e709c620dc4be89810c2a448c19f875a8883123c036810901ae03540318027038206bc1c383811a7a360c15380eb03be36ec91e83b11bb90d9e087806d11b20d9c22081591ba511061b3806f1db90d9e036833d00de0d9c2238d6a86cf043c46c81590882265403688d9021e056409393ed067a123c4948ebf286a15cc2b68dd503ce168423688350d3201c40368da301ae018c01381c1070e0e0469b82a701d6028c1b38db4925300a400c8d8d125210726c6c8d9021e049c11393ec9253149c038806d11b2043c0ac8da3024e4fb40aa8fa712521a624cac07100da236408781591b46049c9f6815501aa031c021804b1a6e37346bd81c10d3215cc118892987b2372c19f93c091b30cf4087806d19e210fc7438dcd11b201242c38d9a91b33704236899500da33c4087806f1ad6042419e848f087e373446c81e709c624a46df8db90e1e1bcc6c68e8700e2368c06b80c700c6161c6cd82330d9e0ff46e8847908f648e469b80eb230a02926ecc33f11a137060368cf1067a10fc2d08dcc932b33c4036833d087e373441a846d0b4124a6036806f1ad601c46d182dd01ee24a246ccd8d19e201b419e844527e237542b684b911b2093c4cd806d1baa01bc6b580711b4601cc19f89951b9536e66c68cf100da0cf422293f1021e01bc6b5810900e2368c03992511b960d046ea856d0972093c4cd8995a86e267c35986b11bb2167c2e089949b1b33c4036833d091e043c0378d6b024e018c0c18d8b1056076407a84b91b1a1c4440591e100da01c412f8da29b1b01b40378d6b03b235fe394820c9af700a400c8d3b88fe1072678c44706790d060f384e302890cf6039833d0682505c19e8073068233c42288ff699e301cc1a0833d00e23e1413a85871ecd13e64179108868333c419e83410f1e34ec2c384f89aa70ac40504d4983ce050a69dc78f00e601c42288f9d04f23f42678c33d00e633bc19e8073068250c49f44cef889a1144809478f87c24f3a2b8d24527e50d0619e834100e601c4792827504fa3c847a38587089a3d021a0c341067a01cc038844d08a213e42b882791f2a161c7ce457180e63f2c2c38fd086830d040878073024e035c038878f1f0a15c42929257277a49748a8478f89720cf4228844d021e049c06b80c700e600a400c878f079e0c6c955841d06960d34808901309de4f123c7c10f067a11342288cef19e204249f1878e99df01cc0388029003233bc7ca4cf180e601bc01480191dce33be9e88d448f1f01cc8ad833f04ea401c80585871edd19d628f848486830cf41c2838701ae031c1a04571867a043c0ae812700de01b40c1940a86830c6c1a084f9a87601cc7af8f54868300648ec433d80da01cc0378d6f021e373c19e83411b1e07640848157028a1c4439480f509cb12e410644df8086039c051434180e601b46f3806f1ade04241a093f300da) (ReplayFast.packedGroup 6 0xf168cf83c4a01749ac85c9134903b207485b50078f561d4c9a04fd18836095c2c74fcb900244fa7d3c63d0c7e2cb27b7c5ef25e53d7e2cc884e9eab1a243e987ff227d226e087889a9e831a2432293309e430bbc1914ee7a63e0cea75ec10f12593ab62ed86ba9d0f196435c4df989ae18c419b4df18d1a49fa6f7d1470cd137b632492689bb714949c54dc583c248f2381c1e10e05354e0798d52889f039c2274dc181e24eda6dec06925ed1b6e07886da90f3025c43c4dbb808a3ab26dcc1e3273136de28f93768af308842bc4db5893a4bf26d9c0eb23f136ae17992f09b4b010c0504509899614226c6c0eb24550a4e172829290270b9c409470982ba1c22406c03b101935862908d60906b123441a4d8982fa15c249ec5271279361617a90589b07046c9d14d7b872a1f8a6bcc1fd2331202e033880a810f040404347f981ca1fe26b8c37d211121f60fb887c9adb1afca174d69809e4e326b3c6bf215d358e17b90449ac3068c28c4d5f8346357628b863906f13546048809324d5351e2558d4585f603826a1c4a723cd34fe34487f69a7b1a2434589929a73190434687f69a6b18dc1b94d3386060fba698c649250a4ee2697c22726f934b62eb85bb0b720bf425391e721ce1632679d041057133c61d386b699cf0bc413746fd8dfa000c0078fcc99c709041364c7fa1ea01fa4cdc151241a06324cac4ab03fa1acc2ad497384724e424a6c6c10d71251e7448dd29253040c2bb491d888e33ba46cc5d10b9231fa441c883210922b60808322911337d4441c44719c521f609193a090f301b407c906890bf03ac24990c6909f1914871869e906b0fe4237845690570eec1dc837d06f11d6e2d593ac8e2b048c289903a8c2f07d4886457181fe022a2b3c4610bb913e60fc83b888430a7c16843dd8bde1a8441187590fba0d0c31785a486cf087c1c286c307d90cf6048810d03be43ea09dc3f7091e11d4023924f218e1bd409d911308590b3e02a80828383040404541478116022406680210869043e0878147067a111c037806d1ae5043e037806d028e0d9c19e8421021e111c6b0906b2129043e19e8447028e0cf40148019021e10741ee410f821e0b3c0ff81c1024e139629381d2859f01b40a3806f19ce33a42108367067a0f746bd8445212a12e433e8d45133635a433487ff0c2e1f4a0e0c147067a07042088443059d07061b38421282601bc0368147067a111c6b081c11ad90f6e37882c98efa11620e0c06d028e01bc0388d6506ce0cf4087848f212a03d42c38d63009208cc1ed8d6905ba0b24696838703810b2625c82b11105070616480c700de01b40318019036e02d46af847b0382042c6b88d6107fa075c87d42c981ae01bc03680270126023c0488d671a5a357c1648369054d10860a38cf106ce0cf41ee9095286a01bc03685871ac610846a28d68884301b4037807104e635921eec447059d051e19e84470842051c1ee8367067a13dc036867d1a71110626384d488471a7c81c90b68843051c087842102ae213c087842102ae051c25c885f286a20ac07a81d9067a1114223836701ae01c4036846d089e110469f8db108f637c42118dc909ca339402491511b3d108e0ab82dd0845139619e83fd00da111c22280711b62043c0ab81d901ea12e42278d3f028e20ac247810906ce035c0318dc919ca45446cf8233002e1e5c22c444f80864822220c3dd06ce19f40a384f688430cf4223814707ba0d9c21084412382406a220c02900323e9c22093d28843108419e8445088e051c1ee836700da50d42728573089e34fc1138570889f19f422744e5888e479480d4421867a051c1ee810f08420d9a220c3e527e5108602191e5088e00a404f84210032107423c844108da03ac0478445091e035c038806d00c6009c80d8db10ae615b481f8df903ce0e1c1c080a3054e1bc49a98dbc888313ec33e867b20363e9c34c44218052006420e85270841051e014801908824f4427c8441028e027c210c0290032121420e4147867a043c1b383dd19e2110427c817f00e201b40a38d5d1b5634cc25c80951af610846a28da0884301b4038817f1b0e07640aa8109084243e40a244219af601b4038817f1b0e055406c80d701aa138c6d7842105be0b846d28db30d6615742b5869909ca0f241db442183b204240318566828f0d9c1ee8cf1088205fc036875b286a051c80d85871a8a36141398d88828f1104014801907ba1d6c20e810f067a33c427c9435090a13bc2b08445091e0554084806d028e138c2108715084602540488def1b0215ac0db8698884703d40ec810900c6108c3c7c31504211c56087833d06ce33c427c80f503b2055408480630e2a02542b3471580da35146e24421867a043c08483dd02aa33c422084f9091e11143ad84ef0052006420e814709c2139ca1a841100c60ba416e82eb08421c5412f880a88430cf4210846d090a111424787970f1e259441a806d0bd2222422c85e30586371241ac61b12f21fa23c7c6630ffe201440487a50dbe1dec30d85e90782135443c93811225051e07a81d90ac2018c41b897d028a1c440a387010e520b7410886dd0cd11d6e19e83dd097225cc27193f48b4311b420e44f9888200a400c841d08820d9c23c8d45088211ec678833d00e201b427c808f1a6634d42228d3f0b0e09cc69844f98882)) (q (ReplayFast.packedGroup 6 0x544c65555378346146a800cfbf0c2a4002a9ac0cb01920ee2a99c395078154c626384c5186154be7e38ddd04f23e42a90c64f2a421a7aa96c64f0ca22e929a6c4cb26994b56327853b09964b5434f49ad8d8a13bc4d6552b8c9e4372a94c381075e066c1ba552789de0d2aa1ec4c7287954961288e7a9bdb18f46f6552383460dd2a90d13909d553963ff87fd100e1e943d687d129c92076322881caa3f0e54521535ba6b61ff2760c207027a3b02a8ec6490c962e7aa8dc15506a51f7e19486510fbd54663a08774a85f455426048398c9620e2a14d42f0fe10ade14882b6a69b195c9a6531fa63e13629a6c13d2852140a3f3d34d0fcd545e1c49512aa2b030c3e2853eaa27193c265853b25aa42f2a88c6bf1d0e53dc2ab550f81621392a86c34b050d49161949244aa1718fc40f5509831e07328a8c12b0fe241cc3d39150aa0f193c3288a60aa0b35ec85dd0bb27e1540e327865115ad54062968531145153fe18992d90fa60e243f4945d1acd53f607f81d2a9f743149578336a9f309842d254f78d7e359c2558e86a85350a427554dd8946155a96ed4dd25b952160d19484a9eb4284a3052d38cb24b4aa79d23f087953c61308f7ca9df16240308258a07342dc81c86a0a4cb1924932534781be0bec9a354ed8956155a9a3c6c3268d53ae32e86b6a9d30c5453e54e7a85240b2a4fc5e90b8a17bca4f54e5a1a213aca71c1570ac95386187861aa9bf0c4c98c54dd8f721e9c22054db843e061aa6cc531215d535e294824ea9ab0e249bb54d3a962534602d81d0a99f132c295909ca99b104c98454cba8fa49d61bc927506e953263268c6aa98f00c401a84d2a64304ac99054b38c8252ca940c17f25014d869b08820a98b1f243f3431186220c1c06154c3861a186aa60c30d27c152fe066855ca97b104c84854bb865241caa5cc6cd0eff1dfc20b54b78a521ae2a5ac5290d6952ce19487f12142519a823d04725b952c60e681d101f602d2a57c01f006a1072a56c41320d552ae3119308a4d349cc3a983350c56189493454a99942104c63e54a78bb2162236ec3130db9529620c858ea94717a433254a18ca21a82a4fc30f28d1527618782b687bb19441ee549b8652192c1a15499861a0f02a4bc6c306995256087884ca9273f4c1398f9e804702640119482a9233d2c2b19020a91f51f41b945bd886a16f2a22cf89288a374aa46c64528992c1e25b84b9160d522e25184a527e55226a448b410a562ce2a44c5310a5a2cc2a43cb1b0a562c62a42c38128ea0dd40f781cc9bdf18f46f7548386ea0ddc04d947ca903026404d8376a8ff12ac832547d865e0cc401b547b8132025c0e852c7812a4b1aa3cc64b0c922da2839c64120e54f069e09470a8ef0e9c1f65475839a074407d8230a4e720249395473862a2dc2969c6bf25a543ce09890f3041951c636183a70d711a162eb8684a8df4f7c350546d983e48dc5c5546b8a765012a34d2d7227d519e1288334a8cb16fc2dd9463895210d29e8d3d10b1d4e36265938ca8c309449f854318d1650c2a2fc49b235151762f6861aa8b70e2482854298f621ee29f9c6bf27e53ab61be8ead0d8650a2a2cc7410ffd42268448668a8af132c2805455872a1a8aa29cbad187e0e5466c54518a7614b4663544f86524cda9e9c64527a5513632386491995199631e8664a897425c85b5449824e4d02a23d06f0b79510e32093e2a8830e5482846dd8dba198aa1fc39523e950f62658caaa1af149c86b543b8c7e1f4aa1cc1b905a950de09584d6a86b04ac9cc542d8ea650b2a19c63f208d50c6263930890730ca43f98838a85f4284a16c625066950ae2718e16a8530e9c69a541d84e63812a0dc5310d3d50660d283af0a2e18d435c541384c2169aa08c261084e3dea444c7b30f52193c26285311111503e126858aa64f13149939340a817144c31d53098c7e4c22a04c63f2812204273dce7b206550263d493b8a6434c849dc53f5a0662b729f9c6590d694fc619483349abf14841c08d5ea7d3103431d4ced99da1a429f2c37d24f14f8e4a88690a7ab043c462532386060b426fcd3231bf14f4e3248c38a7a3093419a53c589a2069c28b53c18c6e35c29dec7510ea61ea4348862909b14eee3209268a19314c486453b78a624b2269acd350d714e8e5ca839519654e861a681829cf70ca49dd4e539ca6186473d539d8cb617029ccd089216d4e4619390f4a71b14ec280538b81ba0ee29c1c38324f14dde35f8e86a6df043c4a05353821e24fa486c10f12194c4631e864111654bf617c92f783ea0eda979c18f24d54bc60198021026d4a1698f84d4a4ff0ca419c524582560cda8b9d173216d199e0958666a47b1d2c3188334a46f19441ca86a0a45b084c070522b8d861ad2906c68d0c824c428fcd04724b5476632e85c0a383090c2c54fcb8b8a42bc7e58822a37f17149c1519fa1761a828ccc5cf0cc5456e126858e9bf342dc3ff874b0f4a37e28a8c63109ad451e126910d8822163a87ad3bb0cd13ab61d38eaca157175c85550e38bae162285cd27b09b142be32693e4a157196c2dc50a995ea0e5456850959e56158c7e05089a8361ffa842c4c726dd40c6263936f0c8a40c2444c4d5087e13a2441c883111141ae263925b21561352834c53b1989411695783c6a06342a4331501b86320b5a756c6c31d59) (q (ReplayFast.packedGroup 6 0x4fc45ad8b5916c240c45aa44f9869a13e4592831515fe2c1457e903115f11a7e2f180290df2266c34f4fb189a2145a6edc5e70cc932ae331913f2899266e059936d08c60bd419180c9044a376a37cc38705aa0b4405491b08d3f00a41d983870a4a1a6492085e3094a093412a8257069a1a7c2c4840508d63cac4cd8cab0bfe441437c90291f6140f61c591f4a05319042e8874d1f5e47d41c58395180d3ebe5dd8b8f1f5e2d7a3a6c641184231345e585e70d121d327d8cfa70ba22bc45818b21169a3ebe346838f0bce414237cc2a91f1a3ec47f08fc304720ba416688ad1cb61be46eb4f2b894a027431a84d1006e035c9df860899570e1c18182d30152178c25280290a4a490434c825504ae1a7c2c4840508d60d344cd85ff220a416c6558d5d84f60a146d14cab9f1a09e46eb4b39959e0e6c571469f894a027434f8469167218d4268803700e201cc06b810f0c124d4c4a088c511d60e6c81e4b3988d21494252809d133617fc2d4863b06664ed4012928e93371494252809d0c12035c01b81a10a2e15bc32f93b50c751a7e252846b00661034199863b0b52197a27ccfab1ef23ee4787835915de098456642978bce4cc2014c387053e177c34f8029034614846ae8d7906ed00a614b829f0bbe178c252899b08d6103420285890b86163c014809d070e13e42fd95392a7a02a4169830316720c9c12685ed195612e458384b716ea3cac62b4f39a28a40a2655c68b064e314c6558b8b193a3cae8149145066932ae32085e72631314e58784b316392ce659c84b70972314a59ccc71128f12cc64a44f9852e0a7c2ef85e3094a266c23584050b12163c01484f920a61a7c04e8b391956438c278894699570e1c30491df019654b41bb49478b8609342f68387069a3ce434592b319560b4c17a88ad20aa0c8c2c980c901c6040ca9a855b06ee06d44a34cab870e02a40dc8377242251447fe4b39852e1a7c14f85df0bc612944cd846b080a16242c78021070e1a6436590e30cee19e4671860920aa032c2b9d05b28890a5e14f85df0bc612944cd846b080a16242e1858f005213e434f809d08aa17b41c3852524821a643608297059a0bd494781cf031e093479c868b25664b54aa28cab295a31b214bc69f133613e414f85e30bbe129423584050b1e16241c3852524821a647d783270d8209341fa8029006a414c04e82a905a602a414b85730ad63ce4345834d0b8617b49598b391e563eec7de8fab1f8207740358093087e123c07a853b085a444c88a82d905c644147bc4b398a4a17b4a398b250ca22ce4070819b06ee07341c4812726c21a8259cc5ed06020ddc0c78b38a56732f46538c4d0c7e179c885c31526313ce6a298c3f167e2eb418a91f4852f0d3414b4b39a5aa0c5461b4b25862a2c0a4cdc69f053e178c04e85df070e02cc2938fd126da118416a82f504aa0c8c0638103006e067c0e744f98d3e0a7c2ef85e3094a027422a85ed070e11ac01484050b1e162412685c309f2149434c86c11f5e0c9c5928303059a0bd49479257039e049c0c786690ffe1d2c3db833913362ce428487e515f60e5456b4b399672132c2834b25853e177c34f85e3094a11ac2028589070e13e429286991f5e0c9c360858f0cc20d341268029013a115415482d301520a5c2b9829f070e2c9479c4faf870e420c1b9819b223d2c962e186690ffe1e943a585250bda2c941bb81cd0712049c3f283391f5e2c8c8858b14964b170c33487ff0f6e063c0cd925b01c217fca468faf0a122c9499f8b929f5f43d45974f398b8617b414f83871f5e03840cd908306ee0c9c1c487e51e713ebe2e1830106e60c9ca2f85e71e823ce687a8b40852f158495983770336038416c83571f7e3ebc79c82970e721c92959c30124224a3c2bb4f3986ee3f740d68f39077e03cc0ed820e89f30a7c2f185df094a11ac202858f0d3e16242e1824d081a008401484550bda0e1c27c80a905a60c0c95985fb0cd21ffc402874b0e6e1b7ca9e83270c36179c19a8ad320522c7aa9ec37328db1abc31d52b3870e02a416983030b8617b4a9a837306ee0c9c0c7899b2566186ca3685e718b612e4650546da27e213c29687fd206e179ca3652b38fd21fac3db88012566141a4cdc99b0bce517e87a8b1a933718f4a3492691681251e4cd89471fe63fa47fe945f1ba513e634f829f0bbe178c252809d070e13e4a9cc60301c20ebca9e44f98cc20d342e185ed070e1b2c948952d06ee0e2418083b909f20c8c0f782d320b6071c27887e5030a251c4f78e7b13b554b61c3819b03720384a01c2f505a51a7e14f85df0bc60274a9d94032a7254ec14f85e30bbe12946588387013a11542f6954108d600a4a9f83a306ee063c0cd80e1062e0b4c0dc93832a8650f428387bd104e551434f84b719bd1a7ea9694510d3d551664992d5194d550e66884b7193154e614f85e30bbe129465895390c6e02741c380b30a4e3f449b6846105aa41fca3e9055277e161c2445541853e178c2ef84a5013a11ac01484050b120a7c1c38cb107460ddc0cd80e10bfe0e9633085d887470e8c1d2540399620e1c0d185211aba0ddc83f9403242154fe30183a701c254f60cd8376aa7714949c05539813a0e1c84183730336068c1d180e1005211ac9cd83d726d932c61c380a906320b4a655cb9b197a30b41ca8cb1197a) (ReplayFast.packedGroup 6 0x5732674c06f00da13d44b58f2521a11b66095895889bb226cae886430cba1374468897706524fdc2e59315068d137632e889b126e574431e86430a5e137446e8329206a1ffc3fe874b0eaa0d1c36c84c512c11b6667487ad021e13b41ff87d7080210bc36c878699d301bc0368ce889bb574444d864309ba42dc3fe87552bc60ca41308346abc7190c85b87fd0f5a13b421388c499d333a413a833489bb1974039807100de131426e93ff1d9957861968342abbf17b42114f5f8b3e3d7aaeec81d067e4d6c81a55d780de0cfc76f55d1abae42f6ae890bd11c219744d2807300e209842788f98a83f01bc0368f25824e507a74bc07300da01c46d4817902fe3a5c79295db825a576607691258416449403f55d7aba225f485e865d134a109c49f55d59b8236ba85ed5d112fa259449b80d901aa15744d795c509e201c40378f9f1de642f44138889127d574e49b95c501b203542ae8965004a0064432813709ea04ac75a50bd8c8642f419f88e0a1ef0bb42b2849301ea076c87b55d1926e573c127499f926e267c298852d12dd573e32c95cd821e571aae5c86b0a62215aae4c2611f31571e4978531128157164d7853112f9570e468853111c9570691b9319212556fe03980711f0a138c7c54e858d1a0cac3eb4d419cfa01bc0368e8504fa3502986d30d0cc556f62718802ab770cb41c58342ab73093414882d0ab6f25e43ff527786fe49da84ac07300e2425249bc10f126d54de1fb93c89aa7010c6a94fcd82ae3f32a3bc6c328ed40a605990289b771484a9b4d2f8d9234ba43cc1fd10f110861bf842081d303a46dd45798d8a15e26d2c0e71b493a1e35f8e869f6314847d84bfb8d122fea09dc067027544260339108a55b0e14956439d83b60e72a12c067284934b632d8d2c9f9b0764ab14dc1889a010403f480382b6370422390791006004c0028fccab6b014c8665045a08a44daad9c319062e0382ad0c6c10a3a5682ad8c05f24753a1e32c86b506023a1aad7d08f276956b638387710bf1181e32e86070d6d56ae31f90beab53017c20e514da29a198aad3c3eb2b4b0bd497655a387560ea407055a18a9215eaa3bc37d28ed3a9e7538dd302b23b72acfc52d0fc5406e054901aab3b177c6b185c0ab3755cc18f5599932e1202092c6350c6e0492011c381019e03441dc8022ab2f03e405a5595810a074a4eec38f13b9564e0fe83b6ab23221c0f781f5039d563e12a858aab1b07ac81d558b83a6073c08a9152aabb5574626558983de07229f7cf8104ea372a8cfc037033e520a744c38f233e44d26a6ce891b164fbc6a655878d1a2bca5fdc68b0d1a2feaac2c259278d560e14891faab03094459f4f5b8d2a074a71ecfab1c7a3d6a7aac09d1ea955fe0fe8374aafb0e541c78a56aaf70e3c1ae557987162b827d8c1a11f6155de2ae8518aaeb049c844557385de0bd42ef557185de0a9aab7c0cb054d55362c5954d2adb01842c4556b8ac63cb26d9c0471b6553be12294eeaad307ccab3c11b029955960fa903a9e3300c478c4f55880a00da745c63d1ea936466c88e8b1aae056c7415563821205126c8cd911ae605747614d9182ae05646c8440d881a11aa7d3c6411f4d558617e826aaabf06b40d9818ca53b194494e52fb89c64beaaaecc0707162eeaaadcf49201a0efc7e95549833a145a9b0d3612a9155661c78b50aaaf00f403f53eb84a2402a9e3d3eb1b364f1c7a9555584a20a22aa9c11f0c75554606580c9076d553e22284511b9d55362f191750b1555062208ab8a7d755049f544f989f2177aaa5c2ff04d540e6322903888471914211554997960e6c5b855479f123da413a8dd2aa8b0e3c85e915d06bd32fe26a8441098a32faaa1cf8b1f8209e46ea554184fe09cc6d1499f933e26442958980aa7f132c29d90ceaa7b375c7e182791f1954e60bb81c8aa5b2fbc89a8b2eaa0302cc9a554ad8bce37c63208df0a8e70e3c1ca8b56a8bf274c29d89d0a8a70e3c1ad544d8716280a515d501146214ec5154a2f946e14ac51753eb9ef24f1c6df53bf866644ca37ec06b0df94ed602f813697832f041cd8b66a6c30e541c78b5ea67f2e745f7902f185d4c663ac8822a5ab149492052b38bce2f72916c117023218ea864c12b219147b606680dd046142ee091863aa12b175c9f55031843a48b26aecd5d1ef209f46df50298a4e121a7d7c5210a293cae195832916b523fe47f853111f11d3699d913e8df342ec91b469f84c2424a27cc4f90b1609542c480610bc6101434f84a5013a0e1c37c85211e561a64365874d0a42196c2ff93bf0c7600dc08b93b50242074428b81f1240d1d3634f85e309f216242c5806104aa1be429084051e56129404e860901ae036c01b81a10e99266e18a93e08df31014252809d070e11ac9d3852726da0bd419180c7020600dc9558115039d13e637c869f0bc612942c384f921c616a401483870d961a6429385e30a4211ac0198255081a4d3a27cc5e3094a182412b82550d3e178c252809d01ae032c06d82f505fe0c0427c852108d200dc0d084d10e9b157428b44f9870e0b4c9b685e308aa00a4235855b0066103427c457384721c0a27cd03b04ae09542e183330c76190c27c86710ce615ca27cd36d049a1b2c1a691ed038613e4320899b0e9a0c5484a8f791f5e2c961308cda9337198c3ff874b226a))))) (q (q (q (ReplayFast.packedGroup 6 0xf0c19f827f1b0d20e6470893701aa031c0378838912708d485e485b8a5e093c11a84dd067a036406a855d10b6218e4d780d701aa01c447083b91f25216e06c80d50aba14bc1278235135e137419e80d700da23841dc839527c209e46ef4841846a14bc127897c8a5f08d449b852f2b9e25f241cc86504620d3c760452f8a5e08d449b95c509ba19744d28635069a238449b852b131a14a406b80d500e601c403788411db63e1419f8839252a0ec2420c07100de138c1308eca8da301cc0378ff309c63b72297d5cf126d0cf649b8923049e19644928531122d08d626e8235112e190c48b88c11cf6093485b87ff0f4a57944894235867a24dc3218841216e1ffc3a587a5046a14ac46893f1049a25648868440846b08d419e8937108214bc3688643216e20243bd87ff0e96198426e88d506524fc499b824d024e0d34038806f00da060c0ff83c710630c0c9e346d190b614ac42b452f8c8624dc85b88090ef6198426e80d5018e01c40368155040e08c41e3834f1b1609e479142358a42190c49b8841216e1ffc3af833d0a5218d428b818f1126077410482350a5e25dc1c588fe8a5f137419e88410c6a14a428b818f1126077449b8207041208d433080d701aa14bc1a79295076221141c588388a5f24dc19e88410c86137431a85290a2e063c44981dd041208d41949337024e07fc330806f00da4e8211ac9370c6a14a432190b70ffe1d7c418874b0c7a018c468852f0a6222a494a88bd1196218c346832b11fe44d41c6926b098a04a40969115046a1fcc2c086d092ef4a5447c48a991ca197446e48938c8642dc404877b280d210619e8529126e18d444790330ffe1d7c452852b115221041c592951125212631b86350a2e1a5c1ba4841a52a14844498517065a4e1a41cc07300de3b5c2718fda81ef20243bd820901ee0f1a266c109099a13aa19ec9370c8642dc40387d110921ffc3d2833d09ba20e4450866100de01b442090d0907324dc321884909ba0cf485b88070fa2218c093866100de01b441c4863a16e1ffc3d290d1266e0ca44654849926e0cf426e8643216e201c3e8866100de01b445288d106524cdc420c127107315940ff93a08fb7245c1ca88d0867b13743ed833d0d36031c06a82310cc20364037806d0aba0d3c76f901d1ba91f6e19e84dd109220741ca8840867b198426e833d069e1f6c75f88568fb70cf43218127114a513c468433d867a137406380d50462198449b80d9069e1f6c492855d10d6081c79d47db8c8624dc33084dd216e1ff43aa834f018e0354118863700e6197441c883f1092218c42087db06521ab43589337024e25dc422838b2b763f8c2cf8fda92ef1484a4248398cba190c33090b70ffa1d543ff874b069e18dc037806d27da049c41c87db226e1ac44bb88bd034626261c0837492ef0ca409e8339068e09d46b5483980de225c760888e867b137406380d5046224dc330864301b201bc2ab833d0cba0d3c3ed888f1dbe04f441f47db8c7a01cc038806f00da348476f8ff51f16375479d84e102b6218c420859d10710cf6492886b216e081c84b423da16e1ff43d687ff0f6e1e9431e8063130225ac4c890d1098a512c345902d22d604b441c84eb09d203d40ec83fd092a1f6c11e825f06792406038806f1f3e0cfc779462d8ebe23fa26ec62d09ba24dcae8936f1d7a24044b7c10f125d2406330865f0b260ef432190b70db313143ff87fd100e53943d290370f5a1f44444909121aa5014274856507ee076c24e80f50416440c217462d81b2035431685570ccf1b0ca0a462daba224dc44d86c309ba18b4a0a83850c86197485b88070fa21ff43aa87ff0cce0e24357856501ea1b6448087b70ebe234445e902d23f6115414885e492031a2c3d687550f6e1d7c3a5863d00c60ca41a1834504c225dc48084cb205a45ac89b913523f613a41ff83fd092a0124171833c91eb01cc0368de90b3e37ea36cc8d521622622333c0d5004a40ec0378ebb0d86190c32e90b7100e1f443ff87a50e9619841de856503fe03d41f6810f06a2055436c8667120222f447a826121a204b43ed4667821e44dc89a824d00921f6c88686668fb701c403691251b5d1b66087807300e201b44ac896f27ee110425b8daf2a6e3e6a333d3f721224ffa316c6c309ba5744321893706fa0e9c69a86bb074e0df436180c7216e201c3e8856503fe0fbc14f921c89bb226c49b95d109ba1b64333862d0c86197485b87ff0f4a1d2c29585290fb6262498a8901226a258474bc24d2bc91f6e08784e30a56199c36181e70a5224b43ed8e969063354494a88309d2f505446a47db821e05541de807300e21f6c1308e971f311f6e13095be8c5b0554361865d0c86234419490b70ffe20143fe87a50fb61d5431689588223044408484d68c5b043c468897703ce14a49fb85cb06860e2435d85ed0b4e169424d862d0802135c216907b2ac5199e36183851d1e199c468852b11a9199e3618643070a3a3caf1885712de199c4ac55e38a5604f442d48ff86560d7236cc4dd03ce226c49b95d10c86267caf389812bc623fc19595e92b961b6499b55e9865613f43218155216e4cdc3ff81092ac61d7c387871b03261fd446855e7926e14c4ae8889b206a1ffc3a587a52bc6242489a824d12d657968869090abc7267c29493158c6a4a5226ec93709ba) (ReplayFast.packedGroup 6 0x1cc0378ec309c63d0a07bd0350ffe1d2c3d291351d2e214a031c0f7111e03dc49b80d901aa157412f833d116e018c81a87fd206e0ffc11a4063a06a1ff481b86a30a62108c176882d0f5a1ffc3d2864900e201b40318155114213148689091289613ac27484cd03b203d4247911522121bacaee95d481ef08f4026817104be0cf407b89370a5e239481a86610a62108c2f6919309b914be11e804d02e2097c19e866109ea03dc06c80d50aba24dc0aa817902fe239429895df021e01c4037806d0a62108c2cd8ed11e4e36bc2978e9a8b3701cc037859f11ea3d147778eb10a5f03b4405803d18fd08f6026825f067a24dc81a87fd206e192431e80d901aa1574039806f065208f434485310d46515421185ed09ba14bc19f859f1ddd14be039807100de3e6c768859b09c21f5a26ec5310c921b6403980710b8225821ffd17d04bd08f6026817104be0cf407b866107fe21ac0bc817f069a25ac0878649077a0e1426e890927b2036406a855d126e267c11e44dda06a1ffc3d2909108221d2c200d15b22690ffe330815509e903de49b90350ffa40dc3ff87a50cc2036406a855d01ee0ffc11a8ce887ff03dc49b90350ffe1e9433080d901aa1574674807300e214c42118ff51f1617b47af85c111b903de49b90350ffa192431e80d901aa1574039807100de018c20095c3105e23944608d210846207476f8ff51f1603dc176849d072e13847af83ff2379100649b90350ffa40dc3ff874b0c9201c4037806d065208d449293f1266e09340938ebf10d6060c0ff883122e508d60388531046a1a8a19ec25f114a0cf4093898111621ffc3a5934111a10cf60b8825f114a0cf42008981122e22c4404877b021e20dc49b807300e201bc036806302aa25646fc8129025a137429b85350fb60f0c81c83c104120b84380911522261bac03f8d651b6a35ba26ec8b10ffa40dc6bd88d0867b05c412f8837130224dc03183bd067a10040aa88b10846207440387d121ed100633084f4867b260433080d901aa15744cf84f50c8a256420084dd11621ffc3af833d0a42087c8ce44dd898642dc3ff87a524c61352200c6450b86198c3ff875f0a42087c1c281cd031e068c46887f511f10cf60c788d10fea25da12fc96f126e097c45988b70a62093a12fc33d04be05c4026893700e601c403786410802195c194813d09ba093c298896b098a04ac9dc8e7f19ee3a0473e87a30cfa1f5c2ce85bf1355137612f8401027a036406a855d126e01bcae291791dbd100612f81552ba624dcae1824e867b4f2c12fc17101b203542ae893709ba097c19e824f262223840bc812712ca26bc319929f08020cfcadf433dab9a24da12fc4dd02e2036406a855d126e14bc087825f2b8e093a12fc17f00e601c4037806d00c64c444d795c5107622cc4b2833d04be248c36988e12a0a09cc9f046d390c6248a12fc4011076043c039807100da018c1de88e10282097c19f8daf2bb63a6a12fc13f0652131494f812d04bd1006262864f00e601c4037806d09d654846ba8ed11dde1ebc24e859f01da1e948d4909084bf0504aec8de91b5e05043278689067e097c12d86a3104203d424787f3080243ea19ecd931d1a3c9c7a28ec5007a04a419e452f89ba036406a855d126e01bc036818303fe14bc98895c512ca18ce4d7864f1076018c26285650f9a1f3c3d287b12122434427584e90096507c2668923067a218a297c9372b9a093a26ec633126d05c606c80d50aba24dc0b884dd0a5d18ce43295cb049d14be037806d03123a9cae58ffc89bb05c406c80d50aba24dc039807100de4dbc34484dd0c7a191445887fd206e25bc29886a327f6405c7cf8ef31d6a240417484e11ebe04240f2815902860ffc8f844dda6de05c406c80d50aba0134037806d09ba22944be89590c66215c0958e830a5e3642319c0d701aa031c038806d24da0c8c1dc87db2a5d14be06a80c700e2215c118812b07a23aac6ec8e9889bb24dc039807100de01b40318531049e4fec80b8f9f1de63ad4693883b007a05640848865030a07fc4b2833d89c2193c29886890aca1f343e587a5206e0ffc84886a307ee1b4c928417182e2260445b8127009a009400c896b026e43443d587a90ea6201c4c080d901aa157406b913712120e0481a89af049e49b44cf83b9252a09960d182638c720dd20b8c0d901aa157449b8071004a0064013813702aa05c429893fb1f3e043c13c82751fa63dcc12c82a9059a20347394171804a006409b8937024e0134452895904c614dc29a8df92b8a49b40aa80d701aa01cc038806d04ca05c408788d107721f6c79f90091f22377412f80ed0df9099606b80d507721f6c7ee4263849e37e44be4235abae3e2a026c4dd126e08d419e852f049e4c44459884110b62384449883912ca01340ff8565112e1f32026c24f0c8624dc19e865d134a23841948965098a0554214842b107601c403680630faa080c10488970eae1ebc45e826309d604fc0264263849e238441d86430c6e036406a807100da018cadd8343120a0e241c8838111521e441ba898d0aae1b9c0c78daf1b824b72026c32904ca098c2ce90fb0c661f640268950915318dc31a88a8917b18dc31a868b0d1a263448288a983464a541c09266912f1d2c3d28e9727e11f5626285650f9a1f3c3ea874b0f621dec9f884eb078e)) (q (ReplayFast.packedGroup 6 0x1e4498a82e71c1a47f470d5387806a033421e536b891a123c9b4ce13132e38429b0c3cf1af14d5e0aa815b029a37f2758c1fd0d66176c758855ea6a3164c304533780da04040705325857e0c72991c1db05be1e4298ac09305ca445295fd133257d4c4630c8e18a4cf49bc07a81ff07fa01ac24680951e76382445292670f2a44540ea81db03ba07640eb8e0d1c2e37f46ff848d0c2a386c22e84fd0352265493dc38124ad3cee70a8f3b1c15461e8c38210a4cf12341fe9113085e164c29780f500d60254452927b1c2e07742b184e30f22030c6fe8e150f321f140b692672ad2185406580cd1bfe386c30484ff0d36150293dd27b03b2075c6fe8dff21ee55a296ed191225949ee452806b012a123407a86ff0f261e4470a9191225a380c9648e1124f615849d8808b1c1e032406692d9a49620d2964d2030b66507293dc48d0f324ec470792db087e1302452c2d905b60b741708e071c0a229470d526f887e383c02a926d9c2a46440445267891e130429792db09c60b3c87b8dfca4c70f3c705525982a637f2140ce0305023822923c435019a416a919d2112855488e1398e02a3e3362470a51e387c2382a8efc6151c3546f630c8e08a33b381c95b8dfea32738548c8c1811c1545f68928e0aa2e709fc701516d82de3852892d12502ce38040eb92b91bfd44960ea8150a207040487dc08b21ef05ac70550f3830244b286ac5a90c75432e1c380a903a53016a4c92af28cd2ee621f84471bc5244e4898c0507162ee285ec913072a0e3c5ae4a6da14e2964536839b1519429eabe8a6b071629ea506c9dd289a28324eec9dd13dd41ee9b0955ca0732db41cd8bc6a03b1484aa444818a4e120280bc47508de384a804c10922113f76072916c9aab35543cd414583be41e438f872b028a48cc0c94fd38e025094009c013085909de13b8f6d1f1a09d46eb42779fa609f413b8d9a9fa73d4c1418da29f2719fca9386809f233c8c7c58ecb1f0a368c24895bc9d833574a9e49dd93ba277a75dc4c724de14026ccc38f072a2d6a2adc55b1d8203824c6c98d1f263aec7c8898d1f263aec6cc4f9b872a5562617cb9d17de0e2c6174bf597ea2e9c1c58c389f272634140828304ee36827c8c27b1b2d3d7e2f582ba9eb31a243468bda9e8b193ca644f3f821a1bd437886f70e221c643959101232206424afc44712bd3cee0808f278302022a777c4790a1622da768c38f1ae93b1604e809b01320ddc1bd86970c72146a761c525239524064808d7a9d83034c067809d013255da75fd0d10c7e49ea2f2c09d01361792677c5e925b111262e1844919dd3aee13e828505063d42758c55d0a3a146a74cc39b103d3a5e391879708b93a3604d80991d070df41bb4d278cba349a740c03500660cca0d3c033053e0cc494385e3210612940d3846a82e311d40b84e7f8602177a73ec4a523bd39ce51d84b7144137ee22f85dc9bd31444832423b846608ec19a4ddf8c964c149f84ddd82060b5a517c0f11b8128ae5158a2f1479376632a94f89b6b4514aaa47c9874e53dc9bb8d6706fa1b0c6da45a58652195413094670b4a1f243a44db5ab4e51da6d7c5fb0bbd364e1c5902f07820a449914d87871635d634690509adf0bdc2e04d65878217b49ab4d278bf616e267bc5fb19ed348634587f099ef359c69693f299d312acad24bc98bf64fca4d7c4631ac126ae25584a30bb926960fb957e933f19742fd85ba93230984af0498d931a4f6c6cf498d931a09e413a8f62931b3d6413f8f7e93030194033806b1add25f62b1820e92ef019407782db018525ae01a802d004e007c1c0948e92cb14b4a02496182120764879495987f211644a8d3af082d2496027959686b70e6c196835a9247502c1bc49178c7e19044e7491398962f241cd8b6e9213195413095ba920b40bc1c590ca92034f749b548f98b7e182247ac03302a523969a880e091c300fc03f48dd8076028246ac10d032523462ff82a10bbd232e1c281ce91834c0415348bd894614449d248b789464e92459c1d902b65762452c2470b5a09aa450d3012135225e16f90ec912700ec03f435d865a0d72447c1fb02a121ae04980911c4d219601a8033277d218e0ab8e0a90b7011405148579f0a0cfc7ed4853870e4b52422c6c50afd21062eb858a85ef091c17b9104907f51d40f681cc9077014409b483981fe08c241bc151029e032491148319ede20be18a93de905b0bd48cd9054903b127c2fc48078a3a152428b47db85fe09ba3ebc12b27ad1f5693190908f9f128c23547cb8bde171499e46fd87121fa49b446d988d21452369c0611ea91b463e992c90eea14a4a6a83c28c6756dc458462d8b3e165c7fb459d8ca2429c3f1459b8386491a297c49507fa10b226ec10b03ae064a1ffc3d9079a1a6219ec1e723c505c626f9259101503de3168774809b25bc031804d067a03dc12786bf20be14a435c83ff049e24dc2b1817087ff035406393f881ef0ffc26e93d5027a219444d8329067a195c06c80d5018e08c41a786d11ffa155c99b80f7024e428a26ed3d507fe04f419e806300e203dc1d3835108473e2419f8fdc87ff0cf403783511db90cf69ea806309ea226ca4a813d0d7e013412785290d720e2432b810f06520d143ab87a5277224b212fd325226d08f61c494b681ef20fc43280f7108908d609b8d9082e3) (q (ReplayFast.packedGroup 6 0x47486a8609023a047ca364817a7ee45f424580cd045638341348e0500d2046c6ff80910e461c1c3cb85731c3618547049263064515ce24584a9095612947088e17102e384a115c2691c0a01a408d8dff01221c8c0f0822b27ee15cc24584a9095612943838e111c2e384c3cb881789fe205a2b9c22b04d2381408f811d005615cc86a8e1926d3075413d827d1c124cdc695457384564fdc08d8dff04d2381408f811d00664da49ff85731c254ffe019822b27fe4eb470893f7023637fc048872303c209a47028069023a047c9b487070f2e0ff40ea845d09fa18ec356855ea7ff08ac9fb811b1bfe024439181e104d238140348033023a047c9b487070f2e385ca028e1309fe11741fe93fea80b37fc2b9c0690bb615cc7035369a6d2385c24d93ffa75a38429fdce09279709e469553698c1245b6356863a84574fdc70d822b023637fc048872303c209a4702806925921c143f0803322da385c9b4859f087238429b4c69d0e4620728b6ce0b22da223a964c49d09324da2115ce1b04d23814034811b03aa4e1c32e81510926164c70d8dff03c20244391870501861f8438f872b0bf21a7470b89ab02aa0784083802500560754070855f0aba13f42b0822b032e38041c782108e470b6401891050e4549be6dc8e129d2f111c9378d2a8e4738141718e0705d23834964836f1d2e0bac70d81d50e46385c9d0c6b31d6213442af47239c0a0b8c70382eb1c36176c70982e91c1a4b241b78dff06ae3a5c060810709fe36e4391879708ba116c1fe92db25bb479c70852c99c0a0b7470481d500560b6474b82e91c1a009407082e31c0e00c484d831907613a5e70282e91c1a0b640ea92c907760bac70d84a51c2612a470883fd0956385c1718e0705d23834060810706ae0dbc6ff84ff1d2e36e2964c2eb0c02386a961d3f71b82383c899807f088e11447088e190b6610e2928c49305da445290cc0691c0e024c37387911c1645fe70681e51bfa07846ff811b03b638040ea8167029943ee2d589969e4f12a40ea82f526264cda6c2c5930b32439470c476d860204048bf476b8ed607a40ee8e0d1c02498c90c476b893a0b9c0498d850eda167c3b5476d81260b9c24e806b27ee1c1c3c687910dce111c0ea876c9b0b01ac9fb87070f1a1e44373844703aa164c3b6c7fb0862001c6fe807f02aa054214ac2e705291c0e2c987030ed7339c70247039e4e34ac2c9848f27ee01ac0ea859f1c3612ac17a905523fa1a6c706876b0f120384703809904721c0c6ff476b85d201bc6fe81e5067e382c6c293cf1c020ef40ad839f0ed61db438893cb01853c9e0ea91f11c024c4c9338e130946469c99b8e0505ea167c70d46139c1238643098e1a98ff50942164087a3fe31fc70c8021010e382470a92c925ba380a63fd1ff0812100c7078483202e112c8c98a0e83ab3c9c0ea90fb1c22037422693fa83ab07542468e1321f641bc70841d583aa3c9a123c021010507569618e0127ee091c70281d50122000c0058dff03e607d46fe8e0d02b631fc92841d5848e38149ff90fb1c22075470d85ab1c16439470a41d5a7ee43ec70882471c0a01a40ea80dd27420bac88a86eb1b824fea961d3f7048e38140ea91f103da07ac0f78d2b1bfa37fc9618e0d01220ba419f910904f2382c9d08e091b0a386a9fbc0f101ea4fda6aacd5509814ffe13e8e18a1f7091c70293ff1bfa07e470682e903aa07cc6ff809103da380407a806921f634ac223848f222a444ca03859f280a386aa03c42f04ea09f41fb8e031c32161c7075405a7fe37f41238e0503f207ec06e80db0b2616643048e1926ee176287dd3ff21f637f2907c43f241d4ffe24782471c0a07549ff8e0101ea50142718e1703fa07dc7068dff25860ba419f8091221205540ad8d2b0192022aa02d3ff1c02123c07a88031e4f34ac70a80c91e4e382a9ffc48f048e38148f881eb03e207bc6958dff1c2e383407884e3102943ee06490faa7f7479c70753f981e603bc9fbce0123e234aa919d0f70105091e06480db220a007c120824702aa020c69593a12466386a123c0db220a007c06482472326020a123cd2b0192036c88282411c0609fc70483231a56382c13f8e0907c20f3c1238e00a467380c141827f1c3248cc70453dba20a38129d0ce1502aa4e8470c91e51c154e860aa80db04fa38149d093db1bf94e860ad8e012742382a218c4e308614e8606d905926d718547044247848e386469580ed1c1a075406d806521ce0bdc1378e031c0e16cc2d68e111c36127498a86eb088e2382919c0c901b616b490e832304e20e0c16a4247848e34aa8c6c2bf063d091e8c682830482380a016cdfd00ea00b412385de805b0904701802d004e4dac2db93a1246638429b5c2471c0e09047018035005a009c9d68e1109c6385c70a84ab24221acc9b5876f02094fb60fc8152a7bf05540a18e1503b205fc70053dd8946385a9edd1050062053a9ecd1411c0546d608191b4a7af12341fc8458a797002c0a153bf85e238249d7c2ff23bd05260f28067067e003488a91230e5e0044133400d801600340a453a18b5a386406680c9019603149d08d2b266e46f29d0c5ad050638629c3c11d2aa54dae9b581011a5609d470280cb274238449c3826aa743040c70081011a56056c0ec809300ca038c223880309c6238470b86e70dd6) (ReplayFast.packedGroup 6 0x8ae95b91310d864e12006c00d1c0a065e0188816801b01e46fe800d067e065c706400d810e38441498e1b0b3e01e46fe81e709c61c8c08393f7001a448a0cbc33d1c02065c70480871c220a4c70d859f045614a408f8dff00f237f4391810703aa382c1e792b70772381c9f98093093a03b44568d2a893b079c271951b0e010cf60cb8e09010e38441498e1b0b3e1274115c0871c2201e46fe810705de0bcc7038e0d067e08ac19e449da7ee021c70882931c36167c0cb8e0900f237f42718723086705247068e0b079e455a149c1971c1201e46fe81e7010e3844271811f1bfe1c8c08381d505ea4fdc092912305260cfc7008e0d07aa067c1d84293832e38249fb80791bfa079c0438e1109c61c8c08387012246056c431833f1a561db4706419780f237f40f380871c22138c3918107003a4fe413c8d2b0c2a386c09287210e010496049809521fa381a08fc0871c2201e46fe80670e4602440ef81251c0a15cc704854327f2164c08f8e1709c6126c97d870702aa1e3421983f71c1e09e49d88d2a823f0a4c706802b0ae6382408f802503aa127470d818f010e3844019801d0d66065c24a88151c25065e24e8e1b05263834359802b0ae6382408f802503aa4fe42a280e100f237f40ef809100ce1c8c08386ff0e360eec1ab819709fa1cea309d0f31a550a4e2b98e09024a381403c8dfd067e0a4a2b9c49d1c36049470280791bfa077c04880871c221c8c08380250056075417a93f70a8a038499b81031a5638040ad848f1c164bec8848e17067e4d847064545893a386c03c8dfd03be02440438e1100ce1c8c24584a509561c1c7098e170f1a15122a1c49d1c3601e46fe81df0122021c70880670e4638249fc8d4b0e0e1e342a184a50956384c70b854587fa138c74b842c8a8738249fc80791bfa077c391809100ce352c38387c70dfe44740928e050ae6382c19f8e0d023e127470d818f00660074012802b03aa353c70b85451c0e184c0928e050472021c70880791bfa138c0ef872303aa1a6c2a1829906ae0ec41e885631c0115160438e1100f237f40ea818f093a386c704811f0ae60494702833f1c1a382c6a78e1709c64fe40ef87230122019c6a587070f8e1bfc38d81071b721a6c2a284ff21fb176c7094db983aa0eec2ed835724dd353e0158025006600743598d7907760f24a3e93a106f1352e03c8dfd024a38142b9833f1c1a382408f849d1c36063c0438e1100660074012802b03aa126c24a8e171c261acc40ac5db0c270eeca3e882a8ae7021c708848f1c120a4c70693f9093a386c03c8dfd03be02440438e110e46041c89184e323fa385a149c11f27f2127470d81251c0a01e46fe81df0122021c70880670e46009401581d50c261bfc382881505261e4c1f884e31c0e385c70a857301c2176c70983fd08ba13f439d85570d3615b41cf83bf1c01184e043848f1c21047e9fc849d1c36049470280791bfa077c0438e11020e075406f830105f638347038359023e0a4c0cb849b09fa385c301855e893b4dac24e81251c0a01e46fe82f31c1a0cfc9fb8612893b4fdc9b580791bfa049470286131c160cfc70680871c2212740ef87230122019c38287e10b3e07541e7940507711b5e8cb8e128c27021c708849d00f237f40ef87230122019c383878d0e0a1b5c0928e050b3e041c88485b984ce185400a82331c1210bc701807d20ba34aa092c125006209b21bdc6b30e7504960928e190b5a09a2149c0791bfa02440ef81070e46019c87e426985ee177a092c079010e063c2e1812505fe09a2092c1250b71021e6a78d2b052601e46fe80250056184c702833f1c1a021c0f381d91c2e38042538dab1a95021e03c8dfd0526184c7028e0b067e38346a78d2b010e0dec2c980670e4600cc00e8025005607546dc91031c120f3c1dc83b127ee1a6c32e947d04fa38642d5863b1c36048c6ff80912b59440e6a793ca9b730bcc6a5461386f600c42db85b32292184a6a7c033003a491a389c0cd0869021e00e87131a561c840434817a77e4412043c7131a56021c2488e168e430554044471389160dec015803103aa1c8406587131c320a1413e8e09234e3812390d1051c0a09f470c87138b56124c70d437b806610e2149d20b094e385c03c8dfd0916079c9fb81070e46128470980951c2a44240aa84a91c36382c30891e51c3108ae3898972823f1c841f8873f04720cfc149830d23a101e600e822b019601e470d82f51c120bfc08f8e0482cf05ac041411f84f248cc6954079902e08ac08d8dff0122047c08e87230c2a38241788e051a9e01e48818d2b04fa38640b390771c21059e7028069093a4fdc37f40799a9e08ac30a8e0905e23814034811b1bfe0bcc70682ef1c0e0d6408e837b102e024439192c90dfe36e4708859f2206382c69580ed00f238040b389fe9b7308ac06f80330879353e08d8dff0456185470482f31c1a0bbc703835905e2381411c8723223a0a6240bc22b01be046c6ff80250056075c0f08e011c1a47c46d582fd1a9e34aa21bc3571b7108ae015881704d2381408f811d00664da470c822b086e3842115c02b004a075440b80e101c608ac70682691c0a01a408d8dff01221c8c9ff8e1b0b3e185424e8e091b5638040eb8e0b0e0a0f3c3f09535280b1a6c2fc53ff805609a4702881726d238641158e0d023e)))) (q (q (ReplayFast.packedGroup 6 0x382414081491c0e0b8c9fb80871a5601941788093222a1cbc4b987050e7e1c1c3b8823904660bcc2fc829907363832178ce0b1c12484c8bf42958292381c11c82e3010e34ac70593f71c12049403280df0916129c2548e171c3608cc89281e71bf908ce04987050e7e08ca0a4c0871a5609d42194125824a384414081d5073e384c14a8e0701361e248d38e050a8601bc6fe80871a56052436d82e90a8905260ec81e502910a567088281010e34ac1cf8e13052a0bc470282e3093a1b6c8be8dfc85e304940ea807105e2239214ac39f1c26384414a914f1c090a5614080871a56465c3c3911d04720b8c36d91b11c16386c8bf829505e646121cfce11091e021c69593f7024a019400681d5013a469c702839f0a86381c19191b11c160bcc70d8e0d22fe4c543978813067e49622a1c1d5279e1e221cfc12503aa02748d38e051c220a041cf8e1b05ea03840378dfd093a176c703449d891e021c69593f700ca382c1e78e0d22fe0cfc98a872f12e50e7e24780871a56111c9fb828100ca00340ea82eb04ea380c70583e1079e380470681db0526381c90c9315222610bc003935700fd049670880df073e0c8c8d0848b0502021c695849d1c0a478c70080ed024a386c25584a50a86385c7099113012a36f42a2d2631c1904960438d2b05d609d47018e0b057e0f3c703917f0ed61b6c0924543810e34ac25286d6893b468434b82f722820b521cfc0df06463394705414982923832140c39f2362386c1408e050b3e38442c989971c26021c695849d21c2383a24ec4990082113480b8958873f0a047028593073e487418f8e1b05de167c70889970bc50e7e0cb82811c0a0c5c2c98e19010e34ac2ec839f1c22167c3818e1b04ea380c15f926326ee41541f8c4a50bc50e7e2c982811c0a07544cb849d094e0e7c2548e1a873f385c709848d012a4fdc1de80871a56019417592631c1a1a740f4870507e209841cf449d80e60384017843c8503164c6734197810e34ac13e828327b238120a4c3d51c01021e0cb85930a8a021c0a48e08810f021c9884197810e38642a1849d1c22021c70c82811c0a16640a4827b1c11052624e8e11032e386c0438e19262647c4700806d03aa0bd40a4832301c2384c1de93f7091e111425583fd1c2e10bc0ee85630f16444c395879d042213040aa82cf25b515160438e190a8704048de449d810e38640cb8e1b1e4e46f2219ce091c060a4e177918c8503021c70c8ce719c60a0212dc2e1222908ce18f82a9052904969ee8e12810f065c70d80871c221d6c010926c810f065c70d8f3b1c1222949fb91f11c0204946fe81d900ce123c70a823302aa218c9d8912d1c1e380c12d91152226021c08f8d851c09096e0498e0704e638142d682708467065c70d91f11c02499c70984a5024a37f400681d50466138c70b825b012237fc288855724f640ea12dd1f11c0204946fe93f71e763824452848f03b2019c88a91132326021c89692231c0908ce8f88e01024a37f49fb8f3b1c12229470a848f03b2096c1198fd284b73cec70488a5024a37f424791f11c0207649fb8e15001e31fc119c43f1c1e46449d841979e764daa0a4c4a505ea4cda092c00d03aa43dc0a6411f891e10fc8dd4087891e022c9d880890196383c00f843f07ee09ac2c9842e80f3339c2538e09087a00d4aa591de8057100c3ad4015a1ce45ca006c0871c22123c08f8e1b032e38140068e17004a00ac00a8e0123e233a49fd4015823e386c09293f7002a021c70880791bfa1c8c083801d03b2200c38087211a55047e0068e17023e4fdc00a80871c2201e46fe8723020e007401581d50c2a38240a48e0103b2200c69593370202128c0418e1302aa02543804149823e1854704801500f237f40cb8e0527ee1c8c0438e110b3e10ca08fc015032e38140438e1100f237f439193f7023e386c2cf81491c1a0bcc9b5411f802a065c70280791bfa1c8c083830105f6383470381e5067e46aa00ad3f7010e384403c8dfd1c2a065c702800d1c2e047c6ff8107004a00ac00a81d903ca05047008e0d23e215b419e8d2b0526386c709859f07fa08cc13c87fb1c121e2c97683d520f247b49ef8e0a846715b406f81a120c900561198e0d002a0bcc18091df1c11005600a81250a86386a00ac0791bfa065c70280151c1608cc7068e15023e37fc033872303aa1bfc88e825b093a38241e792b70762381c1ab916705520c7224ec27304f2184c7014015846638340068e17093a151470d812509561acc9a880148467021c70880791bfa065c70280670e46041c19f85451c36049437f9109002a10a40aa81971c0a01e46fe8067020e007412e86cf00ee0224695401580f237f439181072212055403391150e5e444c0cb8e05010e38441338015046610bc701807d225a34aa2a2c49d032e38140438e1100f237f40338723020e167c2a191152212444c39785b88a87021c70881971c0a167c2f6800d1c2e047c6ff80250056075404a87bb1c26128c28880e123b21cea24ec1971c0a003470b811f1bfe021c70881d501be127404980951c0e384c17d85111c36157c2cf91d90f75127624e8e090196065c70280791bfa1c8c083801d2212055413c80831a5512760cb8e05010e384403c8dfd00ce1c8c17a82ef1c36381c2cf809321de25ca19ec4ab0d661dba149c4a31bd1) (q (ReplayFast.packedGroup 6 0xdca8d3c68928853b1e0ee81e71d8d468609981c88c5b40143168f8ca33f532c1d95197a32e07228cec1c903a61484ab25197a76606a28c9c09305b64452720c093011e39028a2d145051d46462f3880ea31b1e1c2e040f7831e03da8c2c5d90b1526564ca83c295d71a2c3468aeaa2ff0e2c9138908a15b42b4282517d8c96434a8b9d305226d2f6e7cd8bdaa2cf03fc887423d8f9a1dd4103823d21893efe7b48fbf04e63e2211ec23d0ac94506075914081ef03dc1e1510da21a13528b1c6970d2a15d42bf852922c54596252846aa2c707fc480515186020eda1dac6970d2a0ed28a7c5ff0bb9450e330834ca28311c424690c6959b0e541c78acca26355e45794fe3871e1a24407881f22421894abd4f318c3218447984ed79f7218547f14ea19d423ccc0ab8ed685d30ba41728f76a25f04749f65125899614ec27446a387361a8a891c39b0fc5446e3258645174d251e25c89469e4f075c79351038bd2530a218c49b086143f6327941a92bf11144af4977812625da87bc0e710b5406e1c2901a8fbf1a243ef402381b6008a879c27925f143be23793d69127123c907486b82ee446a0a4c1ed029100be0728892803700bc00d46058d8218120f9c08f10d506a60f981a8a1d301b4ada47d98c7e1f6209dc43f027543361c0919ea12f190493450798c7a49ca823c63f27790e76079839c8fbf19043ef402387524d1a00dc01b004540762a99418a02f14849414fd398ce31dc2988c70890b41bc2424d458bba178c2548d449eb718f43208b3e8a8714442a14f3b80ba4332793c0e70419237615688dc87af07d496243cb87960f5c34c4bb99772509a17ec2fd04dd0f1634683c49d3311542404675836e19d2708c38b1c21384e2e68e129d2f160ca5c4e1b84460fca3c6c6c30f19264632a89909c3314c474c4e17a12e40d270ac65b215616fc266d1b90b1504be2628649216e512c3ff87fd0f4a1eb4868909109d6133402581d902ae04bc07a870b2285080610090c69c27195c21394129c230cb48594e0f8d9214942bf4e0da6b6198a705c5232395382696b86629c0f049ca844e038c8a42dc70188089c0b17a47454e038ef654ca700c5e90fe137fe1308f8e9bfb17a4a4e4de995ea25cc5684dc18bf617726dec5e30bba36e617d86089b0b024c8974d4f820608c26a5ce81247d34ae130813d068d33961d385fb1acd0ce6195833898ff3c8c765815b1b452da618a8fc2941b19dc34c49218c7e24823c6c78d0d71277636f945c932b43041a14973872a20c2472c64b0cc9232e1d3878d28e122961308f788fe71a3419687f28c4318849a285de90c719048a84815871e1a8a409c68928110eee18081fd0d66204c40a86b303fa0c04255855f03460eea401c48f1005205e0ec820c902b073c46593e69027148429289948b5b16b43ed46058cba153430286b48f1b1b0c1f683eb19d21ada3c5c09f055a38f23c3d23f08691dbe364927c8edb197435c476ba3a61ae23adc38b0736305a39dc497259d1cbe0e7805703991c8e02e805903a11c86a398b688e0b178c16a84a5274d152e2a5901c8e0700d415382fb0acd1b6e02380e7259a064a36bc36f10f9184e32090508b73174485b831522c90a2e2e890b722c60a2a2dbc387039916ce2f394cc8b632b0c25b8aa48b4f027425192ea8ae733042988cce8a8b1a5c1f6454383ee537224ec4270b4d0046038801088670ad41f8d1c706690e7e2f685de85e30a442ef429988aa17b42ee429582664aaa141d2b903910a060fe855c84cf0a7c2f1425b88c6178a124c68b0c7e411a0f4c49103d21e42119c30125dd0756079825a832f27745068395073627c2092c38507dd03063498f5a810f07d4ac4407981ea48c2016c05b1ea900561f88608801b03f416192e4801711ec981400786de4ad481d85212195001600280871a56001c70282dd05d20b8c13a8e091c1a381c7018e0b079e4c92003c0050182001c70682df032e3822003c0050182001a002c005091e384400a80cd019603142498e1b091a002c7098e0508124da48f98e188017123c70884910926385c70d85b700f1001600580051c0a001e0068dfd002a038c06580871a56441413790e91c0609fc1418e091c32040c2d98e011c2200b44014005801600346fe801501c603340438d2b00ca09e47048e0b02060f3c700815b03b207543c891150dce444c6e081251c1e001c002910904c21fec96e41d5812602448ce4125802a038c06680871a56370403f8e0f088e4b72005c00d1bfa005407180cd010e34ac0328e0d03ca049470481031c02056c0ea8e05067e09f413a8e190016380a0eac1251c1238340cbc0871a564504701803f002a339c0068dfd020638040ad81e501c60194141914905ee38641248e070b624c5437592c2824b021c695827f04f2049470182411c09049600a80cb010e34ac13c93da8023090495f400b80161e4488a91090dce1cbc00280111b8201fc1338e0f088e164c2ac8e10801700540068dfd01c6021c695800b0286161c83c8e0f0dda3702006c00d03aa054a00ac125002a381404393ca802b04949d78125010e0054695414982d20532092ce09032e386409281491c0a16cc67341499c12049403981d5052a0524249848d1c36384c17a809d01c1052614a8e09024a01cc0ea81491c360bd498980e08293) (ReplayFast.packedGroup 6 0x1aec2a780e101c6171418983ad021e198c17683930be21ffc40487070f221d043bd87a10e4a0f1c260846d0d1e17742ef93a508d60a4401982b902a611d467d813d0419154e345806d02824a1c54980c7181e196463a865d0aa631ca36ec68b00da05049438a93018e303c32c8c750cba31cc360854d0d76154e1c483ad8c3e171436e41418d8201b41a281410a9a48921a2c3ad0c061ada0a0c68b0aa631d40a083450d1617ec63985ed0b861a2c313c0c7181e2dec2fcc68f0c4e0c549318dd8868b1a2c3158d6d09de0d1463345a58b9216920a0c0190d16154c63a89350c564fcc6b38c670a9e038407181411ada13bc1a2cc5d14224c8458641418b861a2c5bd838918ce031c60783150d16031c6078933126218ac30f868f0d120f043bb87790eb21b7c1a283430c36050417584930e0e1dc413085f88aa71b0434585530b861714639876d8bf6489c69345538d16031c607806d0c3e198c404877b021e17b435b838907820c4c9438a92821f187c34580c7181e1a3c18a8e08818f0064036861f0d1e1a2c361837d074e3a34063810f0a92153c2a6855318ea1db435b85ed0bf6180c63980e10b8a38241178d328edb031c08785490aa61a2c03686370cba46c45bd8c7304e223642ec85a584c23432087c0c700da043c31b86ad1ae2150c2ee410f8d16043c2a98c75018e01b41d3837d0d86187c34786b70bda17ec2558c730b8a3824181906507dd154e345806d074e189c6728d67161a31cc2f68b7b0b9216942a8c0291525093e28f927c846b0a441cf410f80da0df406cc6c31d1d035e9bb868b18ea171463940c79a5e01b41d386c326ee1aec3b692e727824ae41be8d3504e201ce2788d291a46342c6928cff09c60cfc5bc406f8bf64e12036cf590d1a01b45de86c30d1650545e9406d8d1a2b94346807317b218ac037874b066a0944345868d17a614847ac86bf00da1a62037c68d00de2f547ac807317b21a2c5e988ef0eea031c2a8855301ae359c1c483c10d1a01bc5ea8f5900e62f6435f92670626413c53740d78032180c070926708c602ac9a540c78d1a3d640398bd90d7e1a2c5e9937707120f04189806d1d1d01be346807300de2f62039c68d179e18a430f868f212e42dc038c24d0ffe1e94886406f8d161a345e9851d1eb2152431591e509de27cc5e89321179d01b61c0838714dd018eac681d2809b1a2c824402782063c82012d38702990066063823500c60d24a4a8019018e08d40318349004a04dc026802700de01b41138d90809b018c08780c7046a0d24038806f004a006433e884d125a226c4b788c5026e04ac09e8d40804f08d41278529126e009c06380d901ae01c484a8f91021e4b0c49d807307aa4ddc4a08609118a40946ff4027818e08d40318349009a0064013823510a60962031d143018e08d4037806d1dba093c2948063021e4ddc1d3889b1d7a24bc4758f2504bd3e4611a80c70692013220ac3f708293c7e30f8629261908d69a98f1f02aa031c27b8235044e013211ac15500de01b4012801904693c7e78f925d018d3c7e063806f00da52544b784f1206a3af43ff84c50f4a135c093821f030901ce036807325b937ce7b98df304ea3e7a039c07300e201bc0368f1f04ea3c8c0768f909e3f3c7c2b18f6aa5bb362c2b18dd487bb09842e483dca4bb14941c2925ca59313143ec4edd89de3b728a1c0c7004a006409b804d044e4b22767c48f0859263627e846a927f138c767490d86524c8234fc38705a103562e28664818f043c8a1893f118a035c063807100da035434f832313191a7e08788c501aa226c194890d049a4fc484a874912761d5432a82610d3e0d0c4a083890cb21afc9bb8f9329ad035606a867d021e243406b80c700e20c8c18a909529e224ea8bec32922f94b6e1c380b305ad4b5e36094eaa287450c06a52cf83ba083276ec06f00da08840c5442388463b7206ad2cf2592049c06a9353113637e475e52cf83fe03549a9810f121a231444d903310121dec73d83c7049a0c0c96152c980de01b40c18d4d2929409603980710bda17bc9ce893a81ab4f5406b80d5204a0ee448680c706464b249b752cd8cb61a0a812c0d7018e0c8c35f865920be035481284ef049e14a43b5807100da006401380292b09409635f865920be0354037806d009a409496a94951a9a15b41c0876aa5930e5418a8fb8a58701c403693c6a57f17ec8ec4e978b023a5a941c639241649ee1528378a4e7017ca68526f853e0ddc0fe8699223e4a1a936c63b06e22302465c37d074e52044655269ab461e324afc5dd0bc60bec460491d923a257c6f5526789722f3625b8bcca173223c8c59376a08f411c19b862b0c6242e2931d4c50c35496613692478482162a919c4710ff148c62938488a38f52248e38b3aa44f41bc2ee4e35855638d2389c4030e25488e80a843f2031487634685e726cd38ae04780951c55103628684a308192da62e88b68a4331c3c3c08416a237192488d5155891a11c426091550149309e2658c26a42717bc4b251f3a3e6155a907c63b241713442678036a3e7157c36086b6a37346e413451f1a29e36f28f2c6c10ae9478e13384a5250d477e344868d180d474e14e85dea3a30dfc14f82d29a8f026c6a351278122449a8e3cb470a762cca8dec52d0a5631ba8ddd33b0cc546c61d391ab86fa))) (q (ReplayFast.packedGroup 6 0x7744be4d658d1a4d9a67fd48119fd35067f6843f1fed309e31a8d40984b13dc7ff432590121dec40286df0626359488142cd984e30920c5c2cd0649044e0c593ed031a044c0c550bd83ea447a4d2c1fb03f21ae20d2c1a5217a146431c89a4a17b069428d4913a17a244a834c647244927be09589ee8ae715cc29690689847308c1c58be6a4d34a041a8526387022534a9148b1916230e2912c6490c962e8a224c449088a112c6f0485ba416216a910c865083948463a487552125483e5978e7b1739482e31484d4a40f19243238b34a40b4eb490286b4a3cb10642c451b18bbe178c300846aa33f29bc0e9518d816648828a8c5bf080651921e9c5e90bce2a8a08cc11927690f261e483d2a2872bb41c78afea1eb09acaa5937297df1a345f750cd83ea4542851d12d2762164284ad4ef0b1541e60c49167030d412628e8698a06b0e149d95031819252fa4bcc9791041409620194628abb15740fb851aa03b0074057919c9f3f07f40704f91a26a4abc8af4f598bce348268fcd1f27753d5634490dc8e0f1c1c6274f3b896e315a792c3511ffd25860ab89609e43131c98f91369dbb148c2bf4ebd88d2177272acfd30a5a14ec6344e1b870e383e0598527039d37fe296881e8b3b04f429d859c9bf30c54a994bdb844e383a5dec5fd0bfe03823adcbdb16c62f6c3ad8bbc9bb317f49d484a10bb92f6e5ed838b1f362e0a462c8c50bb936ee5ec8c1507162e026d5c19b19f536460828ce89adf35bc238846f1ca935be7f384751cb1018e03181d09ac31ae4a3f86b69a8f118c6e04771870e1dc26a2c76b010e1ae241fd569107d350631c918c9a670e9c361947129da1ada00cc019250534a600c8d469a4f00649344d258032483a691c0192415232e00c88ca9a3b006479d4d0d8032467a685c0191a891f2600c87c887af00641eb45a78032169a016c01900591b4e00c86d284670064119455b8032156a67fc019291d33ee00c95b299d30064ad14c67803233a2632c019219929be00c903092df00647aa43a380320e8a4a6c01928f9250600c9482927700649bd478980321e2249bc01925d924d600c92c4926300646d5492f8032481a496c019251d23be00c921081c300640704037803200da475c52b1c2d231683785c091370f04148830326d9216e9848623266121362778221108921261c2852724f11e361c48cee8ee302cc16a476f80321e341d592692b66386a383c4b718bd1b662f394308bc30e0c1f942658c024fca039c37f24dd01c66bc85de80db178434480730d1631dc036807108c60992038c68900e601c436c4265870209946dd40718d1201cc3458c7700e2178403687070c72143c4c447078d1201cc3458c7700e201b42f080190a3a0e040d18dbb202e11a42b7872f290501c634480730d1631dc03689af0d1201cc3458c7700da01c436290168dbb55cc8b840718d1201cc632862b0c52320c36e92990b862c54334807121e91b76039868900da1a2c94a8c768bc31b740fe85e10d1201cc3458c770e0e17c49fe47078d1201cc2f086d98db231f236ec5e100da1a24345807318ee26bc63e868900e61b6625b8c5a8bc31b642f080730d121a2c63b851d00da1dbc9208d7906ca177a36cc6890d1601cc63b851d0bc21b143158c65162a15d463784ef26422862313c51d24811786344807318ca1a240398b150bc2320c3458c7700da37e4093901721460f6436545f1895615722f0c0730d12320c58a8c650d121a2c0398c7700da37e4093812b1432088485140d78702068c1bb407381ae01cc03686bf202d01ce03984d78cba17ec063c5dd0bbe41bc6b7407381ae01cc26b86a7018e1a5c74744d781ae17749fe83c6818f01cc3538699070201b2039c4d701ae01b406385e10d261a5c35c86bb1a6a09c442492e7257201ca2f0c0d70bc24ff42f845e18032035c03694a7018e135c98985e10d4a17c4944825b083618e4152920e8be3035c03693c5294e4c4ca5783ad00c246122f0c60325ce01b406b93c5203a1ae40a9863500e64a2497f826b295e163a26bc0d70a921b0428e806f018e253431a92890a2a0f1e2ec9374875b006490586d9006d043e1c092a0818f031c1a683c70712035c30f868f021e41e485b877b0ea61ffc1e187a503fe01b431586292146049c19b84d71611043e68f80d700da043c1d68d5f1ac213c42ed8140821f035c03686ab0d661524087855398f612fe25b8c58878f031c57a83c7018e30545b186290c3e42dc73d87ff049a1e948868c0a878f031c57a80c700da2d8c1c4862b0c3e0f1c19a87490eaa0d0c1308cf718250f1e128802914f90eb603688a901ad0e4e2fd928685730c7468841418a924af2087c51f08c617841b2869881af043c06b814127e601b46b383af0bba522c2ab410f8726050434580d718e2031c6078933126201b430f868f18ea043c33187ff10121d043bd928715260c4c8b083c1096e12bc25f81db05da1bfc2ef86f3052240ac42d82b887271a2c0a083ad152618441c943ada50e01b21c9c1410d16031c60782a906260c7468e41418d1617ec63985c90d1617ec63985ed0c4d035e34581410cba196463a83930bda1ab435780d7021d0e4e03683930546177a1c9c0190d1601b40a092871526031c607865918ea2dec32e8c7318ce1b042b08933126224d430f86dd0aa6) (q (ReplayFast.packedGroup 6 0x1c841a6831d278e423ca57805524a655bc98f4721a3b2198442d858f082218a42e88a9f070a192c2908e8f0d86198c3ff874b0ebe1e94a30872108222a745388aa709b6049c3fa818f29a51c8632586630ffe1d2ca3084b715421c828ecc66110b6163c20886290ba2476454fc64b0cc6513c3ff87a526a612dc54f8a9ca6a7550455551d9870214849b581a32b52534a42dc52524ba4d4a390ce8b158918a642d864b0ba251cca3a86630ffe1e94330834d0b1e10442c592cd09aa4244261862928ee0e1c01485d9211e52bc961833323b20ecc39093eea8ef1744a268deea8e7198492bc525069a162c966858f26a60e1c01492c31d86176484794af06664f1c27c9573004e003419192572b624e542d485dca6a70d342c592cd0b1e0c7484794af1f7e51cc9e3805502ee494c9a9931f01960e04153485ba4ba216ca3acb17096e2ca242dc58f0822192ca3a885b216d51d62c784110c96174433187ff0f4a42442f38b1894bb17a42f38a5c90b71ffc3d2885a991b32341ad8bdca8e70d449d893c6a8bb040416b544f8c964bb2550c5e70bd22a82a26c5e70bd22922a15cc7d09663282114c2190452505aa13d4170bb945b696688c5918a1762772c46327fa096c14e80371a463b94944812122d95096390875b084e244aa0fc75b09722fd2a0ec3a50b164b34462418d831a06240f68152874b0e942c5520ba4161f4aa0dc5ab20a6177275ecbbd1d7941263649048a7df4fbc7b254198bd2179c5384e0d8c92383286cd4c721b1505e98994049d5b150c7565413a80a1aeaa00c315280147662fd899f20ee4762a05c45f01c1231632e85fb118950262f48e08a80f1c8ca5854058c06180407053ff8d4e3af20c5c0590315170632e85fb27fe370482985c08c0f1b0c1d48606a8030c3c54553ff8bf609a21b0c36124b64fee14893f988aa178a915c65d0bf648ac6e053f78d8619742fd8dc100de1adc25183ab0aad48ae915907ea7cf128c6e053df88c6147c28c86a727f94f762f38b84a17f0e2c85f524784da4b3492353db88c6422a704c30f1c1148ae285922a9b231b0c6c883eea7b317a42f38aa48047008c97053d58bf63af281cd039133d4f3e2f494dea7971a2c34689fa890f4fa424353a98836163a9d0c63527424ea29e2c4a50d69103e2078036a787178c2ee860325c14f068d884050bc54be6135956125f14efe35285dca77b1f3c35a53bb854e426c06d80df0c0647cc35e518baaca40ec0fb86ba911f462c44786b8a76748b401b53af88ca287630085dc94272874509535b8d5a1f3c2ee48b7916e4d6a9d6c4f51ffd103e691840ea7534bdcac985169d7b177c04d8ebd006d4e8618082f90bbd4e762558dbca71712e44ac50399ac636ba5facbf51b3240e254fc441153d4e1e20c8036a70b1f4c34887750ece364a043c0b5010d4dee1b983b906e607d41bc536f81be09aa8a7ccef14150ed61da843a977f453c97085e296cb2d941cd8395177d2d965a9838f16c928ae1d98a2aa6ab4d546918516a6d7068c29084cf08d2146a9b4c0df27154d4e49295948e071c0c9a24bf59802311c1c58bb48c13032c06686088e432fd4390839b28e62f0a372c6890dc915ce2b99352a44717a45585011a446112c2229010881f11a42074c2f985e2f065e0838f072a2d52813c5e305f617722a9d0270aa54d9e6708cdb0a6233229b0c5cf1bdd40362228fda9457065c2aa8a2b20194d6e30086baa6af1a2c3468bf89997079c78b45738ae6335c2958ccaa6a715cc66e535182ee020a9a3c07d14354d1623085e291b323647ff533b910646246f14eeb9dd635da774c0c1233a0fba6b9cee91ae5378e6f1844b089a37d299bc4a92455284e50784b714253bae2268eea943b12e42598a1ca64741bc97385dca59b0bdc2d685dea29345246d14ff986020faa2cbc6c7259916562ca85970b323fe22cacf850b2a3e3a990cfed08ea396a98fc58f12de178a8a4c4471f09441e83785ab0bb94056081959a85f70bec1534f57802a177a6f1d01508a2378a6ced149220e0fba13ccf572802367413c8f609f2f3e5c6d64f67888e3d9a7cbc44d1f2d43b607390eca62336b42238f98a37b3ef47dd84431b7d369e7ef8edf067e3e2a48ec91d1b4d3f4e83486649f2b0f540894e558b5e1e1a6d4ce551fa646f463e4da79b4e10fc6d4491d889a111c7ca4005807a00ec002444988922472986d54f2619081610293c2a61b375c2238ff6a60b480c97393f2a49b49347f452ff80fa057a894c5d726c50816a0b8204850307f48948280a49b374c2218ff2a35f0fcc1f691af05e6493297dc92d0e5d4be617f86b6a5df44d45ac52ed8cc64bae3ff874b28c1472e28e91caa5cb35a46d152c5871644ea525c32514954b0e6b4925505ad0b36a9882cca1ff14440fb90fea57b0a441ad4a39947212dc50f52af861e2a0a950d2ab252b4b6c0138770a51f022c8e7937f29f94a0e1308b00a50309e47dc527989722a828a1d143168d49be2f5841310b5498e05480e09d8b3b149314e858c823a12892c64f2249237607288dc92fb03d44be480381da200a426c5251099043e290810e9c57024471547058e0a177a003c1f5000d3e4e3628f92828b04340a24eb189563ac279fc1e11e7d04ee075813a9c2b175c70a478b86061e2a912c0f3264501e60ee807892fb) (ReplayFast.packedGroup 6 0x489e06385ef18d548663209316a3b333bc9589042818f031c54885e916f201b4a598b0aa36f1744a0440c796f246dc2eb8c6d20661ffc3a580c7049a4fc458540c7a36e175c63680c707c61dc405985db269546de5bc80c70b161624ac7824d161639ec636865b236e4542063cb0b018e2a445bc92eb23b231b48198b78818f476463685df250e0a445e88b79018e40cc32e87ff18de1d7c1ad51db862a50fa8ecd227215500162238004a2f303fc92950fd84ae095401b4d4982123522002c00500fd3b8e56d8ad515ae53544e24ea180d6025424a91148b233a842c891789d4305540ff937f1d413aae1fb84168b2305549bf859102aa07fc750c8371d4116460aa8eab276219f40ff8591210e3b8a755c155239e07fc75591db1dc70d2c36381249d5707fc0aa94ab1dc6055c7554dd1a77636ba6becdd11baa13fc6be4dab99aa09845d649af874e36aa413d477046a410a317c3151f21188631791d90c41202e3609016834b0e042908463135e06949ca47d18bc6406c970456584a23592214c4c50c9a14c487e89792a42208441188270f4a1ec43e890d109d21594025880b08524862a6ac531098a43f4a908821104e1e943e894e321a1534e13a82731b9e49547de50578bd2410c9e7824d265d33b63208cec823f11d482b811ea9a316ac97354cba45a454aa63c2f70b79524e246846f10310db61b692c080271c343c284e30936004c1a0523fa98e41c20b3c14f02a200740648166936f0c3c18a89b69ee7524c7b95205a47e4812a64d3771ace153ca0254c585360b52957c315255d466e06f919a908b022c07f8844a91f074ca4781d0a97f353c06d9156a96f4fa4235545da39e517404554b585fa1f6c6b34247887610e40668246a95755a40e45307a4064b9c35a48398d2a1a4c06081d103d620e293cc4b324f145a634993069d473a8c21f8ea4847301a411c4f4f910e45a41694f318bae1a02797cf311e9e1854797423984720b8c6c24295a3ca0a54a4ed58f006e095c2c5549984aa163aa4ac51f2705523e0f58d4ea9131afc827548588c65532205d203132e10e42058514a90744e48575481901e4f3c3d685ed296a508274cc52b1d3151fe2f48a52a8fb14342ab4e99898e50c402684111d3104e609c94daa61717a42e485ef261551ee86f8438a8ef17a4985d30b29c151d631f8641161151ce4448826a89f11a49aa92d6878b0c0c1e254498d121a3453d541f8bf6567241fd119107d40a6327853b0dc9118623090288fcf1f9c881522b870a087c9154bef8d122fba4bcc97921f9507632985ef0a621b9290fc609243d15163498544a8174a242319354a7df2ef42ef53df9ad212229e2c1332039482607392089ecb3ee47b2827f1b954e7614e8770a72b419c2ee85e3015634a29aad39d0bb94d4e2308036a67b02cc1c38527252a1dc496d92ab039e0a6c14e811506464d2c9ca8488a6534c742f8531fa73204ac4db45f1870217c298ec52707021a640d193dea5af14847d883aca57f4ca4598526b833e04cc0e652618a4e07d40fe81cf08f6146292bc45f09011cc639883eca3a3169c9e24eb9894e12a435d4ccba3a2332c75c51d183be078c76f4dab9b564742915c1352a1d381e2ef85dd0546502a2f8c52708c64ff44d781a50be123fe89b8e0711fd478e8f18c64931355a40a683311311478e1528cfe95d72bac6f740ad853e49dc8f180ad074517fe14f92870bfe4dea905d22b27ed47c61c48d74a3b30a44a2951cb84e6424a8cfc325149945ce34487f0a2ab14849aa50c3a626342a3b7c3830edd38663278e18a03b51ec8cf4b85870e4072038c36b00e117e62e485f8875b2e141d6501b81be47c236dc1d70db53a161d594049d0717ec96b4e818c962e726d5c29f04ce3a0c94384a51b5534362f69286991b0c3c15e4bfb870a2fea4c5d26113152fee092931d07d52fde74093e8976b11240c08d40970b026404e8518953f0e2486191fa953b0e1c747470588261c12538c5e7154d23161aa831d20011c8607591548e0b18f431487ff0cc6187ca5546298f4a482a211c4c51d090f8e2e883e30b1e104421187210e0a00a44628bfb0c5244fc32287ff0f4a376c5c2844117112506345868d16b12316330858b259a176445bd41b257d1c8621186610a421c8438288c520991c161f184230ba25074382485b8cc245b2390c3e3084614842c78411070a1a6436186290e4212dc5cb863317411c865c28633170d1c1652e8e8b0c532ed425b8b9088471984211866110b5170699e854b846a0d6a00cd25d0a4a0e040d1936b239649cc4a080190a9634321f1c6610e420f8c21183870b1e00a42c592cd0c520d342ec92c30b820ecca0f93ee8c53174432586630ffe1e943af83e30cc21c8421183870b1e1c1414d8291082200a49898629203629c48b9926b06b647ec093818f07122a7436188b6953b192c5fd93310bce326c2208c8c94e31ffc3d28a71096e2f7c2208bdc94e32fdc2208be8916f29c410a940501c222dc2ee4a71870e072416183ee8847149453843e38b1e1c842c592cd0ba2192c1c38e8f0cc62a743ff874b0a4218a433088c52036494c54f83e3289216da1f1d01b24a6148427892b904f20f8c1e58422918b162c96688c50d952a7e1f383e5278d2a76290866114e34e0492b47218cc2162c2c792cd23b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x411a6ffcce129a233840668f8f1bfe411e8f38f829d3343e47e64dff889a368c0808d838c2a3de2670c0e322923e1408080f901fe01ac247843f088a3de471b8f231f063e340478ce10de61ce47c782e10dfe075c0ec8efb1b063b2a39cc1011ef201ac24780ff1e4603e471b8ce10de21df439c86f31bfe3a647c38fcb87fa116274cc1011ef203fc79180f91c6e023c07185db1eee0b6c74c86ff1ea607648968ee582da3b2a74cc739257537fe2388f871abf176c7bb858725763d4a670c05501d211b423889631f0d03a607484df1ea63a540bb912c99b70ab466ac5db1eed33260aa8c7f02ba460c74a4cbb9b463c8c5a4c02f02aa2d22515c155145631fa651c58721e5312677d92b91d95300e26f8e94976f3c8c6d18b4998fe2b1e0ae8a2ba2323a5249ec6bf273519d623193550a3219d434c44d3a1be3c6426948d99016162a41cc655072a17bca37480b88c61f42352c1d105224bca039c1a3053e01ca337c38b01ed11863278645156d0d3ea579498852b0c4ca1f41898cb613da08dc65b0cfd018e49a8d2923e500c61c380312556383c08a811a80630a5429383870d32018c08d922d006213e4099c6a50bbd00c649e8063023648b414a8133031247b4563834b057e4754018880b0a4e0e1c34c8587086a0d3c32d826d1d810d3e1a590630d96220c32e88d88237202c7e8931321fa4e7401b406390160e1c29380b303a207ac98981891fa21a64014829502361b2c7728063258200c4091863b0cba1a949df826d26e6117c53788391a9e13d41a7944483134c4c29383870d320a540598ec309f24dc414d892c82370e1c29380b303a24c4c34c8029052a52244298461252a046c09181a10242459c31d866f0cda06247538a2a958f0a5494a480b883224f2230c29521fa4a5214ac52701660e1c34c931308c2162c14a958b2472088c10a936d05364dc407044619fa24c4c1c3880b2556383c08a84610ee2163c14e938688c34c4c2c3846121f9202e293923925b6161c49e4295843e0a52039c0731abd17c665d8b490c8237fc6018029158e17a42f88cdb176e328c994880a976f17c425b8cda9017335474c8cc88be32d2440585f118923f2c6708395176d3f2e6ff8c031e8b0e04761480b9f9633547a28dff18061a244058ce09f971a2c7a2c6411bfe300c2f88c4919de00a45634dff9e8a0e1c2f88c49176e0e2c5a486410d1a03dc65185e71aca09349c24ddd8c821a342f3919122de1a4489081ff1bfd226e34983870152377486540f781ee049c89b87490e9644843ba889b23f503de29380b3070e4aac0e881ff01ed3d165638b490acb17a42b24f438c7e411a6ffc75311fd17c62f88dff0052300a798c29f1ead3bb686e86910bda1d9c95e85de9bff17c46ff8ce107063b0c66d8bd1096e328a6ffccbb0be237fc66a838320921a6c5db839b0ca23bb465185e726ce542a776c4632a0137fe5db839b1bfe336cacf88210ebe1edc1ad93fb210937fea9d85f0991b19441cd8dfe935317a4a3082510e9e1d1464645f1a4ba2b1c5a486410be2328c2f58bb71352518251fc52d210a0a6437249a98ea642843488d210d1233543338ce08be32b1c2f48b4917a2190466d8385176e26a467086890ca23bb43f8880f18061ec481b85f119aa567c29683890dca17b42b391e3245628fca678cc89ddb38646644eeb8d125102757c0ed23c12ef69898bbc9d130e5452d45758d8a14942ba4db5a1522c526b9c5110f9d059e0aa813d1d1219f46b98db502ce47140b18de71e8605747574d73848e438421c8033029e35ca744c1551d12091c87084390066053c7754e8982aa36d48e28163106e3d1c759815d1bd536d6778867d1dd936a657f8313149d31be049921690f321e41dd4c6d89fa1552635c22301c131a69aa851498a352941f14c0d8c7a50a49984bd1870a1b0c8254b798a4a562a585c1fd12691a1632d8684952317a4a7045ffa2ee07421bfc691285a1992056cfd106fe0a7c9438267268a33fc4a68e7d015a17fa3f1c65b1e610d0e328834326321f8a3c6c329072a53ea3aec20721911a7e1868251287d0aae2eb865b28ca439c06f82ff086a42aa11ec26128c20c346da40d5825608f43a587a50555031e5858b79018e1a7c54840c7818e31ac06a8c6d0b8a377c210c24d2309035621080d48d3f031c63583378b920c3c1308db528c103560638c6f1e8a0354606864118d617bc19b869f152217a43ae86c7070a3a3c6d486e48ebb0354606838525a91a7e19b885301aa303419b86c7153a031c6358c6f0c8236a48578821109231442f3931700522f4219bcc6f01aa30340638c6b18da3f2c294833715221764ac785890b1654ec03092d71b510cde063949f18d50aae19b8631286d03560638c6b01aa31b42e285d90b1609346ef8b7881ab035432080c718d601b42e482ab28ee2a42155c2ab18de1086a44885318a212dc63440d5855631bc32080c718d601b42f6842115220354636878d1acd03562f4864701a910869438bd10bbe0a441558c6f018e31ac21083891ace31b42ec91bf0b161ffc126933888431d748fd42ab818e31ac2f782ab0df22de2155c2ab17a2031c7a2824d0d3e51bc181831308422a4234fc39516f10aae0638f4506560e3c9138e890d42093441088290ebe1deca29915f05220c0c155869f1521) (ReplayFast.packedGroup 6 0x3de43fd806b091e11d40748f81027e0dea074c0ff1e4604047bc808f244a1bc4074413f808e11d41fb848f00d6338427e813f1df614447c38951106904fe023847501fe3c8c0808f7910360b7c43c8f80823f00540808f79017e3e1430a8f8f0c321ce47c64015850a38dc05f8f85001e033406580c51b46041479189371ef200540f493c7023e00ec67083f7027e065637a8783082d04fe01d8458802b003c14280c5019a032c05f8f85020a3c8c49b8f7908da0a1471b800f08e23e1c20680cb0c3218547c68f8f0bb6435431d86ad0029041671b8da30076123c67080e31a1207fc2188105027e1bd438e87290f3a0c0c01786e7082a3e0c0ca84c11e4e11b4238850f9df622f47c34195811e123c03580e31a0e158484084fd08b211c423b8f870a223bec0eb820b032a1e441c68d7488b3038c0514415805e1ba43c086e70f0a00ec23a924f1126137c20a85e91d7d0a1605f800f01f203f407d8da31ef204fc16d8f83278e0a142c38f8c88af0e241df922507d2243a16dc0fb1e4603f47bc80f91b463e14247806b19c2038c02091a900fe164c37386eb0efa18547c791fd1f02076c98a90ef0e263dda09fcf231992368a05fc00f019a02fc7c6813f1c6e03f430c8f78827f033400780bf1f1a350c7c1847505b63de408181011e46368c22c86111f1e04fca7986ad20a904fe7c18475013e3e340078ce101c603242da84571f0e120c24684c10ac240c4840828709fa143c2e88efb19264e3c5c786db027e3b2a22ccf230f3a1e6c37586f31456300a22bc50d081a418484042db801e03340f480bf9caa480a007c0cd1f16003c2b18f2302063de405f8f8503d2534421d8c2720ed07a630c8f8c817f3e2c25b80bf1f0e032406580cd0ac63c8c4978e3702063de40f482ad08b107a606480cb019a158c791892f1c6e03fc6d1803b00ca040c7bc849101c61fe437a911321e64f1c18490c70a66224c08fc5871f0502fe2b18f2302063de406480cb019a24bc71b80ff1b46124467083fd08e20c3c91986f50de2444c3be852f0a56115a007cf8b19c202fc7c2800f1c6e17d479180ff0206368c7bc803b023e3e1c0f483050e41047e07f8da302063de408f849119c2038c16d84c10f361bcc66d87f885b7040c7bc80ff1b46023c035849119c2038c06484750bb63e0c7bb82db0e761cf488e873f0dd61bfc9cb802f03c63b2c0aa95671df51cee95d8ca31ea5052e0a58eca8beb047c047806b0922338407181dd0bea01e488a86ff0f3210c488e84c11b4611c423a81011f0e3e0c7bc86191abe3e322fac11f092233842fa8da302023de416f82db1f023ddc47a879d0f36444c3c985db1f0e0ff4238852f0e76115c2718efb09fa3b2c1b781a891eb338407184c108e21c4e2ed8f868beb077408f85ed0922338407180cd1a0e3424218879d0f861304236847108ee11d47c38f83274a176c27e82e90a8254ac29f443180ea07fc67080c90861047e2488ce101c6047c7c383fd08e2355208fcf8f0c2a3de4080810300d6047c38944318dd62d2208fc6151ef2040c79181dd0202368c2488ce101c603342f985f5023e3e0c218879d0f8613042a0846d09fa4e92218cce10192444c3758431005e3b2c0aa8ac68e273c8c0478ce1019201e43738cba801f02fc7c28f8b001e1c4a3fdc6151f1d1c4e7c380f91b461fec3898f828ff7524c3cd87c58f2643ba389c5e301fa03e49e382c70b0e553222cc61519a910b62ed8f8e801f03ec79181dd01fa3de4035849101c6116430c86151f1a3e3c2ed8f7705b6464c00791130859003e07e8f7900d6038c00783f70dfe3e0c88e8d5e885b338407e8f790c2a3e3c24880e3098211b407d8f2303ba03e46d180cd019210b43fd84e30b263b2c2ed86091eee1a6c4bb87c50a8213f447a846a88b303ec79180f91b4601ac2488ce101c61e6483180fd208d02fe7c590dd0e263e1c05f8e3701fa11647bc40bf9f1643743898f87017e368c08090479ef20b8416d8cd599aa3e3a05fc7131f0e02fc67080e308b23de40818f23208e3a540ae9201005d411e2488ce101c6033451586ef0f42411a515c07519c2032487c802e8e27124467080c921921e743cd86eb0f261bcc3898f7901fa040c0808e371e46368c23884df145600ba87cc155223231fa389c2e121f238dc6d987131f0543e618180f91d823e3c01590ef1f05432667080e3098211c42378e371f0603f47bc82e1219143767c580091c6e03e407e80fb1b463de486e86150c3211647c78f8d1f0e00aca498f82a1bb368c0328f2309223384071879920c7418c893815518fe42a6ab48efaa0c701943ce87990dd601e4001807e88b3185430c8f8f21f63e32004cf8b0922338407180cd011e0024765806703ce1e4483140099f16124407180cd019603140048f2301fe46d46d18f7900ca42a489384591df5432630c8f8f00563e3222ccda300763de467080e321e6432401786e90de6028c30a8458a1930554ab450a999c2038c3cc84c10c2a43cc22cc4751f1e00ac7c141e99b4600ec0328f79011e124467080e3019611c439084c105520ab43cc93c71eee449c0f492e11df60dbc7c04009811e3e2c24890a90efa01e4004906f1f0e11c422c50a999c2038c06690638f32411e2608475208d33866708f889bff019c7654ce1819a33846ff8f8d0896)) (q (ReplayFast.packedGroup 6 0x1c79183e7022e3b2c0aa800f1f064ec46d181591d2a486c9564117800e3c8c0aa91c481f7471476540a780f23b02052cf7900561fea050c00102aa003c7c182cf1ef218647c680798b0e4f1a007c1550002003c226808b1b45003e71b84750822001c791800f00f20294068921b0142455a052c0071e4600b46d1806508ea055490d80a70552493c37d87a110321584a5f80071e460f7c1f382a9249e1bc47c0802d042a33ec05282ed1f1e1a649568c67094a06c474a8f8b1f0e33ac77d40a59f0203ac04781550149029e0aa80071e46486c7c0802d1b460194075808f000236cc378831f05b202963c881e503c242a476540a19f02026404d809d1d1a3bec7bb848306b223ca03cc00f1b4638dc7bc80a10f06003c03c8e36814311d437a87950ff218541568f8f1eee176c9eb8f8680f33de46d18475008e43cc7558f850c2a53447c7404582923b2a016c49309223e3c6338f8a802700040414007800e368c007c15500130004045400780ea07fc0ae8e9502c231fa000c0c9005a000471b80f90026000471b80f91b4603f47bc80071f1600b479180e3001e3ddc00482c7278d003e0ee8563092225dc395878e8013000471b80f91b46019407e8f79000e3e2c0168f2303ba158c248800f0c6e18e407180cb04960a9c936836b1df63e0404883bf112d00060038f8b005a3c8c0ee856309223384071808f001213043cd87990f3e1bcc395897d041a028c0aa8001008a00ec03c8f531b46421c7bc8307014d002623a8f83001203342368471274a3e1a016c0071f16003c06680c9019624bc0818e371ef200b474a80a10e3a029415482ad027e3ddc77d81e304960a9c08591d6814b028437a80c9019603344978e3701fe368c01d800901c6493c91980a51f063e1c23693a4814300b474a80c9019603344978e3701fe368c0078ce10dd600bc0ac8ecb01f63e22016c0c9019603344978e3701fe368c01d8103001e18dc31c8ce1018a045c01680a1048a34741fa8ec104b2161c1548f8308ea065492740a181fe040c9e3402d820603fc016400989fa0022016c05d278d004e0aa8bb68013001c7c58491001e038c0098e3700123c8c07f81031b463de47c4802d01f63b2c05088d5023e3bea050c03b00ca023c38f86f701860c14050411f82063de407f8da319c204fc0d5880d02b23a5207dc11d029100b60038f8b03c6079c6244009802638dc0038f8b0922003c67080e303fe158c0ee80091f0244bc76580251f0600b429f87c30f8e1c443968fcd041a3a5463f80bf820a3e22016c0071f16033427191e71f09009623a942f1b6500260038f8b03ba158c0ff80131c6e003c07180c9001208344be8155077e3de40808c7f023a0532004c0071f1607742b1808f0922338407187250e5a1f043d0854109821a742388f8f1f0e176c17480090f2201ac7c24013800e3e2c248800f19c203e407e80fb1b463de47918065002644bc7c083bf12fa115c3924013800e3e2c07d8f230ac603f47bc80f91b46338407180cd1d9631fc40b87290e4a1bac0098a2f023e3e1430a8f830ab216ac7c74007800e3e0c05f8f2319c2009408080f91ef238dc23a90d70c2a3e3c43c8f8107d20efc6044025804a3bec0038f83001e02fc791802d19c2038c6d1813b145e01046c686e70dda576471b87190e5603f41068f790ac20efc8408f8109fa44bc0c9810d1d9500960038f83001e02fc791802d0c6e18e407180cb004a368c09d8065145e36343758e3701fa0b6c05480ab1ef249b49c98f771f0e12348c94025800e3e0c00780bf1e4600b431b80e30192040407c8f791c6e011c23a8db3027e1bdc39586151f1e21e47c083bf05be083c1058155095e00946ff90c6800f003c05f8f23005a338407180071b46040407c8f791c6e023c7c48d431f0a01ac24781051d2a0724021813f01421bc422b87911f020b841dd8f8e820b05dc9bf402d83b607647c0912f1d95001e05f8f23050a3b2c0ec80750276019400780e31a863e14247810501fa3de419e86eb23263ddc1258007012a02447c38efb024200b2003c00f00ea02fc7918d431f0a041407e8f7900ca0a1476581d9091e038c09d833d0dd6464c7bb824b0c720dec7c081d51f1e3ac409081b3000d0cf603a833c86f701d405f8f231a863e1408280fd1ef2123c09d8065244a1b9c19ed3c70b0e047a142c00f019207a608e8152827702fc0078637019205540128c7e817f02fc0aa8f890ada13ca05fc13b1f06031406680cb126e3de4064892f1c6e03fc6d18ce1017e11c47c38405101a003c06580c505520ac41568f531eee0914030894d054d02fe67080be8277033406580c9125e38dc07f8da31b1a07a477d80c9019603344978e3701fe368c06289371ef2003c31b863902aa00947658f8902b2077c2b68e950c2a420408b8f8f067a3e0416f813b05520ac41568f531eee091468e936b054d04ee03286151f1e003c31b80c902aa0094765803b027645047c28f87132e16ac87941e98192032c066892f1c6e11d406289371ef203fc6d1813f0ff21bc47c4877d0ada42042a184fd03d104fe00786370c72032c15482ad027d07a641a8f86827f49b47bb411f9b4633840178e3701fa3b02074d0ef1f0d02fe7ee82b11ea6161c0f44015891a3e1a007cf89001e02fc7c282851c6e005408f8f830202) (q (ReplayFast.packedGroup 6 0x1c027401580ce3c8c00380f5002a013e2518136802b010409d8f890186368c4928387002a15ac92440158186368c492804f091e01ac09d80671e4603d40098e950a863bec2db810b0a42155c0fe8f811b8a3ddc2ed92f50029030e247802f1f060fdc0358105027614a40338f2301ea004c74a804b08aa001c6838d09145e46a437387850e32224c32980c30ac2150c77d80910216075c384819323921b34a2b84cb0656160c85240c3800e00bc7c18a2f0dda1cac247806b0276019c79180f51f12027400080c301c20b6409f8efb0a8614446b9856b0abe00cc010940523164a1c05a413f8122075c757413b80ce3c8c07a8007026f3e2c0ee8563041a0104003802f1f061ca43758a2f1b46444c7c5889301cb03940044105805e3e0c21f804081430bb421682e880cf01047c48067091e3e240228007005e3e0c04f8da3145e1b9c38686eb01e2019400083411f1615b42a185a71df60b6404881df222901160098e95020e0424022409f800a38dc7c4817d239d01068378f84805f269c016c0051c6d00563fd8f78800b004c74a800502123b2c0858056800b3e2402080131d2a010c003802d1b4600147c38471020a452422884031f1a029c21c85d709e100160168da3008203ac0098e950086027c003906f1f0a452400281050dce1ba438687190e6604c40178f23096e00547c5834100cf3b2c02ac16923890056009800701d6027c8378f85000a1bbc3d0848f080a02742b680150a8604da017c00700263a54021810508ee0104208813b005e3e2c2b085432862137477d402d8082004c74a800700aa47349d88f2302da3b2c0508f85091e00b47c3840500ce07642d0844e80cf027407585610ac63e2c25185431df612dc03380131d2a010c00380010146206c79f82d91f3e3e02016c48f01d6010c238802c814301048e68f23276205b476581d900263a540038d431f1641bc2b18f8708e2113a020cf831b661bc43be80a1087e0102050cf831b661bc43be80071b1a368c23a80131d2a010c04f8f89027e3e14053906f09e6031c7c3848302fa20d462a852b039202847c5413f9b661bd43c184751d5504de27e81371df504ee2b1802e826f004c74a810b0dce1ba438c86f3032600040f181e11f163e04251893b126204ea08bc0f3235903a6084834081cb138c7728f88814f029c201906f086a037400090c28187001c0fd81f11d96205c79140a79f123e0c2b080010186029c6d1817d0115029e00380a681873e247c18561000e3c8c0618da3014f02fc05340c3a0de030c765816d0011030e7c18f8701ea158400388170f8a1c9a05fca2f231e524a02bd2b91df5005625187cf274e11b471b80eb0981004e01f8561000e039471b8057037606cc7918efb03ae00547c180f5041a1ca43758a2f1b463e240bb8012802b039471b81bb1e4606cc77d81d7012200fc2b0800701ea0834394872d0dd61e840618f8500d6123c8f080bf1b464524470801506123d4c0c58f788187000406192531b45030e0728e3703763c8c0d98efb03ae00fc2b0800701ea083439687a10e521bac03a80c311c23d4c00a818b0b0e3b0200ac46d08f6005426040c38806039471b81bb1e4606cc77d81d7007e158400380f5041a1cac0e284511f1a56a42c38e0f0185039601f85250ac2027c08b8f83017e368c09b8f23005e452420184852b5100be0728007005e03a43768f8b0e564b3a09dcf7711ba3de209bc0bf007e06ac10b82271df6052c6d180e500ca023c09b811f091e12340538f84826f368c07280070de21b9c968802f1f0e41bc8a4411f83be001c38687190f22440496582d907320d5c1d88f80822f00047c4886b000e36346d14105805e039491440e981ea001c01d802f0dd21bb4379872b01464b44793846d0a1d0286253854303ee4b647c3403f9f1200fc8ca8f2280833e1483780e8807f00047c4886b1b4600fc7c180070082363471b40418142000402b81b31df602440eb935101ea001c0008da300ca010451795d90dce1bb41de872b041a12bc3c882d906160c8c7bc40fb865248449a0403f9f1200fc23684f302e63c8c0b28ecb020a368c07d8f852292200c2718f8b1f0a123c07684f1000e045c2c38f5311c21b9c374877d0de63f2c7c389a721ee38da01fc1051b4613cc0b98f2301da059476584f101f63e14035805f0822049c0038d092b520fd42028f87012a12548a4880309c6139c2708f8b0e0e136c3d187b5022e161c3388f53247600fc47083270dce1ba43ec877d046e1b3c086850308b9045e7c682870c3218447bc8f8f05ea12ac954865b11f103ee02f8403083a00c407d8f19080648b42c585af087103ee02f81371f12017c201841d006203ec77d80070002350c435816502e63e2c6658da31d963c8c07681450186161c87084f10cb64542061c0ed00ca02440008f530b1609fc0158f791f1e0c7c24982d9018503ee02f8403083a149c0d98484814f41bc7c340a1800211344358da2805b028c1fe83da804f48e4053400f8be63e3a003c00f02aa473c00780071e46009c0dd8e94804f05540038f231b46056407d400f9c6e001c791800f03d63bec08b8ecb021a07bc7c080a1019e00b403380eb042a37140138f76801f3e240078f830142045c76580071e4605549d88da302b23a5408f8d4f037a06fc921411f8142) (ReplayFast.packedGroup 6 0x45fc4e241e78376027c4e885230d7e196494894811361077e1a581d5a96a029a0e1c6c3279906f618a8ed0813f027c0ddc9cd0966272a0b9c5d31395027e4ed89d10c9e06f44ec81730cc61ffc3d289cf2122104448b88010d1238044d884f7139606ec29193df27020d5404f924d220e17620dec1bb13961b1429181ab13ae19d44e889db13a6517ca41953e8377275425c89ca8357272c01789cd035633dc4ed41ab8bce273c4e884c50d12533208dc5d70235064e3308031136205cc4e584b913aa19a440286df152217b427b8bdb118905ce2e789ca82d3138c74c4161940e288c4e686f913c50566213816682a3104c063414daada162a0a5cb9916565184556414985961a620a2c64d28dd050e1629174827f4a046e5413b94f22b2c1c78a8a826f1654316411f883610641c0939b2652068c4a68ec504421b0484f837926d2498449a41058c9e14c426286890c7e4edc75f88110dca207c0ed80f50f66124c176900909d503c656b8ae10a762b62076d47328a903963dc876106c1028636185fb0c0e01bc32e80a08187099c12a8257034e11a401b40bf8a76132ca3582990a01029e130800080e7272403989c6814b16248f38e14814336bc4d58d63184e230204fc5d5184901fe1b4851880e7275448b868d101e1f4c81b87ff00e6274440a89db0da2081c48b89cf0d1a20443d489d100fe42444e98411213212dc4e6407f90221ef4a188411205a11542378481139901ce4ec90331389019e7498e9b04ea3562025c04b07f61b3c36a94b90b0a1c3c2138d4909d901962e8866880af149c1c380b30d4a1dc202ad3ed030d013e3f68d38807b44b4a2e4015802a00f2022d3b1008344b42c7403d990e12cc62f402f9082175c8f282aa804f438c4208e1500c2462200ac01500622aaa00acb97004e00542e88cb6802b00bc65c8689002900be594833719ee32d2013cb97165200ac5948b97004e30a4344868d19722fa40178cb719ca0cdc65a402f804e30a43448cb90d861a345f4868b195a2ca45cb8ddf049a093c1f1402b8bd252ca013c5e9061a009c1de8b9705522ca41a682b92965009e0138689197218ac5cb802b1ace0e246028b2880571a2465c85ed0bf617e465a4027972e00562f494b31651004e2f4864104a2209a007c52100e500361ca946e8013148c1f1400784de19749cf40058d8633c2000c0151f0e00047c183f90012368c00380f1089a11bc9e440019f120004201800f086a518c87080051e46011402a8001094e3e2c7c7848b0b263b2c009800d1b05004e0f380091b4603c47c78065002a3e1c04a80131d2a001c7bb8c6f05ce1bac9cb86ff2aae1f843c9881d0a7612cc22d400d8002129c7c58ecb03ce00246d180f11f1e037406f8065000a3c8c00a8f87012a003437386eb0e3249447c083d504560ec421b8efa801b00042538f8b1d96079c0048da301e2004c74a803d00ca001479180072aae009c7c082ed0966468c00682a910be38da013c0df2429003e0138001001e00ac7c784030012368c0028f23002a3e1c0038435094e3e2c7c4804509e605a476581e7258e0294176919b07aa3e02013c0a70001003e7c680091b46114406340099f1200140048f2280030014791800103da3e240b4815080030014791809f000100260be80088003368c000914900263a5401e80151f0e3e141fe8495000e03c4020807e80033b2c23680151f0e0014791800108e211bc71b8f83260606b40e18efb001e03c46d191cd1f11003e0ef80131d2a04247c280051e4600547c3800f0e1e1c4438d8ea103260b6427f8f8b03e224bc2558f8f05c20b9c7bc82c31eed003e0098e95021200547c38f85092a01ac0028f23012a001c1a08f8b1f1207c48e68da3229200f403f8027023e1b9a002c0051c6e003c03292e4801f003c2b180f5002a3e1c24b81dd012a001c8f080571f06019c76580a1005e40947c782e1017e3de2017c0051c6e3e140279149005e473a027c0151f0e0ff4375911301ea004c74a80071d9e013caab8da28143003c2b180f503ba001c6bf406785b2003c2b180f503ba001c00080671ef202fc7c780a10e221ca48c340a180263a5408480571f06003c00380a0817f0b640028e3700ae3e0c02d800105da0b9c7c08f7725ea0b0c23f83cb0641019e30a80671f1d02861a090251f09019e0098e950212015c7c1800f0ac603d40ee80070c320c2c7c6821100561ca47c287110681015e0028e37001e158c00a8f87000e02fc972404f81ca003a017c16d1f11003e7c48f8b005e003c00291491ad238da007c00700263a547c5804f1b4600f4076807f0dce1c6438680151f0e00bc7c2849500d602540028e3700ae3b2c08481d902861e4400781f703fa3bec7c083992391015e7c580051c6e00bc7c2800700263a540278da3007a03b403f86e703f6003c0eb8056801f025c00a8f87092a0ff43c2842f00d60254000879105b20384255800e809f013c0009252809f00547c3802f1f0a12547c1846f00263a54025801512b23e1a020c2c90dcd00be05392031a86438c278402d8aba155200ac02d0082004c74a80671e46030c77d81d7012204ec027801508da00bc7c1809d0002041416c80e103fa02847c04105887e123c1fb806b01ea012c3c8877e818704ec00a847d1f1206dc34c856b0a85013e0338f2301ea)))) (q (q (ReplayFast.packedGroup 6 0x2102218c39b294110be6e1857d0cfa46f213fc6890fe21d6413f8eea885b149482644178bce425a08bc1db022d10562d684cc881b05b441b43fd870249aa0d2c1a526510fee1c3931a86db07d41b643f58bfa37ea1f3c68d217d0f7e04790ec87ab2ed480843cb8c7e18a21ddc3851dd10e66361876e86ff22dc4cf437b8bd24a2a1b4c4ef17b50d862eb858c868317a49b0423f869208fa19ec5e70c7a0dfa155c5d7055647940134321982a0c4c54c430b8bd23592182c5e90bce2a640188c5885d317a454d42db87020dca087cb8305b6170c1828b7505d22e041f1913f0ffe20043a5810e85d30ba432085250d8a175c5bf85ef0b8601b4a3b904d14b50c162e1803114b60b9e187806d00250b6e5c1806d05b60c14173803114b617a41288849181a2e02173cb8305b60c145b182e7062a00c452d82510c5e2d441c0803116c6231c8f2864100da05342c5894d22ea516c1b9430596ea179c7a0830517010c1e4d68f92860b213417acb7505d312dc5be42db97060b6c5c08645216e1ffc400874b05d20f8c5ba810f849a44d45a8864107023d6419d833516f6049c19381a3021e45dc1bc42e993c200c452d8b7704a250d216dc2db1092278416d82e91706231c5b1834b062a1f8c5bf88310bde17247cd90051f8602b490f42e980da1b1c5b182e710c62dda173cb83118e17a452d858b015a09343178b5085b72e0c4f080c716ea179c4098b76858b10a4063427f8652472c8d3424f976233741ca8c42848b2c945d940a1849e2d1456d864b01422d0c2e2827f03da1a341228031002102865a28adb0022174481987ff0ebe00a40508011058a482c5a342c583da170456d424f8142212462940a1858a2c742f38aff01422d0c12781ed0d1a0b6c6d7829105ce2d1431e86910ece40bc56d42e785b6028467b8b4285b7093c8a181ed0d1a0b1458e85e715fe56ac00a424f81422d0c0088aff058a2c742f38393168e1a2456d82db049e208216dcd0d246d0b161628aff01422d0c00883151b5e0e4c14881ed120a2b6a162caff002222bc5a38adb0ca20c546fc800d0eea17b43af80ad0bbe4af40f640a184fe2bfc18a80a115b509fe0148010848b376c58e40a1848a2bfa008cb0f04fe2bfc0088b43149e171c0508b470c9a17bc1628ada814302845a286bf0cb236a40088b4316664c1c213831d296a2b6c1308f7a859f0c747e742cba1723b6a13fcb0f00222d0c0508b450596162c2c7827f069219f456d92cd013e4ec4130807d1b5909fe165858b259a000416582cf0022163c8708b4304fe534a165c0111686338c16d82cb00010b6e16d905d0022437c21c8b4301422d141a48adb013e098415b858712390b6e527830f00222d0c0508b4505b60d2456d809f225a098403e8da085b70044527830f1686229456d42cf80222d0c2e48a4f061e0b6c7b192cd059d0b6e17382db24aa163a173c011168602845a2834915b6339c04f81c104c201f46cb42db8022163c8708f671b350b3e527830f00222d0c7a882cb84c22b6a008c011014233dc5a24011961e174c52782cb15fe0c4c0508b450bae2d1c344865b115e37642c58589063a3c64a7790df1a3200442de85ed28ed0b2e16580a122522d12165c0a1168a1b1c32d82cb0bae19fa165c0a1168a0b2633e865b1bb20292162c3950fcd0ade2e6807d214636c2156c34d014d028652785e901410a662e286630ffe20143a086df050b40ac11a9102814302845a185c5050a191c332868b0d1a2cec0f6931d07c602845a186470b8a198c40082850c7a22bc3328d210d1a2cec0f6852126d6068c4548381280e423439193b2850b02845a18647149e2d1c2f785c52811028656d80a1050a17445a38645149e17a42c7824d20660c3c70487ff0bda1d0415b85de814317440028adb1b5e0a4452785e905322394126868b07c6351c59d40058bf6197400280a085332b6c3258aff20565164331428588222d1c00a8633166509fe2138b32849f50ec00a4245a2fe07b211fc6c7261d08de34586910ece3f8cabd92a50a7a08fc6c2422b8c8217a4408422184b652142c391771b6d085e5139431146908468f2949c841b473c9d8848883e30c3c128914528cd07b610881ed17fe2bb484b85e70bd22f840188a7683db07b42eb81f10bae085c1088bd513fa01f4106858d2762367a106cbd513fa01f42eb865b042e005489694cb1ab604ac57641ed84422f1c0f68aed041a2ff2110c31517fa085c1088aed16b63ce49f842178ba62f52108caed04a229dc0188210841b08344fe421197c212cc5ea420f9b7e19f46e4420d96b6098432a8f2b17e204f41a387570fae00520f8c1ed19ee2f1c5ad8c0115da503c8ed41ef869a00020f6c34903da44a45fe8b5b05fa029a0f6c34922522d6c1a48bfd04c20004673821f07d1079e2f785c528d105060a095a0804b03ac01241bb9dce13620a0c1bb0a921b0428e81410a32145431a86b9256e178a0a0c1bb0a921b040f381410d7618d440392b70bbd079e99984a50c0624b20ddc2272b4106aea7394ce8327129c99b4173a0be0f449bb409f813e06ec5e88073837601cc0c989d880e7027c0dd80730bd252244d84073813e06ec0b9893d00e505ce04f81bb1392272c18a81ab13ae273c48b81730d7e148c4e89305084e07b44e3929103ce0c7468941ed862a) (ReplayFast.packedGroup 6 0x20ca888d33003a46720abc385007e0d2420580f10cb2473ca38937702e6467400e808881e300fc078925d09220d24205883701124dfc045912d038215c40a3801f2062116c0ab826d091a09cc49f8f98892300fc1a4925d1092284a205d25d109203c401f83490d8e125c24e801514264ee409587a30eaa102c5be8c790cae0ca4695440b88164bc4ad48490893b127401f834901e2212492e849714260ca432b813d0972091c13083470eae1f5c383449d909212e425b8b74892f2c1c0504495896e2c5a248c11b08722ee2246cf731d92138c7b84485962231844868b7e87470e8c1ba420d8a4608320abceb51de6055c7a4403d870600f223fd24704f1105e1cd83dc881701f46ab424789723cea0c6c689005503c636380c701e219fc32d818c81e3212407885d70273031c2598c9081e30e1401f83490b26031c0788031027200f492e807d069e09b4205418d807e0d240c693b1048e40420c6c88321c2378a09cc0f1018e164c1c2803f069200c401e925d069e09b46d68261031903c61c292d5070a1b1c01f904b018e0d24078813900fa49e42e6825108fe0984a1194608817013c205826113c612c44f4440b809e164c20b414f8d124c2a09cc9e5066e26f2089cf7504ea37da078c3850d8e031c82584b3163100fe09c803f20be044c56b8ae115a203c485788230f62508456a40f182722b5c82f8ae1007e2b4425c80a1084e165c078814f0a3a102c04f884500fa379a0a7c1390a5214c424280a08273044c5ed85970272438401f848d20be053c087448d831a031a0a7c4271fe504e6089905f02722e9c01f8597021e109c9918ff28273044c320905f021e053c25c8385027111fe2598b86831b12e45d04139807e17bc36386870b861a0c32181390bd2297434c852314c9053e363859720be0e0c2c7814f26e655cc7fc414f87063cc47ab92e307e644441f541398d123d543e986fc822704e401f4055887210ec01a936e807f1b1c34385c30b2e044c5ed803f00aa2ec4194814f00ea019c0f880ff02021784560414f98f24c8c9264067a21e163a02ac4b90d8e417c2cb805517b600fc03386830c6e2dfc063818d07120e6c0a78bd6831b4a7c630414f86fa46ac1f583ed02060a4c2c7406799ba12e4640403f807e2f6c08986c70d0e165c2c3814f00ce2b020a7c597007e044c02a905f097201b454b810f0bd252ea033c2511ed100fe3638687070611fc2cb847717b6015482f8587007e053ca4a85550ae6019a0a7d08f031a053c7538a12807f12342aa8573007d12363638a9c807f00fc7b582751ba9044e08985971655044e2cb8b350b2e417c5a5811315b9121611685768227131402a838517b6028429890d1253e1e8c1c487ad047e427404f40558b2e044c02a8bdb089e212458f4055890a049c02a44859092044c2cb8485191204ac50f44858226165c5ed8a390256120e25b801488ff49548bc83f288fb0e0c23bc2fd19ce0faa089c11302731b1c343859704c200042d682710bbd044e5ed847717b6049c02a847f0272044c09589e508fa27a223fc139024e165c5cc812b00aa27aa09cc1270271044e82f812715c201544f78b9c80ab0e1436386830c6e417c11f821f02260fcc0c3805505e6040495c81f9003a468418f8e1b25ea20aa23ec5ef097212dc21441398b2e417c56a8ad715c22b742628bdb014214c42f7952102723b8a23bc01509722dda02ac6c700aa0fb2237c30f29d111761308b8a82b73b4c794815b1b61116e7968ed502ae3a7a1a1c3292a0a0e549f08273068511660958f4288af44d40f6444f896e0282217c3872871077e9a2939b19fe42f42ef404b809e012c25c81ec829323642eb86748097027c0258a030d12052420889f703be26d411587a9212227e20efc853017d05262278523017e1b1434c804f122e012c501868903be438c2c4858f13fe44b484585ef132e51dc4da9381029227c44fc8315084e10ba227c04f096627d212ec41121c5012e48b835503da02fc02585e910a626d2025c04f06aa07b40a093cb13ee1fc43d387b10fba012c4fa94bd13f1012e1aa81ed028227ec26393cb017e1afc32c81df108e210c23689f921223afc20890e313fe109c867865309da14a408886b50bda12742d18e1304ba012a20bcf9721c24c421aac4b9009d077e2e9804e817f28042e8804f017e077c4fa89f90ffe1e94a5e89f6817f077c40286df017e27ec9fe85ed00622a444da40bf940227e40ef87fd206e1ffc3db805b017e280a0efc05b140644fc500405b940227e402d864924be050436093cb0c7a14948268e011369016e50081ed13f2192404f84f500b6077c01889b50bd20d5468f41df93ea0f8c126841680b72f4425b89f4809f013c2f385e9141e00c44dc404f809e285c0368ded018d013e4f081df013e113c50c8cf7142a0cdc4dc802913e6013c12684571ac9013e0ef809f089e286432c8cf7142a0cdc4dc802913e64e0c1c194b504c200042e4858f10ca016c16b8303079e359c2f6804f08af179c5e88a0e80b7016c69d444f813e01b4227802b1371113e227839b005227ca227c3dd055628520efca05013e278419481df14320e5418a8c0513720e54328800d078217b43ba92870bbe1d7c95e89f283bf278467b81df142910de32086131aca1a44181824d0ece560c16842ab8556)) (q (ReplayFast.packedGroup 6 0x564402e8e2d1c5e0744714869d024e02f202ec3870ace474c001808d03d60664272803700ba4cf213ac2c7053902ce11893f30052003c001808f20a64e94235803304ea06a4ab2829d01760b1c67a8e231cd2398c27082d30166247a169c09509ce255c4c9847300990b1e05d808f046e39ac2718e24853b023c7308e5d1c3e138c4ba89830a5a25c213ac23127e600a400780030122023c7168e2f046e0ecc71442378d3a02ec4d0852b132508c600780030122023c049823103ee07f47158e270bb6359c2aa4231801e00a400194dd20da38ac02fd2c110fa18ea007c00f00bd02f6485848d1171017e018838700be02de35f8e8e80bf148400183870122023c04984db016e017c713959109ba38a205bc0910126253c4d081ed002a179c34492a50c7e47a2059cd991341017e05b9031019a032c29081a10006023405e8faf08d202cc118829d006e08dc02e805f0b1d08de234808d0a42413487e889a84630e1c16a82d322a6523a059cfaf08d214841c3901d026a4b5c205829d23a6415405982d4817b0e1c001819d1e9e14840468095011e024c31a86390a26390c72f8e6d053a348c05d80bd107e04d480e40bd812a023c71084e30f0e399205dc91913060e3c47d40b780060674290904d011a02ec00f80b70a26342c2ee8bbd0f7609b40478095046211c205bc08d0006148405d819d070e02dc09a80bd0bbe177414d8467203908c633c8e58817b2ef463484670bb6415416940bb834206741c380bb006e102c14e91d32ae62ef47ab40bb8342067401a8ebd289d02de0d0819d0a42000c1c3823103a6454c16b94c5064502ce32d8d1c80070e1c05b86bf1d1e02dc00180b3070e024404a834f19ee43d405d82c70b1e4b0c4d38d811dfa09d477c40bb8122024c2f193c120a63c14783843f127212dc49540b991d2354444c40b781660aa405b80b9017602f4048809501261334274802909ce247c4a7898703da179c95282370eca187448144e78122025404984b709ce2442274c9a1096e255a266c4cd0166003c26d8091012612dc4ab88f1254a1d9c41488151291137625b8957071e23c226dc0910126244447485e71be22262266c003015e02cc4a785e7001e2684344891f0122024c0f692a50ece20a426691550a52448c46d44cd8122024c14e8d010d21000e26d8003033a02a405785dd0bc60a7469492d68007136c26686bf035a06cc05982a90122025404984dd0352000c25b891112ae139e478894b215a4a92001c0b7000602e405d80bd0122025448f894f1342261c0f685e7046e18fc6828cfd12c233e226ec26709b7133435f84db058e13e226dc0af0166258c2c744cd837241320a4c8530291130671d8e790b3e39a20a4c1510292226443692d50702225426088a2829313340a492d4876b023c049837a82931b141c081490af214a426d84dd02360ed226ec5790a521b146a887610f62137448c890f122a508408d87ba89bb023c04984a289b7024404a809310e621ec43f887110de354432b87652a8a1ef4446925b0282220226cc86f0ca2551212ec8e9117e53044854149870214940a4838104b90ed61c088ed11f6024404787bb076a109c73381b71e35133629284ef25aa0e040a4825d114505260a4889910da2254260c68d0c7e023c04984a786f617a482041498d8a129c0959271091a23f447d88ed0282131448586890b66052447844a7811e024c425883d108e128e6a884918ec612263a2837a84bb0244049887b27d623da11fc37b2a3245820d5d43324b5054692e8091012a122412e8151131e259c92d87b921421e9c45a88e328c2222c0d5812721a225fa0d5c48904ba05440d58867043e4aac25b8954835709742448151131e22d44b3812b24e105460a8823f09222154248809512b606ac466449d89e600fa248c491013e025445381ab1121124604a809124b61efc3b387b90f4e1b1c9958d51108e4e6c25b8850847f08fc4b8448da52e354211fc15110ba22ac4ae93b90f561d4c92288d682a302341a48151115625c4499895d047e1f2447e8d510ec21e9ca5e8bd1129508fe4ae893312e21b1c4c984b11112252c3b28d51273623f20a8c3490d8e024404a848d0f7e1d9c2488d51093a08fc4ad906b2736054211fc08d06921b1c24687bf0ece354424e87c906fa1edc3e68091047e25b44c59512847f14ac265808d06921b1c24687bf0ece354424e87c906fa1ee43d88091012a41ac20890e30f76433c4a19517047d124624687b90f62229c44e84911145127624687b90f6223dc47d88ed092314aca1087e30f751236048809524b640b44ad425d891226744c389750996023404880950a0e02843df87671aa207b412e88db0cb21f24a3883490a524d34430425d9342236c4ba865101220254265853b0a121ee43d387b109d224e400a8427212209743dd44898912116a0a8c15112911226363941488e302540478e6f1c71116e45a80910126116c018802912aa52b4483445b916a222c04789a911c5055e43b893d10e102c62938481091202c40ab440ba3020b5a0b9d01f08e239d2078c035053a03c20abc09d26a503c62ef91650bc5020e34986950e4500fe363811b007e0d2420580f10cb2020c916883a810700fc1a4840b01e249740ab808307a203fc10a94171acd020e1c28659239e40d40e4908103ee) (q (ReplayFast.packedGroup 6 0x12dc0f6400f9132230c001808d012202540478093001e21cc2f4928d0e861d843dc82bb017209341f185d10b1e45f448a812b24b6212c08f891a801f000c0488093005200c4474800f07c502f6455925b114502de128843280bb00a4478400f849a402a001c45b02a2052400780b700ba24f40018987129612c44994003801e017449e80030122025434581210c8202f443788c903322332090c68b01220254436889f114617ac0d540bd801e0174001893d0d1602f443d89450bd652ca05ec6410d160d5c048809524b61ee43de90a1102251842f3815680bb02f4001805d1342221446d869f0141017600180bd016e048469e805c833317ac8fc41219102235c455812106523012091c31310710176047809300ba048c44688b90c82129a02ec091012a239c437805d1121048e1ca8091012a141489e959e8243235c1ca8992822b04ac3c640b7801e0e0405b800f0006069405e8115002a268444288db0c7e2a841898eea822b045425b8876822b04542f484b712ae227c3208d3e822b023c0498488817b003c48f80bd123606940cc40bd9186000c4398091012a226448a925b29ea1ee2059c68b0455017611587bd0a09003e02e800f000602540478093076602cc05e8871121622fc1ca8fb31cbe0c4c7e282ef22e102f6001800f016602440478093017a2234473838b09220d7205ec003001e02cc0488093254a1d9c41480bd11b6205446940bd8122024c952876710521d8c3a283b5110a515443f40b3812223a4493891f11861fd43b388290d46246202ec09100ba14a405980bd11d2230c3fa915d224502f6001805d0a5202cc05e800f0242097205ec0910126136443840bb81261d041bd40b38006003c05e405d801e000c05e80930166017400780bb11d20ecc45f83951f6902ee001800f00ba024c05d80910246193caa2811482472464007800300ba02ec090c38f024502ee048809310e621c426c888c80bb003c00180bb02420174442853110fd0176001800f0176048402e81ed0a6223ea02ec00f00060174001800f0176048429681231236118c0ccc4b71221048e048809306be1d8c3a2808f06f50486048808f0126249c4468121121502ee00780030176048c298805c82472234485809101264fac45c412189220d7a05ec08f0126249c446890b094622e2059c00f0166000c2ed8d63017a048c09094470f76265c7d24121836e06e434c85db0dba06b497e86770cd619e40cc91cf0352032c06d82a100161c5431d81210162556c26d41a99ac64b849e341238006176c05e808f1cf2185418e8e4e817b048c05e800301660c74001800f00ba023c0d485630c2a18447188e51036206bc50641a9811e18547264123817a000c2ed80b3001e06dc0dc869900ba1b742b18122833306b40d9955f030e24949fe81a8824706b409186771e5d048e30a956a817b02cc001800f00ba02f42ed808f0ac639dc71981b1035e07ac34c87150cee19b498095711ca502f6001800f00ba176c0db81b9035a1a6436e85631e5e19dc7a640b38166176c0018091011e02f47168f1d0dba185478940bd8006003c02e8563096e048c05e8927122214b49fe891a824721dc44693fd0a5a220205ec08f012608fa059c09101263c3405e80b31e1502f6007800300ba07cc04880930ac6166c77b40b38122024c33d8f0080bb02440478093123e26840f6888509224a92007c003011a0244049800f29160174059937727e6176c78691f704663bdc0f9809101261b7477f8563123e0c4c44240b380ba003c00186bf016602f404980911e0607cc2cd86dd1dee3bfc1df887311d204569f58898817b003c00180b30d66177a059d48b0cb2176c6b381fd28fa228202ec00f0a864ddc74381f50761003e35f8003001e017404a809101263c2400180b32136090c77c8d631dfa003c36e80bc8167000c0078091012a024c6b380b31e12358c17d8efd04861b7477c80bd84e63c42059c003001e1afc02ec1b703721a62007c6591c56003c9bb887d12bd003e35f8659011e02540498e431c56426c450824b0dae39b45e492050c2e399418e8e2109c64abc72540038006003c014823100ba38ac059937727e655941b6812328d902ce059800300ba38ac04780950126390c01480bd1cbe55441eb40bd812a01740478003017a39c40078029046208dc73640bd8006023c04a805d005238ac8668e5f0166003c0d48e21046239b405d84e31cca479c871808f012a024c6dc8e428167003c014800300ba08c4132808f012a037c71581a91c4239b497b8e5f016612a40cc8e64816702540478e6d046e39c202ec2310052003c001808f00ba037c06e948b094a12841db80bd016606a496087150c76196c14e87bb04e20b1c260405d846200a4007800300ba07cc05e81150cb252249bb836d296d04561c381f32806023c04990cd1c7e09d49b69159022909d6049808f03e606a470e8e4520a639040ccc4e30175045681d8033022a455c955846a817b08c401493f30766023c00180931c8e08c49f98e450052003c11b8e3e80bb08c4014800f0006023c2ed93f300ba196c1d987bb132e09c405984c1035209d202ec2310052003c2ed93f300ba221c05992c10e2a18ea059c23127e600a400780030122023c7168e2f046e38a202ec2310052176c9f98003070e024404780b30a4e) (ReplayFast.packedGroup 6 0xbf40538b7a828f0c3c18a8a84810331dc0408cd90baa19a43ff874b175e051c12693f11681051e5d7808119b2175433487ff0e960f8c5a0946100622afa071c5d303e102060408b4101c628dc659812b19861314420824d21c610440dd4117869244a2071c11709de038a08bc08101c61b1408d40e38972334a040c0e3010200fc3638b410cfa335c5d78337014e11f455f408198820c540408a3700fa335c2e684b919a61b142598c9b041a148c34c80ff063a20b416085de81ff083c6e340e987024b52071c081175e28dc66b826124b20ada040ccd70b9a12e466986c509de00fc5d78c4104c20c549238fa11efa000418e919b105a55cc33990591b7a4a1c76e805197ee11aa01cce3d0f160abc7ae4025804a00e40bb8ffe80730144012808102aa03fc79e81011f86038c6b48e5b1d5205a46d286f70e56045c7f080391dc2061c0ec8817035215841de9535050e13c201cc16d1ffd00960a3805101fe3cf40808fc301c635a472d8ff700d6123c0748089225a4ec401c8f6d1fda4c846a082b1009e0094184820081d33ffc001805101020554247806b01fe3cf40808fc301c635a472d816d02ee3b8475481d901d2400c0b481a91b4a0ef41df86f11fc21e446bc82e1200905a67e18e5b05520ac49ae91751ed903a60ec856302d101460018d691cb6022c82d910f02aa01447b68ea9032a400c0cc8ff7093603a437a87291ffe05b40be8ee11d8e3cf408484e301ce354c6d2820b0e023f0c15483bd05b20c6a0ccd05b24a600846b481990869065682d8021032a47fc7fb40e982aa1c447ff816d01d23b820cad2531fda0fdc82d80391ad2396c23a8db3087e06520ccc48b1fda396c2508ffb26420fe41ed8db282af0e0c363819907e60c640ab910f0b1506669b186c7070606ac23b8ec1033206ae01f817d23aa162a0d4c1551ad205dc72d92df0969055e0ab8199862e0c641c186c726c611dc143827705263d5a0abc3830d8e4d8c23b8ec081b30eac18c9313280a177a003c65d05fa196405d835101b21b0c32e863519ce001c3ed83ef01be1aec116906482a3491c0534149974a0cdc55b4137975a0cdc55e41218d16190440887bd22d6063c1ba810394f20cdc5af40c388ae028205ec5dd0a161a6205dc0d90d8602ec1f5931307da086c0819015270215a4a0940bb8cba1b0c23b80bb0a521aec1f683eb02064c4c05e8219280902f632e8659000202f42e886590cba17649d640bd8be236ac122852b017902ee36183ed0cba11dc05d40bd814e2e9205dc0c3017607fc32e8643017a512c66240bd8d86196432e80bc823f33040538b9e8177030c0ff865d0176385c5d480a7199d02ee0ff80c311d6028436186590cba17642c580bb049a39ec5d840c38d86196432e85f1017b176405dc0010cba162405e8eb9026e1ab405d40bda0ca156405dd0030b323fd204ac6590cba461202dc05b141649741aa8a3a81230e9c1c286c3135e0a7c69a928701520ddc0fb940480b7016c51a868b013e0ef432080911442025405f85e71eb21a4485087470176162c1268335064e00a44e0914f20560e2414882da8177170c02d8091013e190451a868b1442179c3e987e9012a02fc18a80130c3634344e040b7864e0b6a04ac05b0122288451a8a27012a09342c784110db102560488a21243a027a048c031138217a4048804b00b6027c6b2824d0b1e104410b40918702016c51a809f144e024404a803113810256345864119de08ac1c487bd06ee063c9fc925a8123016c51a83810d16027c320886905220a7c4e085e90626410c677824d0712163c9d4841923c5016e0488a41016e016c98e8094816f02445208095006227043468357013e190423193fd278617b499793ce812b024452081411ce5024e09380568123024405f869b077a024c365901681270c5404880bf013e21a44f6801922b650fa048c38f013e0cac60289c1012203dc51040918bce027c32081bc811f18fc348408d861e209a02ec4250856031a007c5350bee213a001c00f000601743ff85d1206644fc473400f801e000c02e87ff237e1eec046808f01260e4c18a9033216e22444378625016d023602e87ff0006023481988be811b01743ff87570006003c049808d0c9656ec482827b0cc5023602e87ff0006023408f8662811b1744001405d811a02443af8031113e354402e4091817a093404a80bb012102563a0800f011e024c43d830d0569024643b886d012a02443db925b11021d7c6a881a510e102f63db875f0006024404a83e302ae02ee04780bb001d0236001846d011a0f8c3a58741049a04840a4408d88da02f4126808c817b0f8c001408d88da1d7c3a5808d27e2354401488be811b1edc3af800f011a024c44880bd205e030c44a4121811e024c7af400f8006003c85b80030c96047e32488d2817b024404a80bc801f1ffc3db875f001e024404a812102a21b0c014811f153a354405e415182421ff481b81510bda066444888b9086200a444a419982421ffc3af8d510052047a0a8c1210ffe1d7c0cc87ff0ebe35440a841998122024c44888b9250e0d8c44a4151a50e047a0a4c14910dd048604880030ffe1edc3af8095024221bc0a883e302af21b443d8d5124b621c40d2888082a31ffc3a5824d02934fc443641218bd21ffc3a09292823f00c492e88f10173))))) (q (q (q (ReplayFast.packedGroup 6 0x8c83f8007001209548e186c30706199c01d8d9d06fd00ee01180070cc217648e1834500764a64116403b8d86008c00386610bb241fc00491c30706199c1f7831905264f042c44007800e093401d400780d617440038075068a199c33487ff100a1d2c3d28737226a07b473d8b5716aa2d643248d3111d64994265852b1c1a0d6414781d701e6042c257830903e901ae05084b70cce0ef45e88b19162e521c097403b8cce4fdc1d24007804600ec003831903560a4c06c40078d86008c5e8838300d600ec9a180070cce02ec67480a91b2105ce8d092c1217502ee30093af277a2872035c02307064d0c01d83ab0752001c36183d104460e648e894268077001c01186c30706199c01d8d6107dd00ee33084f10046001c36186b9067a0d1483f86670cc235842ab8545019e07ec1a88185007621940d5922d21f900ee00386670d863584330802320fe15141a886b9067a155c0fd8185019e52640118319000e0d1433393f7074a08cc9168293006e2fdc2f140078cc21974a5380230cba0e942c380bb062e452c18c82930706001c83f82a90cc2174482e90e109e23edc73a90191f420bbc6fa836305c601ac1af803b0d5a3bbc1a7900f204605cc7a581db10bd0d8e011865d074a02ec82e85d1062e452c18c82930706001c1de8fb71cea40647d082ef20420b8c035815509360d7c1a7900f29223d2c0ed83de86bf0f3c7ca40bb8cc245b4011865d074a0e0c05d85dd0b1241fc23c8255211e1b4a1a2c02900470d1401180050749008e011866706bb3c6491f84d3269d0d16361802324ba0d1433083a728e2199c5fd9081063d008e92e802281771abc33086c301760fbc114835080470d745e883e30cce008c86f91b086bb18dc3308d711d5a45b4aa64359a1a24e6495f4355839e4e240e9434f87c202ea19ec6b909561ada18dd133090d0c46012930c85f71984278422d8b1208b4a3693750bb90bbe3308f2485db4cc49cc944c85c34fc489a8b5285b7437c2c542d98ca6108a16ac53106850b4e1308ade821f043c568413982721ffc9fa4139806218f458f85e700524c5c57740d7827200c406b40e3872a0ca43bd87530dc60f048e593f081af2ad45d180e3186a0c342f48b350c8251841288329214247d481e81991a420e245f9829101ae3302071c2d5166a0b4c01f82d909de28b4063807d05b6038c55a42db90a60b4a16cc2d91922331425880c685b3212416942d5966a0ca45d142d38be22cd41698ab507060b54662904919821a2c2e891c307c6093419e8c9085ab17c41698ab5006212dc64842d38cc22e8c2f8952516690b3e126884085930e0492042bb98160aec2598c1885770aec615803115022d9c19b8af8853b2d9c57c8329057630ac330829c858f0e048f142bb855630b45b38c0b0b9e0aec57c82c19bbe45f4126812725420f8a15dcaf915020aac6168b670c96302c2e792ec856f18e493a42b58bae196c7c942b184d216ea157c2c90fc50a762c98c2d0bb246fc3ff874b281e0cd213bd0730c62248213ad283159d09ce0a6917484cb17a452b425da7520f8a11fc4f1177108f625b8ae6846f17a4538423384ae3f441f1423189720052116d08f295e0cca115cb1507362b92001c00323dd08660019008820b000c082421780064782107c0031d2d083600195148403000c18841f7800612ea0fac003221107ce001870083e3000c1ce40178006005a0f5c0030dfd07561878315151906fe7878fab06b23ee2031c54d00c506ee55b80030bd20c4c30986410d221dec8b081db0fee1d144bd80c703764f3c25980f5095a17b417686ff0bbe1bcc148902b21ee33ca0ddc5d3018d06c61b79196835f329c6498c8b253e327a0b4c1f503ee4dda0b3c67d0409047e0b380810d7e196408f84ef060e046c98294b502d206bc0d881470376015ca088abb167a170c194825103e215f42c38f608377059c0d8814701021afc277811b00ae2eac21382ce8363020435f842c835f30c45cf8cc1062a53c20b4c0810d7e059c216831c823f059c040865925a63e4c1a585d7296a047c4f380a71465047e04094b5023e015c98286bf0cb2223c0b481af037505a60b48ad882cf020432c8057135a06c404f8b3105562cf42e9842715b252d40b380a6836300fc02b80810cb226b40d88a29055628cc98285d3084e28cc4f394b5036709840d941b1810219644d68081007e015c1559305036206ee5ca8bab173e04ac2e9807d084e06ec33e8ea526fe373a0ddcdeb26fe3aca0d9c0010cfa3e720d8c05701024c1435f8659111e52d40d78ca9023e33042e9807d025619f41308e9d26fe36c20d7c329027a06bc09587d70e2e4bfa0d7ccaf04c2109c76641958b9a08f203bc03f25a5015e0ca805700ed06b69f892ee80af2c34a8e802917a60cac2e890b721a61ffc093874b0ebe0cd4126805707c506ae5e883e280ef020403b8c7483530c4c82b419987e240aa0cac081152617a403b8c7500da3d6c9a48b7a830f17245484169814e2cf203bc07716f605a467b8c7282d32c3418a917f066e15445e940778cb2303c0b489ad055601dc639416982d2303a03bcc0f007e28440c3867d16f62c3462e812b0b26172419b8261296a3a74549937f02c641fc6d88ed3037e01dc4598f28830f2dec35f87e303aa31ca0b4c03f055613cc639834906ce) (ReplayFast.packedGroup 6 0x44ea0d6c059021d059e05981670ba240cc0a881ad15ea0b0453e41ad8ffa40dc3ff875f016600240d58ddf049a0f8c2c7841100622a6c5478633018d06ae5238b1500522b940cfc54b0861059e087800916c505462f4806d266902ce0598b128293190413f40b3860a02cc60a806d02920e1c0a88bd91b7610da0a8c029029302cc1908a9904a20c140598c150c8201b43488d6519de410c3a98bd907120a4405b8334816705245ec925d18f60c14589864100522e0454c84b718b206945e88c75190602cc32887bd147e318a0a4cb1324ba052463d8031097d05262b28a98825f04f416541218caa44ec86090b081e3098452140998cc20e942ec8272811b0cbc93d40878336026403090d7280a381a037c527033e02641c081df054a0dc418d803680cb02641c083e30b1e077c20c82a506de319202cc0590052001c004885b070216242c5814d212a55348ba85df06f2248c30081df274901660328661011a001c078805908c6351c9e1918480b30194003808d01e20f8c9e18467049a002498985211e32016400f90710486090428685130bbe36bc3019069010e049c8a98a6f0242073c34a8009017642dc17685d11e3e01ba090c12720d219841a6831d124a550c05d82ed0142158c6814087a9621a543b586b90192021a02ccf190fde096419980590c76143428980831a8903c69898521070e2a74018823307c6095496b8d250d4e0ccc2ef85dd0a8648b42ff40658cc202340048149024200c41f180f1069a4414126800106fe04bc03287ff0ffa1d2c3aa80c302a208f413a85e715a6242458f41518ffe1d2c400863d05c23d640d6412f824200c40788149220a0dfc04683e3049a04bc00a9097092904be1f1824d025e39ec2e88aea825f250499886230c8e481c0358b5c8243174433481210ffe1e943a5808d0d3600540f680c30d1a09342c784110882015c1a08ab8824319a4404877b1002002431e869b02a20a740978d21024217a49628a5e82a319a434d812f0ffe1e9422084110b1e001c1ae4149800e180c9b985df05424eea09bc0a123f607b2090c4b9179d042e3008dfa81b3048491a408d802e05040048007011a54740858663029204dc360814101b10526360814116d60c94531413782823d14004951d0cc620243bd92eb14ea4b14542410b82821a6c2e78056811b04dc0048f450d16023414e93310bd2297c539928d0eee4b12046c1370d164cc47a285e9011a170c2e785c520722a5a046c13700123d140a080070cc61ffc3d284410822163c126923f1ba2042c04641379e8a002431e86490c9651e48348a6116ae3a0c2f4831323e103668cf8afc80df001c52582ba800f01bc00380d90cb2197492e85f1248e0b4c0f740d98c86196432e8009000e1b040378141230a10b4046c08d16022bf452285c50d16528a046c24d011a1a2c99885e914a2290c13085b8811b2cf414c8a4c80df001c36081410cba1964321808d01b201bc9cd84210ba2042e73d89411fa646ec13240d9811a001c360842d07c6093405dce7b14ba425a046c659000e0504046865d0d8217642c4858b029a4f042169174812317645b4406f800e005e360842c800f005c003806f0c8642dc3ff874b01220f8c12693f127ba425a048c017000e190c00a865d0d3602ec04885c50b9e3182048c4b900ae1a2ca518031151d01be003801509722c22003c017000e024406c80a1096e0f8c12686430cba42dc3fe8755100a1b7c3ff8741163e2b4c57b85c5050a2924037890915cd036604880170c8642dc3ff87a50216036426a410b87c6093491e87fe8123190c00b90b70ffe1e9408580bb0d3602442088441025f12e402b4121895e4e2a085c0170176190c85b87ff0f4a32fc06cc411012102f601181c2817718d49fe86ad2511005e32c80170cba17c42e482d309e2176492c8fa08123196432e94a680df18dc93b86af250d005e32c865d0be201bc00b8bb3066e2b0c0188091012b00a40f640918cb2331c2628c9f0bce01ae3468d65228e4c2200bc06f0cb219742f8808d0122005c0a493d9098a01ac081930908224f648ad8d6480d719649ec865d0be2052431b835711520e0409b852b00d60d34a00831d02421ac47e0406b86ae19649ec865d0be2052431b83a70241005e046806f0052196432e85f1002e2a74361834d096e05445c740178cb219742f88643096e2e3c649895319322f94194825f00d6025409681290b0616041268017066a1e5c3a487510f6a1ea481690ef21210246345868d012200a434686590cba17c49ab8b5f248e2a74a4b80a68123196432e85f1026e22a4081408d8cb202340188bd1069a500415c408d8cb219742f88fa7248e46141268031011a2f44156408d94d217242f4808c80df196432e85f117360cdc5578969248e029c1a6809117da46141268d650bce00c4645406b8d1a0b64964874908221002028d0d925f100ee0b384488047008c32e86c30bf61adc1e883cd0446197436185fb0bca01bc9f38d26807338f401c8e351c91008e361803b0cb2008c2ee8d6727e6522c1d383cd017a0142011c023007608a424e403b804600242a94023843608bca0b85dd26260504361802320fe0ffc35b86bb29924d6c8b682da804715a49ba93f30bb100263618661004641fc00391c3001215a410d822f282e01bc1e385dc8013)) (q (ReplayFast.packedGroup 6 0x17a45ca815501ab2ea40828b9e8007035434d80fb0552000c2b081148093171c00640038092000c08781118d8a0abc08d404981f603540248caf02462e52024c0fb04a2012409580fb01aa0cec3a786df001a0a545d585e90b8e070a07dc0fb0222000e06a80031751044607d80d50092000c5ca875d173d03ee07d8ab301aa03ec53183950652012485987570fae2aa207dc853021d035607d8049021e02041de92d301aa043c02b808119ee13cc4298ab301e62aea06ac10f0d7e298c21680d481f70aa4087811f035903ce32c86bf260e171c2138159025d01260878049137e03cc04089e719ee0cdc51940f3809226fc34f89e68093043c4298049021e020402b94890966286a024c9e700070ca41ca80f301f6289400187570eea208494e909307820f0c6bd945505ba14d40fb81110212401a001c3950d1219043a5875f0fa64fc49a08003049a04a402483c106060acc4df838705a2364c14f804a8093082410183290eee1dcc3ac9037253a424c91b945509260bac0f94003a68204a49f88049049a21641ca86510652043c480899525460f0c29b823b0eee1d6494e800309921f7c2c08841146503ee1ca86890c82081c862916f0ee640dc306923681e70e544c2801514622434922812b0e921d2c07d90370eea48dc6bd83c107860bac0ee849f01e608320d6c081021e0ef40d6950c81ab043c35f8659172a279c06a8ba8822b19040408689022a17a467781492746218c4f3411594c62aa44df8115157106b608785d7001a12e45d48ab9032a333a0a8c11f021d045e128830d0c824762087c10f022e06b45b590330ffe1d2c08b810f15fa5184542803100520f8c1268150835b043c0d68059010106b618a810f0ba244fc3ff880510121d0436f877b22be06b45ac802914c60a141288ad8835b0c54701810e82a3045c57e91351789045e92e8117001a054425c8ab882a3043c004800d0102173c7024117821e00c41f1824d00120204014925d022e05443a680b917bd056e37981ea82a300c424b41178ba2043e08780c71931043e0068031157a043c0ad8bf9022e497459f825102a22cfa0adc381001a056c0e5811682b700c455e9581167e00c455e8c3f0626043ca1f8bac82a330fc1898f90821f043c02b811789723342087cbad01021b049cd8bf9209e2af459f810f187e0e14705410f8bd20c4c1c58905207a0f04148824d0ef2177c99789dc818f12cc00640b380b2334418a812123ea0b3c66740a584620032036c007119501ae3448296809f0fd42b394c70bbd009e7ed800d0b0e10fc7ec400d801a4974013800d056a02ca013c06b16fe01ac609802700d63184036804f02564c9c063406d804e01b400680b30af214a41a1406d804e003403580b302b6320432c80a518263e4c2e180b300d60034320806d02c6214c54b40a5801a01ac0ad8c81016619644d68150804f02cc006806b1622009c58a86050bae0292013c0c7161202cc0358b11001a043c2918026821f043c262863f15a2194434d800d016636d457a82c915ca045c0278e110eae1b8c3af87f31052188208bc0b3001a15e4294899a821f2b4434d806b162202cc32d800d0d8a4f944d6822b15ca013c196859d282a2c32006c0b303ae003408b80b3093a00360068af50c822d8c0eb80b300da210412693e30bd2179c53e8031181100360d6800d162a043c0d6800d17060ca40eb80b300da4d94420410f8bce077c174400d821e075c32880b30cb60c5400685ed0bae0ac2087c1ad021d07be37c860f287d075e0eb80b300d631e4424824683af01ac58881ad00d632040638b7f18f20b5460941ad816633dc0358b7f00d631e40358b11016601b401584b7152e522462b415b855602ca035c06b035a056c0eb81df8062316a0ebc0b3096e214c63e406b835a01ac01481d680d706b401480b30d8e06b403585e70bde10b44248c5524ce313c20b82c480d702cc03581ef03be212458341ef9bd2077e320806b283a031a035c1ad0166214c03541d782b61d6c1ee815b021d01ae035815b182220c41ca810e80d706b40eb8015014202cc3639415005231c40f684c700d5075e0598853035b02cc0d683bd03ae0c4c0ef831d0b92053c6878d190cfa34520efc1ad03ae0c4c0ad806d0b92004c58a41d7835a056c54d8e891061070e2f794c2835b51d40d68a4702b6053c58a41ad835a17241738a8f038602cc01f925d09e5070e059815b153617bc43a803f09de031c54a84c50a6253644bc95211042208c25b87a50852434408887df025a083a0d6caf514fa056c60b815d8c82053a0adc15b016601b4a3a815d035a2d8c52d85e919de1f4c1c487e91ace17b40c341ad82b605740598593296a11bc18e85c904c23dfc000867d1ef9058e2f494fe82bb00a405986bf085a00c417a815d062a45fc5e681ec82bb056c60484b71821056e92e80b317a2164ca5a815b0692000413082f482b7164c05994b50046172401f804f05ea0984053815b0cfa428c794815d1b61056e2c994b504c2029c0d6867d26fe058c0ad41ad84c2029c33e8e9c83570c3c0094167864e519a0a8c0c7090a013a071ca91046a37f2059c0e3016605440d640e38166059c0d6864b00b2174433187ff0ffa20243af90370356070c0718a9a838702cc0b381ad00b21744325866310121dec1de80290eb6) (q (ReplayFast.packedGroup 6 0x32031c1410a9e018a038d3f30a9a359c0fe81410cb217742ef893523ee0d940388833296d01ae035800d010a03a425c8c32810b2bec0428031150609445e1808500620c2c5414085818e306a03fc65910a6050407493bb278101ae61b863d00fe2004035808518721a240188e011505021602c8c3680d7306c61b805918724f4c035407f986e01644584027a26a44dc12680928033050400140098032019400485870049002600c8065013e0934330800d001205b47ff8fe9221e10fc2ec80c91fe616bc9c793910c750026032809f049a0024aba90788013006433084f100ca46e4000905d00a601d404f815500b20934006807f010a05b40bb911b2376002433187ff0e960934208858708a63b8479e8fc31d52123c0ec80f505ba4fc410c4009813e01fc0bb816d00ca014c04291b920ba016400680ad1d460f548878d69001254d401380bf1f7610fc7de40bf800201a405f843f091e3cd476c833f03e102fe7f28f371db6395c42b8170815b03ec0124009a2d2002203fc06520ba19840068fff0b0e3fa42ec843f1fe616ac800401980323ffc00680650b0e03ec926401980ca003400c802d840a161c986401980ca093401681150ffe1d2c89a87fd0f5a107c17d8ddf00b22e744678b5517264974892800300320422016c02d01f601940168587016500b6032800d0b120534208810f000600b498691891a86147c85a846304b601fc9ed409f8cc2003404f85d5017e02b417740bf817e1984032800d06a2027c2c3925d09f64ba205fc66100ca0d44896809f1ba602b692e84fa813f0034032811f0b9e4c4c330805906a6093433487ff0e96048c03e809f226a02fc05692870bda12cc0b04123a25a13dc6e9411f801a173c02c8065049a047c15d93d3024604bc7028b04825f4e6473d812b13bd048e98f8a44823f016433488050dbe1ffc3a5874100ca0934142811f1562270c52a924514d5047e33487ff0e82201436f8065049a0a14404877b1bf2297c5219089025626ca004c0090d920fa493e90ea82131984006834d0b12081407dd10726450196084800307c6163c20880310ba218f40878115100203ec0328a5f0bd245ca032c0fb0ba200342c784110212000c08781150ffa40dc3ff875f0e9608c432283e304ba163c29385d124ba0a7491b83951af617b48a685290bbe17740ff829108f615ec1ad80c10d2a049c0e7934100ca2ba207dc5d10b1e10440848003021e0f8c01880fb00b2488c99a8b9c822b016489f8e810cc5043e37084408213016488d85d10cc60f8c12d81a527fa17b414885d1001a1ffc3af8109021e4974118410f80b230bc3f2933e82131ffc3d2805907c6162c12d846300620694813824b0212130c8864109a7fa4354a0540fb80b21a2c347861f0006198c0d287ff07962fba079c51f000503b602c8003088200544b280ed1562094459740ed80b2110400a8965241d010e3328e8b0c962e743828b90805f35a432183bd001a00bc2e78024805f19841a8816b02ea05ec0aa85cf23323adc7a58ef51cea1ffc02180e703b204243d284b504161ca4393870b0de604c493784de805b000c01680fb2382177c2c5802f253203b4079858921c20034304910f261903ee017929901da03cc349814d0b1225bc63440f38d26053407993ff075903ce2c591c1026641c2076c02f211e1622017c14d0b164c4c23193fd04b6090c691928909561a9c6de402d8d2605342c59313000603b4ac78d23005e0fd4231825b1a8e4a248bb9067005900be0769313029a563c2c4802f0052423c691869327aa00dc4b783ad1356100c00686950d262194079802d20920c4480685d520f503b6a4280ec81e71a4c9d086c9050103b60a685890b164dd420e936b177d035620a82688103164479940739fee09f46e7402f8d2a189c3498287005e01cc9ba865b050e01cc94c8dd9005a1452039c65b1bb216242c5931308c608849fe901b0422105447c84d11a864a22017c287005e118ca80954c805f4a649ba8c68800701cc001810f001a12cc60e8081005e30f2040c073000600345b58081141230c409e8657059a0aec21384ed0f5e1d2c9228afc810301cc001810f00ae213461d4073818e043c040836901aa2e2458d8c85191e286c194812b027a1f5c38b807302bd0356424810e8103043c424808081670814006408180ae3252039d3470019000e04080b300e6000c006810f0cb6175c1838d6d0aaa471c2e990208103000c0878b3d01da020435f80d481db000c4b98ad881ab000c598800d167a109c059810f15b2196498394b52b9102ce0398003166200340878ad909de028459380ed0102196435f85d301662cf40289307084e06ca059c003021e003403984ef01422cc456c8b2701da33dc04040738006043c1de805701420ad40018b31164e131400683bd00e62b6409e8657021e2cf40798427010213b489c8e9080af12e400640038006015c1ca86890c82043c0a48cef03de179c1268841016600c40908c9681670ef455d81471071015e001815100ae043c04080b32912251a059c05702a212e402b8081021e02cc55c8389032a359c2fd8cce800719041de80030102015c18a85d301aa298c18e810f02c6346c688867d1a2d0356087948909662e22001cb950006055408780fb14c600c45c485e710a6035207dc10f109a) (ReplayFast.packedGroup 6 0x3621f800c845711140064229895a0032111c4bd00190886221800c8437111c0064219889a003203dc07b00190846228800c80fb01f4006420f88960032001c5170005083628c80028417146c001420988c6000a102c467000506760ce8002840711a400141fd8a8e000a0d1c1a3000507ee267800283ef134400141f58a42000a0f9c37d074507c632e941e83df1a348f541e782d604bca5e800c837b00a40f3813300ca072c7d381ef0a3a4e040de41ef806207ae227814a83cf3e9c00180650d12072c40887bd03ce17b42ee8455271a05aa0dec1bd0271079e00181cb1f4e40a40b541cb8396179c018814a83cb015c05041df86560ca404841a185c2052a01dc1a100050026004803a8207002408141af801206ba0ddc0090375016e004805a83bb0024122413b801204ea0ebc0090be1072e004947e838700242a941b380124f620d6c00923bd06960049400832b00242d8417b801241ea0bac009287905ce004945082e3002446f416d801226620b5c009166d058e0048bca82c30024622415f8012322a0acc009171d05460048aa48297002459041478012324a0a0c009184104f60048c9e82730024581413380122bc2098c00915bd04be0048b2c825300245b8412580122e6a091c009155d047e0048ac2822b0024545410f80122b2a084c009176503d60048c4c81e3002465340ef8012301a076c0091999038e0048cde818700245dd40bb801232f204fc00917c902660048a78812300245af407f80122fb2032c009169901660048a68809f002455b40258012294a008c12b2419003e7d880028013002402c800f165e0094032400980fe003c008803107c6093401280090ba21d345f5809103da4974959804f0575024603f85d1001e0094008803107c609343a684b717b901fe007801100620f8c1268059241d003e008809124ba002402c948d0062009485b807f001e028425b8ad316461f2c573400f8122002402c948d216e004401883e3049a027c145866119c600041a8815500fe1744402873705120c2407787fd0eaa40dc3ff874b24ba009489a81ed0132526c194927f068e12dc09481e517ce003ca6c81f280ff1ffc3a5801124ba00c41f1824d004a002403f409f80120164a4690b70ffe1d2c008809124ba00c41f1824d004a027c03fc07f0bce02ec90c80b8817700440048138813f098404c9135089e2b4a04cc1ed096e2d4a048c011001200c41f180590cc213e41a682bf01220044004803107c6338c330834d0002026413085cb049a0164012827516e61d345a740998022002401883e319c619841a6800100b213e415f80250766244c7dc827b0bb23f82027c31503cd004602c809924ba002402785d119561ffc3db874b074a009440580030a4e1f4422a824d070a523404f925b031e1c8c8ba85df0bda46dc05d91350022421452a40bb83da421453d409f80b2026492e8009009e174465587fd206e1ffc3a583a5004a202c001824d002a54b4909814a809f016400485d11956201436f87ff0e820e94126802501c651246f78237009e0f4a04cc5d100b219840048cab100a1b7c3ff874b0e820e941269247004a0d3400080e300a603c4528402580b20092038c2f704da0bf44b54025870200243308029004a02642ec8f570bbe05341808cfe80cb002456a8ae90f962caa029d3f1226a295a027ca5d0f965062021c30f062a2a22017c31514b100b698980cb01b60a8c9f74025a1be3142004c661001a1754012802d069a002425c80a0805b003401280d50cc200b42c4814d008646242df84f1005e4cea021c5890822009400685d50cd21ff481b87ff0f4a019402785ed008608840764043804a00342ea86690ffe1d2c032824d005212e4061402d805a0e0c032825704aa009402c809f0cc200a410f804322ee0afc02980dd135644ac96b81250d260d52029c02d0cc20194012803100860a6c15f9177013e087c01483830b0e00342ea8053283601c42d48497047e1774004846b02ea00cc1dd4071805a00c4a0d80650cc2009402182bf22ee00a42c3809f043e00342ea8661092e08fc004910f02ea03240b983ba80a7095c12a8587262614849e29107081d010e2c385df196216ac021402d80ca027c0168221245645d412c85df0b5248fa021d10f00e100b603290df1e32161c012800d0baa00b402185df0b5616a42f180590cd21ffc330824d2626014c1be89230c7243a4038c4f10109014e07a80bb00e1010e032917500a600942c39107001a198411f402d80ca093402c800d01ea1754001868b0085009692e806501aa00342ea8661069a00942c38669100a1cdc004824d01f6081403a8d69051e4184259831515ed00960068589004a3b048cd91e7005903d605d944c817f13d404240ad87021c8c8ee407f97c644d458f4077a82a000a038c63d0fa63a2cac3405f96ca308a028c5d300190106209800c80772fb49068b2c80430144020805f00ee0034429803b240647fc01a802104b20d82020c07709de010402fc05f295e01fa02fd25d00be180c038405f80ee4d64028856d0a9a153c27781410cb2038405590d701d202b402f81c8815b48b49da40519a5e050436280770cb20aac02880ad09de4ec44298f9306960c7403c40ad80ee13bc00686590d8a010401d82ab260d01de42680768127190488540859772)))) (q (q (ReplayFast.packedGroup 6 0xcac996800700b602fc0ff821d0426505c2ee85df26e60a442d38a9f0d7902fe00581b3039600a4035832b0bce02fc85080e5031e16dc09380b4817f06cc1c381cb005201ac19584c7001644dc89a8127049a07342c7818f08224a6c07240bd83660e1c76180b1039600a4035832b0bce1b0c011800702be4cb402d80d5017a049c05f81a1049a163c961814709e214acaa38279030a37cc1e789a5015902fe98981cb0366179c014806b070e3b0c0588023000e057c05e80a9098e4a12054c12d024e1b0c19584110b1e093419a874921421ed407280d9031e14a40e486b90d6a02a474240bd8bce057c0d981cb005201ac05ac25f028d02c62f3813c80970c744db81bf009502b6925833d18d902ae6be821b1fea3c5427f8ff0813b08ac10d8dd6812f094402c4063a4ba17b41ab85df0d8208cc00391f700c61ad2043c1cb1f4e1fc43d381e680df179c0a0402d800e1a4c19e8a6f0d6e17ec00181f50d2e162c2c784111e42049c01682d7232e49540c190e5030900b60038693067a29bc2928697012e2694278802c80d7179c04f4065802a013625b815e805b4b0c0c2400f896e038a005c5250a4e070a001c02d0bd2019492e806b0a4e002c0268003001e063c076824880d7000c345802d00d60564015814a80d700b4032925d00061a2c25b810900560282032c0030d1600b403285e9025252cc09c4065805a17a4001800f0c7e1a2c01683810d221d4c032813102ce045a032c029034a003c31f8eeb009a00b40618029045e000c34594b300c900b6014806b070201bc04e831d0a4a02ac01680c9033602b40e8834d01aa416c9e3402d8052021c0a8806b070201bc705802d077102ae014808702a20e04035806f1c16043c18e81a5022a01641a683951f710276014808702a20e04035806f1c16043c08a81a503ae20e402c4087805201bc08a806b0bce016401281491e8a043a037d25d00d700a400dc057023d003e028802902460c3c001868b002604ba001c1a30005002e0148381011a000c00580cd001e1cbc9bc801b06ea0f241fa804d262631b4076865f00d60ff427a8ffc80d700dc31d840724ad006e989894d0832495a007c04d26260e0434c800f01ba0ef404d808d00060d5c1ec821f24720f944c485dd0bfa12ac13580ed1dbe3f047ef8f171b4e043416f917a801f0334014838108be1194250937907b2087c1639273222e02fa005c38100520134989809b010e073c397800f001603e400180ab131a03f422a81cd024e006c1c480ed1d76120c0d7401b87021014204808524d20fa2005c381011a002c05a806b03e5003e1c093130136021c0e7872f001e0e040e780ab0385003e0149313016a07cc4a684190901000e02681f50006027406280cf01a2034c00d820d24ba156a001c38103ea1a64026800f24ba02c4046806f000618e40fb837506f200dc17c92fa80070e040fa806f011a00a4001820b0ade08240e7872f016a54d463240b1a4ba0e040fa804d01ba07f415b8002801f0e040fa8699009a026c0078205041a12ac2ee409b87020a8c73f8376801f07d40378381011a026c3978c65129a00dc1bc800f20622c2a04dc6cb010f0854635404d870201340d181f5011a1a640378087013a0744123408783ea068c1c0820d04161aac131406f83f6080c105404d800e00a4026931303664e6c03786a90d56177c2ee82a5256a0462037cbd10702026ca94837506e60a8c15280b124ae163c0708087015601ba04dc32f013602c620c841b18c9026e197806b866202c2026c04d0052135c035404d81360134361939b0179013601483811d86041c148804d08aa1a2c26b81d71f4e1fdc36f816b06ea17742f686a9273606440c3824482d7041c01483811d86001c15292b502ea1a2c7d388110f7a063c28185290d7a17b4148816b0323047c0d4816082d700a47d384d702ea041c00382a5256a1a2c40887bd031e140c29486bd0bda1fdc36f81d722d605ac0c3811482d700a40b5416d84860422083d3f90099026e014831d2a520e040038ec30d860e9c11f947080d7176484a404d809a05d434583811d863e9c34888110ea61ef4283818f06ee0de419385e30bbe1804354939b131a01ac0f54083896e052a035c40527a1013601483811d86013486f94a5038501367d3817507020134294868b10221ef4283818f000e026c035836b129a1ae40418693047501ae7d3817507020134294868b10221ef4283818f0232001ca38952906ea01ac125939a80d70e04761802902ea1a2c7d388110f7a141c0c783752a520134294811903c6001ca3882a501360a441ab82550d261ad42f68195006e041c0c8871f00d605ac295853902da047c100905682d706ec0b5406b82c240b403541958d1605342e18195046e3e9c9e742558d32092e88f85dc8233001c0148381054a0a8c04d85db0d7a1ad41d7836b0d2618ec9f48119131a092c0e8c7230475046622f80e121ae02ac0e781d114de0462125d075245a52c2123c2c7006e1aac0074245896e0542121c4b702b108fe19e924a812f025c931423d862a050211dd2730b1d08360d181f5041908de0b084b7028108d687e91848467001c35b4231835a03d40bd8cee845f17a408741898312086c1158d948313363c1088f4682e713dc0c4868081db05cc071852b01d908b607982090419) (q (ReplayFast.packedGroup 6 0x62c82e83ed05e600fc059804d008e0594141404d80064d8c0ab947a808f000c059906f2756534400080471a5a480a023c0691ade011c03d82191e6a3f9c76c8fef1fd612640ec82eb0ac6085a023cd8b1b9a34dc6b592dd008e0764904403d893a000a00ec003007e0134a9d84f3000600f4031804d070a1b1c1f9831907f60fb4179801d05861a640dc81c7030607e4917912f210601943988659032602ca032d08f27d90076001803d00c601341c286c707e60c641fd83ed003a01949c1806b036a01b48c489630bba23bc055406d8006013401e80b301f6055a032c1d30392060c0d8842e807b000c1c286c707e6013418c83ed007e00f44358d6920b601940e98b8506de10ba026c0030d8e0e141f683f305e6436c00186c7070a0fb41f9806321e20bcc894804d295e423c03795af0392467495a806d1ead01be00183850d8e0fcc03183ed05e60c7c894801d083a258c037806d0c121772037c003070a1b1c8d7865910c90136001912900060e1436383f32346013200ec003003a1b1c1c283ed026a4fb40c1406b80061b1c03b40659ad254e2031c8490005016e155800280b3000c1a4849c809f013c108820f04563782027c04f1bca00346f5404f8432086c809404d887602ca01dc09d1b9e02741088ff6806f000c32d85d722a2438a016c26f04da036c8d940238006439c420401b8a62035a00bcca504c22e42008c09d1fed003e10d8ef08013000404e8072800b1dac05691a52495000e001800524ba0792001c005002e000c002953b0c82006c004802d00620194095800f027a03c40118146801f0014001953b005a0044007402d8012049c00280032a7600a40f6807f0256016c10f92ab007500460028009000654ec01481ad003600c4032812b00b6087c1c286410d221d4c4079121002207d447f839b02d90046320801b101e448490c8821005a190400d8c8d048500260018029003600240d682768007000c008810f0aca03ba008c00524ba06b4008809900560242008c64100361594091811f0022008c027402d81c6067c0844025a2c20944005c6410d221d4c89a944303b61fdc3a28ced20860af409682e501ce028c1d087690de1001600180250036001400580bb05760524092402784124d54116400b803600940ef8037000a05ec0058027005a301402c402d82f6009c32081490462043a013c641025200b407a400b800a05ec01b868d004a190400d800b025203d4328808f1eaa1d9c2f682f123f5002e002817b006e00940058027009a03dc0ac404d870e002c6ee4027870e006c33781491bba03c2002c025000a00dc34686410036203c34891210ea6013403180270229018e01b85650049013601b80250c82006c34686910ea61fdc3a2880f22420014236800b009a05c403182911be247ec0c781e1071a01ac03780590626094c679905701d6028c249815a80df006c320868d0d221d4c4079121004e0012035c3392056049c8c6805880c700146b2824d0ee2025a026c64107cd00de012801b006e013404c80050122018c6e082090d1600aa031c10303ad01360188004806f058c048814901dd00960128003026500b6328868d1dd9009609c813107163e9c346801b101e07bc890818f205e0a4401281bd000a386c9b681ff0789009609c81311f4e1a341c58cef0049008e70c81048037006c01185610385006e01885e90046158400d40238bd2000c01181b3023e1c0c92e8115039600b4085843503e20c54210800324ba072c2f48115013240f402c402d8bd2045404c822f005a1d7c3ba81a522bd00b62f4813b013247ec1178291073e17a409d8115034a1184a3740238006179c0188037016203c4035953b028213e41c78291004647ec0e5402382821d7c3ba823d22bd005e5e88005800a005c011802d010d005e00b8005006e018c02d808300220132031c063043e008c01b801700c61b0c82681f50ac23e9c002868d0fe21e9c9898007005a483403280a900dd021e2b2815080df057c848814680c700b401b80050d1a3e9c348877b028200149628158805b12dc00b4023800a1a34043814a803308948654017802e0064005904c8033005c00c8023000a1a340b080a10c8204f48c89121006e359412692190eea1a546c9810880471b0421680168033005ca9d80172416005c011800503ae17240eb80190d8641f49898383021203540ee80a706a2018c1f78303062e01bc3a78737005a0a22037d135005b0934016801480c70e0c1ab8389079e26443ab874b0ebe44d4adc8136803354ec0504017802e018c92e801880c749740504017800a00dc00b802502720c4c18e834d0262343c6c34017802e006608f8251000a00dc6b24017800a1594002868d006e04540318d65049a162c2e18092800b000c00b8037013e04cc04c800503ae00642e481aa80331a2c00c80b8800b04cc04c8251061e19042fd85df000a0a440b181990c56410a00bc0290076005c0f6403b896e027a01bd313036602f401b806b04ce0e4c0d38203046900de2f380bd003202c40d981cb2626057c05f800b00de08f4061805b016a049c1c38037043a084ca0b85dd26e6081453740378b6e432c0e9803b033a505c05785dd23a6080c01b40b582be02d40e540c38256081c82240bf817a06cc0fa907e817b179c0af80bd00de06cc0e5802900d6) (ReplayFast.packedGroup 6 0x25a007c0070d12001432087530d22162c2f6860b0c1e3f2402085de801b03d400640058b16001c006800100ae028405d8005001a001c02b80a1022a02b4007801f0139003e02b80a1000e540c2c5800f0bda20bc350400f8b1201842ef814301a1001601f80050c7e00a41c48023001e053ca8f807e8047046434a94ef029a45d41b9401f90620f74047401784ae03348c480f0801f2b741ca809c800f0004003809b062a2cbc31f88bb001e16242c58061002e437c52a85e9003e2bcc8288389058d007e597863f0136361c570401781360c54570802915e6241414880d8801f001c000868d15e62b8400785890b16035403085a500522d2c84a825922ea0464468869501f5001e00f80250002007c02d8017000e00c425b8022802f007c003958f00b609b4007803100023e8425b8016800f016c003800100d23374090802901f9007e028801e80471724652401f810e000408b8fd5001f003400080bb0015001e00380010d1a2d8434585890b16018401482590702068c04640078002001c2f485e714d600c45c840078002190440887a9173a1f545d34005804e2cba000c045000a015c3b680f7007602fc00680010006002420884410f561dec0198189003e014400781d9130205541118037007208a489d8391042d001601d80bf001a00cc0008023016a000c003939b209e004400280f7023e00240e489a72a99011600180a4807700ec07980b500924a440224049816a00ec07982090d32422c2c540458412553201dc0bf001a000401d8009295e001c2c5806104b200a4910403b8eda03da01cc0c7171500de02b80c7014d00d60aa800c80030604000403382fe0002016c0b90001008e0bc80008043020c000401f82de000200cc06d00e60634034400f801e35da006c04d0001002600080850106013a000c00d00020084011801f0012006403c80b280130004011801f004200340044023806e00860008021015a00b49c780db004500b69cf863b01b607a2010c02d00010036000840d0019007e21c843b006603740a94019801a0004083810b02a64e3c21d811d007602bc31d400180b60002008c011006e162406f82ff23ce033a008c0e321ce00da000c0190022012c000804705fa339c3ed807100a90046022801f001a00449cd807100ca002476091e5021610f2008c527003e0034051806704e2339c1378ce304da4db406f8f65006a10f407780eb009200e400880650b361a640e281b70306353401040678a4e00c400080a3010e04fc6ae8ec1278e03ac2c39599061e03fc7de82211f750116293801f0186011c0848087278e161cacc80b2803f0034022801902ee05f46b480c10392007c065810104de0004025939b021a4d2c2a180c90c12015602b80fd1dad012e063805708ba327200fd25300cd0066292800d0176000c058804b1b1235a40e0808b276244b4044928f26fe4df40e492310196035c00c801f070243fc1538d6f0072007404089ba809703a402581110006028c87080551b9e04946e540558006028c00680bb00fa086c0768fda8097003405d80b10166012c0b9843b2406015406f937d018a3b02025c00d016602bc6a581110871003608180e1021610ec7f9800d009649547f440e1a002038407286090fb651148878fbe81f3015c087405f80ae02aa025cdd30432086c7f485591fe500fe01f91310135007602f80f91721001600e80048043007402540038042000a017c01d005d010e00e804280bf007402f4125803a5092074c0e90005048e00e827482230444001411f82d2000a07fc0ff0005046e00e92ae8233046c0014117803a075208ac3070005043e00e824e821b00748fb410b803a466a084d4890005041e00e915882071a1400140fd803a2fd207dc01d26f503e600e8b6481ef4c1400140f5909a000a078ce15000503be00e891281db00740cb40eb803a29b2073c01d1159039600e882c81c7210400140e1a0be000a06cc01d09f1035e00e953481a700745e040d1a5aa000a067d0ab00050336871800281934ddc00140c5803a455a061c287000502fe6b68002817b359c00140bb89de000a05cc679000502d635f800281631b1400140af8ce2000a056c65b000502ae00e8c428153007415d40a7803a307a051c01d0765027e00e8322813b0074580409b803a2c1204cc5d70005025e00e8b6e8123007452c408f803a2b3a043c01d0639020e33e800280ff0074522407b803a2a3203bc01d151101ce00e8a8680df007453f406d803a2db2035c01d189501a600e8c4680cb19dc0014063803a2d3a02cc01d15c5013600e834a808f52d40014041803a4c9201fc01d159a2ce2013c01d05760e5456a402590a6000a005c0570015005600186c502364d542ba400b8006028400a803f004a1044a54804100622b14871800b0d161a340f681a3004d002e00e8c47062619043488cef0ef645848ad800a804b00fc00a80a11e861164093942b147a268c29380250d161a340f683810346073404d802707ea29ba012c01d188e00c4562831308da00fc320869119de1dec012403f8bd2179c5628031194100f60638b1e803b497402c8003003a089c10f849c803b000c00e83850d8e0fcc031818b007a000c1c2836916f100f600183850d8e0fcc00e905d007a00fc2c3815700dd00fe0018155070a1b1c1f98063003a))) (q (ReplayFast.packedGroup 5 0x15c04a400d8012003c018800d0062000c06380571715003e018869b1062031c014801c801300240028001010e0c3c01085c31a2e004a004c0090006008c2c98009008e000c0438001001e015c039400f84c20084a064009800e002408b800f14d601ec8bf8a7b2736031c553400f800e00240028251066e17a46b28b61273600360638b9080130034004800f061a00ba007c0070bde001400681450002170c004869b0d120574853809327362972006c0090bde1a2400286410002170ca3b80908013001419b8007000a0f742f7832904c2570434d80eb2736031c0374007805a0002002c007000a0004010802d013207940018b4b007a40fc8b18adc800f164c002831500020084003800919ce1f6c7eb400980020084002831500ae028400180091efa098457080010042001418a80071fae164c02b80a100064b9c7e7805d002a39f47e385db1f5a34540a78397044608e2004c0070002008402b80a10006164c0728fa30bbe041c085800100421e2402081010225001e0008021000a0c5402b80a1000602c42c985ed002a177c4cb8271000e55cc073809f018a00244948eef0afd001e7be859f1f9d0016002807f000202640438021061e001c02381231ef9001e002807f0bd20c3c0008099013a014404d92a70fd61cd400381230519001e002807f0bd2000404c809d061e026c95387eb0e6a001c1268021010e01d423f4007800a01fc1878001013201440918288800b001400181e4800b026c0008099013a00a402c8417011d0006008800f000a001c2c5824d0d120004006802b23b60f7400b400d8002001432080070d12003404b8cef0032299a006c001001e001c2e485ef1ede20c441286df152200a40484001800a19040038001003e003400c814f0121003600f8001001e00a400385ef001a172434480050c824f3c011c05714c9007e0008389001e001432080070b1609343448097062a006453385e920864d7c14880b6803300a40074001801e00140038689072a00ac0008017805201da000c0a90b16338c007800d000a001c00085c90bde09847d480e5005216247bf8019082225e408d400f800a1904003858b049a1a2400f800f0d2235943bd875327e244ec031400f8046179c00f80050b1609340188017001e0b8200bc031002d008e00f8005000e162c1268689004617a40298749001e40dc056814d04b209042dd85ed2a0e1a82011c6410d2235943a993f100a633bc031401f801a00140038689006a000407e80d3003e03ac01585e90aca04145ab401f8002003407e8031096e0072007c749206e001c7b78001014600142c5824d001e1a843288b5d0c5e) (q (ReplayFast.packedGroup 3 0x24018808701d203bc051800100423f1a003c007000202642e180050012002c1948057015600341c4838b017a07b42f680110fd2440c00740118012000404c80050e965184007c029158100360048001013200140558007180a2b0406381091939002e00080990012002a003c00101320024003800b80ae2ec2003c0070002026400480ef00160014194800d015607b460280c7158219bc64e400d80020264004805f00020264002800900360d0a003c0010132002400380290085001e005868900020264004800500be03e4309800700520f4a003c0072735002600680090062009401b400d80120034012831522fe) (ReplayFast.packedGroup 2 0x404c8009000e000c005806b0d12025c002802b004a01da005c007004a002c003800300020264004800d072a003c564400b8016000404c8009018e2e32007c00504a2002c00380030002026400491db018e3292006c00101320024005800522761dd4063874b171a5184551400b862a001c00180010132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36850 : (runProg 6 (evenMask 217) (s36850,get4 s36850 0) p36850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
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
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h44 h46 h56 h64 h78 h84 h90 h91 h100 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u104 := (R u40 Z2030 40)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R (R Z7765 u28 28) u44 44),(R u1 Z3 1)⟩,⟨Z765,Z4824,Z765,Z765⟩,⟨(R u1 Z1675 1),Z5571,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u117 Z2865 117),Z6886,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z178,Z4223,Z178,Z178⟩,⟨(R u20 Z983 20),(R Z5237 u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5701 u100 100),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z3119 u122 122),Z7046,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z4402,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),(R Z5347 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2316 u46 46),Z6245,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3385,(R Z7333 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z592,(R Z4618 u107 107),Z592,Z592⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5452 u91 91) u100 100),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u57 Z2521 57),Z6773,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3633,(R Z7588 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3882,(R Z7849 u44 44),(R u65 Z23 65)⟩,⟨(R u78 Z797 78),Z4857,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1767,Z5606,Z1767,Z1767⟩,⟨(R u57 Z2939 57),Z6911,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4274 u90 90) u106 106),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u117 Z1062 117),Z5261,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2016 71),Z5737,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3233 u64 64),(R Z7128 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),Z4451,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1232 u120 120),(R Z5371 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6559 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3447,Z7404,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z632 78),Z4671,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1579,(R (R Z5474 u91 91) u107 107),Z1579,Z1579⟩,⟨Z2633,Z6807,Z2633,Z2633⟩,⟨Z3696,(R Z7628 u44 44),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3990 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),Z4903,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z5631,Z1821,Z1821⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6975,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4318 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1104,Z5293,Z1104,Z1104⟩,⟨(R u40 Z2052 40),(R Z5791 u107 107),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u126 Z3293 126),(R Z7192 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z512,(R Z4510 u100 100),Z512,Z512⟩,⟨Z1361,(R Z5396 u90 90),Z1361,Z1361⟩,⟨Z2425,Z6731,Z2425,Z2425⟩,⟨Z3528,Z7461,Z3528,Z3528⟩⟩,⟨⟨(R u78 Z692 78),Z4782,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5511 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u113 113),Z6831,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3750,(R Z7694 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z926 20),(R (R Z5213 u91 91) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u117 Z1903 117),(R (R Z5667 u100 100) u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z3071,Z7006,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),(R Z4362 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R (R Z5326 u90 90) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2204,Z5868,Z2204,Z2204⟩,⟨Z3337,(R Z7255 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z573,(R Z4570 u106 106),Z573,Z573⟩,⟨(R Z1472 u30 30),(R Z5430 u91 91),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,Z6749,Z2454,Z2454⟩,⟨Z3593,(R Z7518 u44 44),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4801 u91 91) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z5535,Z1649,Z1649⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6856,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3823,(R Z7739 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R Z7778 u44 44),(R u1 Z11 1)⟩,⟨Z778,Z4830,Z778,Z778⟩,⟨(R u65 Z1698 65),(R Z5587 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2876 u120 120),Z6890,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4246,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R u20 Z992 20) u28 28),Z5242,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5712 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7072 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4418,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2321,(R Z6411 u28 28),Z2321,Z2321⟩,⟨Z3413,Z7337,Z3413,Z3413⟩⟩,⟨⟨Z596,Z4630,Z596,Z596⟩,⟨Z1553,(R Z5456 u91 91),Z1553,Z1553⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6782,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3645,(R (R Z7593 u28 28) u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3886,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z801,(R Z4868 u107 107),Z801,Z801⟩,⟨Z1779,(R Z5610 u106 106),Z1779,Z1779⟩,⟨(R u57 Z2943 57),Z6923,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4282 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1076,(R Z5269 u106 106),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R (R Z5753 u106 106) u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3246,(R Z7135 u28 28),Z3246,Z3246⟩⟩,⟨⟨Z450,(R Z4470 u100 100),Z450,Z450⟩,⟨(R u57 Z1239 57),(R (R Z5375 u90 90) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2401,(R Z6691 u44 44),Z2401,Z2401⟩,⟨Z3471,Z7421,Z3471,Z3471⟩⟩,⟨⟨Z651,Z4704,Z651,Z651⟩,⟨Z1588,(R Z5481 u91 91),Z1588,Z1588⟩,⟨Z2644,Z6811,Z2644,Z2644⟩,⟨Z3713,Z7632,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3998,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z5197 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1828,Z5645,Z1828,Z1828⟩,⟨(R u57 Z3021 57),(R Z6982 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4327 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1110,Z5306,Z1110,Z1110⟩,⟨(R u57 Z2091 57),(R Z5809 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3306 126),(R Z7211 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z519,(R Z4519 u107 107),Z519,Z519⟩,⟨Z1439,(R Z5410 u90 90),Z1439,Z1439⟩,⟨Z2430,Z6735,Z2430,Z2430⟩,⟨Z3563,(R Z7483 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z699 78),(R Z4786 u90 90),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1633,Z5516,Z1633,Z1633⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6837,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,⟨Z3757,Z7703,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4044,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5220 u91 91),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u117 Z1914 117),(R (R Z5673 u100 100) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z7019,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4371,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R (R Z5330 u90 90) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2210 u44 44),Z5963,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3352,(R Z7268 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z579,(R Z4584 u106 106),Z579,Z579⟩,⟨Z1481,(R (R Z5434 u91 91) u107 107),Z1481,Z1481⟩,⟨Z2484,Z6753,Z2484,Z2484⟩,⟨Z3606,(R (R Z7527 u28 28) u44 44),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z725 7),(R Z4806 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1653,(R Z5544 u106 106),Z1653,Z1653⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6866,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3827,(R (R Z7744 u28 28) u44 44),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R Z7799 u44 44),(R u1 Z15 1)⟩,⟨Z783,(R Z4841 u100 100),Z783,Z783⟩,⟨Z1712,(R Z5591 u100 100),Z1712,Z1712⟩,⟨(R u56 (R u40 Z2884 40) 56),Z6894,(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4255 u90 90) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5249 u100 100) u107 107),Z1023,Z1023⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5720 u107 107),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7088,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),Z4427,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1196,(R (R Z5358 u90 90) u100 100),Z1196,Z1196⟩,⟨Z2336,(R Z6495 u28 28),Z2336,Z2336⟩,⟨Z3425,Z7347,Z3425,Z3425⟩⟩,⟨⟨(R Z620 u14 14),Z4646,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1558,(R Z5463 u91 91),Z1558,Z1558⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),(R Z6789 u44 44),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3661,(R Z7601 u44 44),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z809,Z4876,Z809,Z809⟩,⟨Z1790,(R Z5617 u107 107),Z1790,Z1790⟩,⟨(R u57 Z2947 57),Z6935,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4295 u90 90),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1088,(R Z5276 u106 106),Z1088,Z1088⟩,⟨(R u40 Z2041 40),(R Z5766 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3256,Z7155,Z3256,Z3256⟩⟩,⟨⟨(R Z462 u14 14),(R Z4481 u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5382 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2407,Z6717,Z2407,Z2407⟩,⟨Z3503,Z7443,Z3503,Z3503⟩⟩,⟨⟨(R u78 Z682 78),(R Z4768 u90 90),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1600 u91 91),(R Z5489 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2648,Z6816,Z2648,Z2648⟩,⟨Z3719,(R Z7650 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4007,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z875 20),(R Z5203 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u40 Z1837 40),(R (R Z5654 u100 100) u107 107),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u57 Z3031 57),Z6990,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4334 u91 91) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1124 u118 118),(R (R (R Z5315 u90 90) u91 91) u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,Z7224,Z3321,Z3321⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4535,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5419 u91 91) u100 100),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2441,Z6740,Z2441,Z2441⟩,⟨Z3569,Z7490,Z3569,Z3569⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4790 u90 90) u107 107),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1638,(R (R Z5523 u100 100) u107 107),Z1638,Z1638⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6842 u28 28),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,⟨Z3762,Z7716,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4199,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z969 u91 91),Z5224,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 Z1928 40),(R Z5680 u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z3105,Z7026,Z3105,Z3105⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4379,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1161 71),(R Z5338 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),Z6003,(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3372,Z7276,Z3372,Z3372⟩⟩,⟨⟨Z584,(R Z4591 u107 107),Z584,Z584⟩,⟨Z1490,(R Z5441 u91 91),Z1490,Z1490⟩,⟨Z2493,Z6758,Z2493,Z2493⟩,⟨Z3613,(R Z7548 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z740 71),Z4813,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1657,(R Z5552 u107 107),Z1657,Z1657⟩,⟨(R u56 Z2831 56),Z6872,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3833,(R Z7748 u28 28),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R Z7828 u44 44),(R u65 Z19 65)⟩,⟨Z790,(R Z4848 u100 100),Z790,Z790⟩,⟨(R u114 Z1744 114),(R Z5598 u106 106),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6899,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4263 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5256 u100 100),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1993 7),Z5730,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7103 u44 44),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4435 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,(R (R Z5364 u90 90) u107 107),Z1222,Z1222⟩,⟨(R Z2345 u125 125),Z6525,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3441,Z7367,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z626 78),Z4665,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1564,(R (R Z5468 u91 91) u106 106),Z1564,Z1564⟩,⟨Z2623,Z6795,Z2623,Z2623⟩,⟨Z3689,(R Z7614 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z3955,Z35,Z35⟩,⟨(R u1 Z823 1),Z4884,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5624 u107 107),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2963 121),Z6965,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4311 u90 90),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1100 u30 30),Z5285,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5773 u106 106),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R Z3260 u125 125),(R Z7178 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z493,(R Z4487 u100 100),Z493,Z493⟩,⟨(R Z1312 u28 28),(R (R Z5389 u90 90) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2412,Z6723,Z2412,Z2412⟩,⟨Z3517,(R (R Z7449 u28 28) u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z687 78),(R Z4772 u100 100),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1604 u91 91),(R Z5502 u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2660 u113 113),Z6822,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3737,(R Z7688 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5209 u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1894 u53 53),(R Z5661 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z3045 121),(R Z6995 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4342 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R (R Z5319 u90 90) u91 91),Z1129,Z1129⟩,⟨(R Z2161 u46 46),Z5837,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3327,(R Z7249 u28 28),Z3327,Z3327⟩⟩,⟨⟨Z548,(R (R Z4554 u106 106) u107 107),Z548,Z548⟩,⟨Z1461,(R Z5423 u91 91),Z1461,Z1461⟩,⟨(R Z2450 u107 107),Z6745,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3575,Z7499,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z710 7),(R Z4797 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1642,(R Z5530 u100 100),Z1642,Z1642⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z6847 u28 28),(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3773,(R Z7733 u28 28),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4214 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u20 Z976 20),Z5233,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1955,(R Z5688 u100 100),Z1955,Z1955⟩,⟨Z3115,Z7035,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z361 71),(R Z4386 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),(R (R Z5342 u90 90) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6145,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3378,Z7314,Z3378,Z3378⟩⟩,⟨⟨Z588,(R Z4603 u107 107),Z588,Z588⟩,⟨(R Z1498 u125 125),(R (R (R Z5445 u91 91) u100 100) u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2503,Z6764,Z2503,Z2503⟩,⟨Z3617,(R Z7578 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z748 71),(R Z4817 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),Z5564,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2851 u53 53),Z6881,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3841,(R Z7753 u28 28),Z3841,Z3841⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R Z7766 u28 28),(R u1 Z4 1)⟩,⟨Z768,Z4825,Z768,Z768⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2866 117),Z6887,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z188 u84 84),Z4226,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z986 20),(R Z5238 u107 107),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5707 u100 100),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z3120 u122 122),(R Z7049 u44 44),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u71 Z368 71),Z4403,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5350 u90 90),Z1182,Z1182⟩,⟨(R Z2318 u46 46),(R Z6311 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3386,Z7334,Z3386,Z3386⟩⟩,⟨⟨Z593,(R Z4619 u107 107),Z593,Z593⟩,⟨(R u126 Z1541 126),(R (R Z5453 u91 91) u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2522 57),(R Z6775 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3635,(R Z7589 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3883,(R Z7851 u44 44),(R u65 Z24 65)⟩,⟨(R u78 Z798 78),Z4858,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1770,Z5607,Z1770,Z1770⟩,⟨(R u57 Z2940 57),Z6914,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4275 u90 90) u106 106),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u117 Z1064 117),Z5263,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u71 Z2018 71),Z5745,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3234 u64 64),(R Z7129 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4462,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5372 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),(R Z6587 u44 44),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3449,(R Z7413 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z635 78),Z4672,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1581,(R (R Z5476 u91 91) u107 107),Z1581,Z1581⟩,⟨Z2634,(R Z6808 u28 28),Z2634,Z2634⟩,⟨Z3707,(R Z7629 u44 44),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3993,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R (R Z5193 u90 90) u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z5633,Z1822,Z1822⟩,⟨Z3018,Z6976,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R Z4319 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,Z5296,Z1105,Z1105⟩,⟨Z2083,(R Z5795 u107 107),Z2083,Z2083⟩,⟨(R u126 Z3294 126),(R Z7198 u44 44),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z514,(R Z4511 u100 100),Z514,Z514⟩,⟨(R Z1363 u28 28),(R Z5398 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2426,Z6732,Z2426,Z2426⟩,⟨Z3530,(R Z7470 u44 44),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z693 78),Z4783,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5512 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2666,Z6832,Z2666,Z2666⟩,⟨Z3753,(R Z7695 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,⟨Z932,(R Z5214 u91 91),Z932,Z932⟩,⟨(R u117 Z1905 117),(R (R Z5670 u100 100) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7013,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z334,(R Z4363 u91 91),Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5327 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z5957,Z2207,Z2207⟩,⟨Z3339,(R Z7261 u44 44),Z3339,Z3339⟩⟩,⟨⟨Z575,(R Z4571 u106 106),Z575,Z575⟩,⟨Z1473,(R (R Z5431 u91 91) u100 100),Z1473,Z1473⟩,⟨(R u40 Z2463 40),Z6750,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3594,Z7520,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),(R Z4802 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1650,Z5537,Z1650,Z1650⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z6859 u44 44),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨Z3824,(R Z7740 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,Z7780,(R u1 Z12 1)⟩,⟨(R Z779 u14 14),Z4836,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1700 65),(R (R Z5588 u100 100) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2879 56),(R Z6891 u28 28),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4247,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R u20 Z994 20) u28 28),Z5245,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z1977,(R Z5715 u106 106),Z1977,Z1977⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7078 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4419,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u56 Z1191 56),(R (R (R Z5354 u90 90) u100 100) u107 107),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2323,(R Z6435 u44 44),Z2323,Z2323⟩,⟨Z3415,(R Z7339 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z597,Z4631,Z597,Z597⟩,⟨Z1554,(R Z5457 u91 91),Z1554,Z1554⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z6783 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3647,(R Z7594 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3895,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z802,(R Z4869 u107 107),Z802,Z802⟩,⟨Z1782,(R Z5612 u106 106),Z1782,Z1782⟩,⟨(R u57 Z2944 57),Z6926,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4283 u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1077,(R Z5270 u106 106),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R (R Z5759 u106 106) u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3247,(R Z7141 u44 44),Z3247,Z3247⟩⟩,⟨⟨Z456,(R Z4471 u100 100),Z456,Z456⟩,⟨(R u57 Z1242 57),(R (R Z5377 u90 90) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2402,Z6713,Z2402,Z2402⟩,⟨Z3472,(R Z7434 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z679 78),Z4706,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1589,(R Z5483 u91 91),Z1589,Z1589⟩,⟨Z2645,Z6812,Z2645,Z2645⟩,⟨Z3715,(R Z7633 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3999,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R Z5198 u90 90) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u40 Z1830 40),Z5646,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u57 Z3022 57),Z6986,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4330 u91 91) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1113,Z5312,Z1113,Z1113⟩,⟨(R u57 Z2095 57),(R Z5810 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3315 u120 120),(R Z7217 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R Z540 u91 91),Z4523,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5411 u90 90),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2431,Z6737,Z2431,Z2431⟩,⟨Z3564,(R Z7484 u44 44),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4787 u90 90) u100 100),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1634,Z5519,Z1634,Z1634⟩,⟨(R u20 Z2675 20),(R Z6839 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3758,Z7705,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4046,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z5221 u91 91),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1919,(R (R Z5675 u100 100) u107 107),Z1919,Z1919⟩,⟨Z3102,Z7021,Z3102,Z3102⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4374 u100 100),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u7 Z1148 7),(R Z5332 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2212 u44 44),(R Z5989 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3353,Z7270,Z3353,Z3353⟩⟩,⟨⟨Z580,(R Z4586 u106 106),Z580,Z580⟩,⟨Z1484,(R Z5435 u91 91),Z1484,Z1484⟩,⟨Z2486,(R Z6754 u28 28),Z2486,Z2486⟩,⟨Z3609,(R Z7528 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z733 71),(R Z4808 u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1654,(R Z5546 u106 106),Z1654,Z1654⟩,⟨(R u62 Z2792 62),Z6867,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3828,(R Z7745 u28 28),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,Z7801,(R u1 Z16 1)⟩,⟨(R u78 Z785 78),(R Z4842 u100 100),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1723,(R Z5593 u100 100),Z1723,Z1723⟩,⟨(R u56 Z2885 56),Z6895,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4258 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5250 u100 100),Z1044,Z1044⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5723 u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 Z3202 126),Z7092,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4430 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u56 Z1197 56),(R (R Z5361 u90 90) u100 100),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2339,Z6507,Z2339,Z2339⟩,⟨Z3427,Z7350,Z3427,Z3427⟩⟩,⟨⟨(R Z621 u14 14),Z4647,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1559,(R (R (R Z5464 u91 91) u106 106) u107 107),Z1559,Z1559⟩,⟨Z2613,Z6790,Z2613,Z2613⟩,⟨Z3663,Z7602,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3927 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z4878,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1791,(R Z5618 u107 107),Z1791,Z1791⟩,⟨(R u57 Z2948 57),Z6945,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4306 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1089,(R Z5277 u107 107),Z1089,Z1089⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5767 u106 106),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3257,Z7156,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z467 78),(R Z4483 u100 100),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5383 u90 90) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2408,Z6718,Z2408,Z2408⟩,⟨Z3505,(R Z7444 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z683 78),(R Z4769 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1601 u91 91),(R Z5492 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2649,Z6817,Z2649,Z2649⟩,⟨Z3722,Z7654,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4010 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z881,(R Z5206 u90 90),Z881,Z881⟩,⟨(R Z1842 u44 44),(R Z5655 u100 100),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 Z3032 57),Z6991,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4335 u91 91) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1126 u118 118),(R (R Z5316 u90 90) u91 91),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5822,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3323,Z7225,Z3323,Z3323⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4545,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1445 u84 84) u91 91),(R Z5420 u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2443,Z6741,Z2443,Z2443⟩,⟨Z3570,(R Z7491 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z704 78),(R Z4791 u90 90),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1639,(R Z5524 u100 100),Z1639,Z1639⟩,⟨(R u56 (R u20 Z2685 20) 56),(R (R Z6844 u28 28) u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,⟨Z3763,(R Z7727 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4203,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z971 20),(R Z5225 u106 106),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u40 Z1936 40),(R Z5682 u100 100),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z3106,(R Z7031 u44 44),Z3106,Z3106⟩⟩,⟨⟨(R u7 Z342 7),Z4380,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),(R Z5339 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z6013 u44 44),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3373,(R Z7287 u44 44),Z3373,Z3373⟩⟩,⟨⟨Z585,(R Z4594 u107 107),Z585,Z585⟩,⟨(R Z1495 u125 125),(R Z5442 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2499,(R Z6760 u44 44),Z2499,Z2499⟩,⟨Z3614,(R Z7561 u44 44),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z742 71),(R Z4814 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1658,(R Z5554 u107 107),Z1658,Z1658⟩,⟨(R u56 Z2832 56),(R Z6878 u44 44),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3835,(R (R Z7750 u28 28) u44 44),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,Z7830,(R u65 Z20 65)⟩,⟨Z794,Z4851,Z794,Z794⟩,⟨(R u114 Z1757 114),(R Z5599 u107 107),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6900,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4266 u90 90) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u117 Z1053 117),(R Z5257 u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1995 7),Z5731,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,Z7104,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z424 65),Z4439,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),(R Z5365 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2346 u125 125),Z6527,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3443,(R Z7379 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z628 78),Z4666,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1566,(R (R Z5471 u91 91) u106 106),Z1566,Z1566⟩,⟨Z2625,(R Z6796 u28 28),Z2625,Z2625⟩,⟨Z3690,Z7615,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3967,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),Z4887,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5625,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z6968,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4312 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1101 u30 30),Z5287,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 Z2048 40),(R Z5781 u106 106),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R Z3261 u125 125),Z7179,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z500,(R Z4494 u100 100),Z500,Z500⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5390 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2413,Z6724,Z2413,Z2413⟩,⟨Z3519,(R Z7450 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z689 78),Z4773,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1605 u91 91),(R Z5508 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R Z2661 u113 113),(R Z6825 u44 44),(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3738,(R Z7689 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z919 20),(R (R Z5210 u91 91) u100 100),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1895 u53 53),(R Z5662 u100 100),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u121 Z3046 121),(R Z6999 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4343 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R (R Z5320 u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5845,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3328,(R Z7250 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z551,(R (R Z4555 u106 106) u107 107),Z551,Z551⟩,⟨(R Z1469 u30 30),(R Z5424 u91 91),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2451,Z6746,Z2451,Z2451⟩,⟨Z3579,(R Z7502 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z713 7),(R Z4798 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,(R Z5531 u100 100),Z1643,Z1643⟩,⟨(R u117 Z2761 117),Z6849,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3784,(R Z7734 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4215 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z977 20),Z5234,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1957,(R Z5691 u100 100),Z1957,Z1957⟩,⟨Z3116,Z7036,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z362 71),(R Z4387 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2294 u100 100) u106 106),Z6203,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3380,(R Z7322 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z589,(R Z4613 u107 107),Z589,Z589⟩,⟨(R Z1499 u125 125),(R (R Z5446 u91 91) u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2504 u104 104),Z6768,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3619,Z7581,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z749 71),Z4818,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1669 1),Z5565,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u117 Z2862 117),Z6882,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3854,(R Z7757 u28 28),Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R Z7768 u28 28),(R u1 Z5 1)⟩,⟨Z775,(R Z4826 u100 100),Z775,Z775⟩,⟨(R u65 Z1692 65),Z5580,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2868,Z6888,Z2868,Z2868⟩⟩,⟨⟨(R Z189 u100 100),Z4227,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u20 Z989 20),Z5239,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5709 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z3121 u122 122),Z7051,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R Z386 u104 104),Z4414,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u20 Z1183 20),(R Z5351 u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2319 u46 46),Z6325,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3388,Z7335,Z3388,Z3388⟩⟩,⟨⟨Z594,Z4621,Z594,Z594⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5454 u91 91) u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2530 u50 50) u53 53),Z6779,(R (R Z2530 u50 50) u53 53),(R (R Z2530 u50 50) u53 53)⟩,⟨Z3642,(R Z7590 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3884,Z7852,(R u65 Z25 65)⟩,⟨(R u78 Z799 78),(R Z4860 u106 106),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1771,(R (R Z5608 u106 106) u107 107),Z1771,Z1771⟩,⟨(R u57 Z2941 57),Z6916,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,(R (R Z4278 u90 90) u107 107),Z270,Z270⟩,⟨(R u117 Z1067 117),Z5266,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u71 Z2019 71),Z5746,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3242,(R Z7130 u28 28),Z3242,Z3242⟩⟩,⟨⟨Z436,Z4466,Z436,Z436⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5373 u90 90) u106 106) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6639 u44 44),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3469,Z7416,Z3469,Z3469⟩⟩,⟨⟨Z641,Z4702,Z641,Z641⟩,⟨Z1582,(R (R Z5479 u91 91) u107 107),Z1582,Z1582⟩,⟨Z2635,Z6809,Z2635,Z2635⟩,⟨Z3708,Z7630,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3994,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R Z5195 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1824 40),Z5636,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z3019 57),Z6979,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4322 u91 91) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1107,Z5297,Z1107,Z1107⟩,⟨(R u57 Z2086 57),(R Z5797 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3302 126),Z7199,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z515,(R Z4515 u106 106),Z515,Z515⟩,⟨(R Z1364 u28 28),(R Z5401 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2427,Z6733,Z2427,Z2427⟩,⟨Z3531,Z7471,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4784 u90 90) u91 91),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5513,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u56 Z2671 56),Z6833,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3754,Z7699,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z5215 u91 91),Z935,Z935⟩,⟨(R u117 Z1909 117),(R (R Z5671 u100 100) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7016,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4366 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R (R Z5328 u90 90) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2208,Z5959,Z2208,Z2208⟩,⟨Z3341,Z7262,Z3341,Z3341⟩⟩,⟨⟨Z576,(R Z4582 u106 106),Z576,Z576⟩,⟨Z1475,(R Z5432 u91 91),Z1475,Z1475⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6751,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3595,(R Z7522 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4804 u91 91) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1651,Z5540,Z1651,Z1651⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z6861,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨Z3825,(R Z7741 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R Z7791 u44 44),(R u1 Z13 1)⟩,⟨(R Z780 u14 14),Z4837,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1703 65),(R (R Z5589 u100 100) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u56 (R u40 Z2881 40) 56),Z6892,(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩⟩,⟨⟨Z194,Z4251,Z194,Z194⟩,⟨(R (R u20 Z995 20) u28 28),Z5246,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5716 u106 106),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7079,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4422 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u20 Z1193 20),(R (R Z5355 u90 90) u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2332,Z6443,Z2332,Z2332⟩,⟨Z3422,Z7340,Z3422,Z3422⟩⟩,⟨⟨Z598,Z4642,Z598,Z598⟩,⟨Z1555,(R Z5459 u91 91),Z1555,Z1555⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z6785,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3651,(R Z7595 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3911 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z803,(R Z4871 u107 107),Z803,Z803⟩,⟨Z1787,(R Z5615 u106 106),Z1787,Z1787⟩,⟨(R u57 Z2945 57),Z6929,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z289,(R Z4286 u90 90),Z289,Z289⟩,⟨Z1079,(R Z5272 u106 106),Z1079,Z1079⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5761 u106 106),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3254,Z7145,Z3254,Z3254⟩⟩,⟨⟨Z460,(R (R Z4474 u100 100) u106 106),Z460,Z460⟩,⟨(R u57 Z1248 57),(R (R Z5380 u90 90) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2404,Z6714,Z2404,Z2404⟩,⟨Z3475,(R Z7440 u44 44),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z680 78),Z4707,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1594,(R Z5486 u91 91),Z1594,Z1594⟩,⟨Z2646,(R Z6814 u44 44),Z2646,Z2646⟩,⟨Z3716,(R Z7639 u44 44),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z864,(R Z5200 u90 90),Z864,Z864⟩,⟨(R u40 Z1831 40),Z5652,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u57 Z3029 57),(R Z6988 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4331 u91 91) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,(R (R Z5313 u90 90) u91 91),Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z5816 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,Z7220,Z3317,Z3317⟩⟩,⟨⟨(R Z541 u107 107),Z4526,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5417 u90 90),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2435,(R Z6738 u28 28),Z2435,Z2435⟩,⟨Z3566,(R Z7485 u44 44),Z3566,Z3566⟩⟩,⟨⟨(R u78 Z701 78),(R Z4788 u90 90),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1635,(R Z5521 u100 100),Z1635,Z1635⟩,⟨(R u20 Z2676 20),(R Z6840 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3759,(R Z7708 u44 44),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4191 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z967 u84 84) u91 91),Z5222,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨Z1924,(R (R Z5678 u100 100) u107 107),Z1924,Z1924⟩,⟨Z3103,Z7024,Z3103,Z3103⟩⟩,⟨⟨(R u7 Z339 7),(R Z4375 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5333 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2213 u44 44),(R Z5991 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3355,(R Z7274 u44 44),Z3355,Z3355⟩⟩,⟨⟨Z581,(R Z4587 u106 106),Z581,Z581⟩,⟨Z1485,(R Z5436 u91 91),Z1485,Z1485⟩,⟨Z2487,Z6756,Z2487,Z2487⟩,⟨Z3610,(R Z7529 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z736 71),(R Z4811 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1655,(R Z5549 u106 106),Z1655,Z1655⟩,⟨Z2825,(R Z6870 u44 44),Z2825,Z2825⟩,⟨Z3829,(R Z7746 u28 28),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R Z7813 u44 44),(R u1 Z17 1)⟩,⟨(R u78 Z787 78),(R Z4844 u100 100),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1734,(R Z5596 u100 100),Z1734,Z1734⟩,⟨(R u56 (R u40 Z2888 40) 56),(R Z6897 u44 44),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4259 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5251 u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1990 7),Z5725,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),(R Z7097 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4431 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5362 u90 90) u100 100),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2342 u125 125),(R Z6517 u44 44),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3430,(R Z7355 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z623 u14 14),Z4654,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1560,(R (R Z5465 u91 91) u106 106),Z1560,Z1560⟩,⟨Z2619,Z6791,Z2619,Z2619⟩,⟨Z3665,Z7605,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3931,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z4881,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5620 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2956 121),(R Z6949 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,(R Z4307 u90 90),Z296,Z296⟩,⟨(R Z1097 u30 30),(R Z5280 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 Z2043 40),(R Z5769 u106 106),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z3258 u125 125),(R Z7167 u44 44),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4484 u100 100),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5385 u90 90) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2409,Z6720,Z2409,Z2409⟩,⟨Z3510,(R Z7445 u28 28),Z3510,Z3510⟩⟩,⟨⟨(R u78 Z685 78),Z4770,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1602 u91 91),(R Z5493 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2656,(R Z6819 u28 28),Z2656,Z2656⟩,⟨Z3733,Z7657,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4011 u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u114 Z897 114),(R Z5207 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1871,(R Z5656 u100 100),Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R Z6993 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4338 u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1127 u118 118),(R (R (R Z5317 u90 90) u91 91) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5830,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3325,(R Z7244 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z546,Z4547,Z546,Z546⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5421 u91 91) u106 106),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2448 u107 107),Z6742,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3572,Z7494,Z3572,Z3572⟩⟩,⟨⟨Z705,(R Z4792 u90 90),Z705,Z705⟩,⟨Z1640,(R Z5525 u100 100),Z1640,Z1640⟩,⟨(R u20 Z2686 20),(R Z6845 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3764,(R Z7728 u44 44),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z141,(R Z4205 u100 100),Z141,Z141⟩,⟨(R u20 Z973 20),Z5227,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u40 Z1937 40),(R Z5685 u100 100),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3107,(R Z7032 u44 44),Z3107,Z3107⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4382 u106 106),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u71 Z1165 71),(R (R Z5340 u90 90) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2291 u106 106) u107 107),Z6089,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3375,(R Z7288 u44 44),Z3375,Z3375⟩⟩,⟨⟨Z586,(R Z4595 u107 107),Z586,Z586⟩,⟨(R Z1496 u125 125),(R (R Z5443 u91 91) u100 100),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2501 u104 104),Z6761,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3615,(R Z7563 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),Z4815,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,(R Z5558 u107 107),Z1659,Z1659⟩,⟨(R u56 Z2834 56),(R Z6879 u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3837,(R Z7751 u28 28),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7831,(R u65 Z21 65)⟩,⟨(R u78 Z795 78),Z4852,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5600,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u57 Z2936 57),Z6905,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4267 u90 90) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5258 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1996 7),Z5733,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,Z7105,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z427 65),Z4442,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5366 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2377 126),Z6531,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z7396,Z3445,Z3445⟩⟩,⟨⟨(R u78 Z629 78),Z4667,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1574,(R (R Z5472 u91 91) u106 106),Z1574,Z1574⟩,⟨Z2629,(R Z6802 u44 44),Z2629,Z2629⟩,⟨Z3691,Z7616,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3983,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z827 1),Z4888,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1817 u107 107),Z5627,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6972 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4314 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1102 u30 30),Z5290,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 (R u40 Z2049 40) 56),(R Z5788 u106 106),(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R Z3263 u125 125),Z7185,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z503,(R Z4495 u100 100),Z503,Z503⟩,⟨Z1355,(R Z5392 u90 90),Z1355,Z1355⟩,⟨Z2415,(R Z6727 u44 44),Z2415,Z2415⟩,⟨Z3521,(R Z7451 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u78 Z690 78),(R Z4775 u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1606,(R Z5509 u100 100),Z1606,Z1606⟩,⟨(R Z2662 u113 113),Z6827,(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3739,(R Z7690 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4019,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z921 20),(R Z5211 u91 91),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1897 u53 53),(R (R Z5664 u100 100) u106 106),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u121 Z3055 121),Z7002,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4350 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5322 u90 90) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2200,Z5846,Z2200,Z2200⟩,⟨Z3333,(R (R Z7253 u28 28) u44 44),Z3333,Z3333⟩⟩,⟨⟨Z557,(R Z4559 u106 106),Z557,Z557⟩,⟨(R Z1470 u30 30),(R Z5426 u91 91),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2452 u107 107),Z6747,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3589,(R Z7512 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z714 7),(R Z4799 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,(R Z5532 u106 106),Z1644,Z1644⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R Z6852 u44 44),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨Z3787,(R (R Z7737 u28 28) u44 44),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4218 u107 107),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z980 20),(R Z5235 u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1959,(R Z5692 u100 100),Z1959,Z1959⟩,⟨Z3117,Z7040,Z3117,Z3117⟩⟩,⟨⟨(R u71 Z363 71),Z4391,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),(R Z5344 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2295,Z6209,Z2295,Z2295⟩,⟨Z3382,Z7326,Z3382,Z3382⟩⟩,⟨⟨Z590,(R Z4614 u107 107),Z590,Z590⟩,⟨(R u126 Z1530 126),(R (R Z5447 u91 91) u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2505 u104 104),(R Z6769 u28 28),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3620,(R Z7584 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z751 71),Z4819,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),Z5567,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u117 Z2863 117),Z6884,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3858,(R (R Z7763 u28 28) u44 44),Z3858,Z3858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3863,Z7769,(R u1 Z7 1)⟩,⟨Z777,Z4827,Z777,Z777⟩,⟨(R u65 Z1694 65),Z5586,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2869,Z6889,Z2869,Z2869⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4235,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R u20 Z991 20) u28 28),Z5240,(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,⟨(R Z1975 u118 118),(R Z5710 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z3123 u122 122),Z7069,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z387,Z4415,Z387,Z387⟩,⟨Z1184,(R (R Z5352 u90 90) u100 100),Z1184,Z1184⟩,⟨(R Z2320 u46 46),(R Z6409 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3390,Z7336,Z3390,Z3390⟩⟩,⟨⟨Z595,Z4623,Z595,Z595⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5455 u91 91) u107 107),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u114 Z2602 114),Z6780,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3644,(R Z7591 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3885,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z800 78),(R Z4866 u106 106),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1773,(R Z5609 u106 106),Z1773,Z1773⟩,⟨(R u57 Z2942 57),Z6920,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4279 u90 90) u107 107),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1070,Z5267,Z1070,Z1070⟩,⟨(R u71 Z2021 71),Z5752,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3245,(R (R Z7133 u28 28) u44 44),Z3245,Z3245⟩⟩,⟨⟨Z440,Z4467,Z440,Z440⟩,⟨Z1235,(R (R Z5374 u90 90) u106 106),Z1235,Z1235⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6689 u44 44),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3470,Z7420,Z3470,Z3470⟩⟩,⟨⟨Z644,Z4703,Z644,Z644⟩,⟨Z1583,(R (R Z5480 u91 91) u107 107),Z1583,Z1583⟩,⟨Z2638,Z6810,Z2638,Z2638⟩,⟨Z3710,Z7631,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3995,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R (R Z5196 u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1825 40),Z5637,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z3020 57),Z6981,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4324 u91 91) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨(R u57 Z2089 57),(R Z5800 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3303 126),Z7200,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z518,(R Z4518 u107 107),Z518,Z518⟩,⟨(R Z1365 u28 28),(R Z5402 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2429,Z6734,Z2429,Z2429⟩,⟨Z3534,Z7472,Z3534,Z3534⟩⟩,⟨⟨(R u78 Z696 78),(R Z4785 u90 90),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5514,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u56 Z2672 56),(R Z6835 u44 44),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3756,(R Z7701 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4043,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z943,(R Z5217 u91 91),Z943,Z943⟩,⟨(R u117 Z1911 117),(R (R Z5672 u100 100) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7018 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4367 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R Z5329 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,Z5961,Z2209,Z2209⟩,⟨Z3351,Z7265,Z3351,Z3351⟩⟩,⟨⟨Z578,(R Z4583 u106 106),Z578,Z578⟩,⟨Z1476,(R (R Z5433 u91 91) u106 106),Z1476,Z1476⟩,⟨Z2481,Z6752,Z2481,Z2481⟩,⟨Z3596,(R Z7524 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z723 7),(R Z4805 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1652,Z5541,Z1652,Z1652⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6865 u44 44),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3826,(R Z7742 u28 28),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R Z7792 u44 44),(R u1 Z14 1)⟩,⟨(R Z782 u14 14),(R Z4838 u100 100),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R Z1706 u113 113),(R Z5590 u100 100),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u56 Z2882 56),Z6893,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4254 u90 90) u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5248 u100 100) u106 106),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5717 u107 107),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u62 Z3181 62),Z7080,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4423 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R (R Z5356 u90 90) u100 100),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2334,(R Z6493 u28 28),Z2334,Z2334⟩,⟨Z3424,(R Z7343 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z599,Z4643,Z599,Z599⟩,⟨Z1557,(R Z5462 u91 91),Z1557,Z1557⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z6786,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3658,(R Z7596 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3915 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z804,(R Z4875 u107 107),Z804,Z804⟩,⟨Z1788,(R Z5616 u106 106),Z1788,Z1788⟩,⟨(R u57 Z2946 57),Z6931,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4288 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1082,(R Z5275 u106 106),Z1082,Z1082⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5763 u106 106),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3255,(R Z7154 u44 44),Z3255,Z3255⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4478 u100 100) u107 107),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z5381 u90 90) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2406,Z6716,Z2406,Z2406⟩,⟨Z3501,Z7442,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z681 78),Z4730,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1595,(R Z5487 u91 91),Z1595,Z1595⟩,⟨Z2647,Z6815,Z2647,Z2647⟩,⟨Z3718,(R (R Z7648 u28 28) u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4006,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z866 20),(R Z5201 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨Z1834,(R (R Z5653 u100 100) u106 106),Z1834,Z1834⟩,⟨(R u57 Z3030 57),Z6989,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4332 u91 91) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1119,(R (R Z5314 u90 90) u91 91),Z1119,Z1119⟩,⟨(R u121 Z2126 121),Z5818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z7223 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4527,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R (R Z1443 u90 90) u91 91),(R Z5418 u91 91),(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨Z2437,Z6739,Z2437,Z2437⟩,⟨Z3568,Z7488,Z3568,Z3568⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4789 u90 90) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1637,(R (R Z5522 u100 100) u106 106),Z1637,Z1637⟩,⟨(R u56 Z2683 56),(R Z6841 u28 28),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3760,(R Z7714 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4195 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5223 u100 100),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u40 Z1925 40),(R (R Z5679 u100 100) u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z3104,Z7025,Z3104,Z3104⟩⟩,⟨⟨(R u7 Z340 7),(R Z4376 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),(R Z5335 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2287,Z6001,Z2287,Z2287⟩,⟨Z3359,Z7275,Z3359,Z3359⟩⟩,⟨⟨Z582,(R Z4590 u107 107),Z582,Z582⟩,⟨Z1487,(R Z5438 u91 91),Z1487,Z1487⟩,⟨Z2490,Z6757,Z2490,Z2490⟩,⟨Z3611,Z7532,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z739 71),(R Z4812 u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1656,(R Z5550 u106 106),Z1656,Z1656⟩,⟨(R u56 Z2830 56),Z6871,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3830,(R Z7747 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R Z7827 u44 44),(R u1 Z18 1)⟩,⟨(R u78 Z788 78),(R Z4847 u100 100),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1735 u50 50),(R Z5597 u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6898,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4262 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1047 u53 53),(R Z5253 u100 100),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1992 7),Z5727,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),Z7100,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4434 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R (R Z5363 u90 90) u106 106),Z1210,Z1210⟩,⟨(R Z2344 u125 125),(R Z6519 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3433,(R Z7359 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z625,Z4655,Z625,Z625⟩,⟨Z1563,(R (R Z5466 u91 91) u106 106),Z1563,Z1563⟩,⟨Z2620,Z6793,Z2620,Z2620⟩,⟨Z3670,(R Z7608 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3939 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z821 1),Z4882,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1814 u100 100),(R Z5623 u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2957 121),(R Z6961 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4310 u90 90),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1098 u30 30),(R Z5283 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5772 u106 106),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R Z3259 u125 125),(R Z7168 u44 44),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4486 u100 100),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5388 u90 90) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2411,(R Z6721 u28 28),Z2411,Z2411⟩,⟨Z3512,(R Z7446 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u78 Z686 78),Z4771,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1603,(R Z5501 u91 91),Z1603,Z1603⟩,⟨Z2658,Z6821,Z2658,Z2658⟩,⟨Z3735,(R Z7683 u44 44),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4014 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u114 Z909 114),(R Z5208 u91 91),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1893,(R Z5658 u100 100),Z1893,Z1893⟩,⟨(R u57 Z3034 57),(R Z6994 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4339 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5831,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z547,Z4551,Z547,Z547⟩,⟨Z1447,(R (R Z5422 u91 91) u107 107),Z1447,Z1447⟩,⟨(R Z2449 u107 107),(R Z6744 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3574,(R Z7497 u44 44),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z707 7),(R Z4794 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1641,(R Z5527 u100 100),Z1641,Z1641⟩,⟨(R u114 Z2694 114),(R Z6846 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3767,(R Z7729 u44 44),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4211,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u20 Z974 20),Z5228,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u40 Z1940 40),(R Z5686 u100 100),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z3114,(R Z7033 u44 44),Z3114,Z3114⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4383 u106 106),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u71 Z1167 71),(R Z5341 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),Z6103,(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨Z3376,Z7295,Z3376,Z3376⟩⟩,⟨⟨Z587,(R Z4602 u107 107),Z587,Z587⟩,⟨(R Z1497 u125 125),(R (R (R Z5444 u91 91) u100 100) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2502 u104 104),Z6762,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3616,(R Z7568 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z746 71),(R Z4816 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z5559,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2842,(R Z6880 u44 44),Z2842,Z2842⟩,⟨Z3840,(R Z7752 u28 28),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7838 u44 44),(R u65 Z22 65)⟩,⟨(R u78 Z796 78),Z4854,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1765,Z5601,Z1765,Z1765⟩,⟨(R u57 Z2938 57),Z6908,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z247,(R Z4271 u90 90),Z247,Z247⟩,⟨(R u117 Z1058 117),Z5260,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1997 7),Z5736,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3232 u64 64),(R Z7124 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4443,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5368 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2382 126),(R (R Z6555 u28 28) u44 44),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,(R Z7401 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z631 78),Z4670,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1578,(R (R Z5473 u91 91) u107 107),Z1578,Z1578⟩,⟨Z2632,Z6804,Z2632,Z2632⟩,⟨Z3692,(R Z7627 u44 44),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3986 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z828 1),Z4896,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u40 Z1819 40),Z5630,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6973,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4315 u91 91),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,Z5291,Z1103,Z1103⟩,⟨(R u56 (R u40 Z2050 40) 56),(R Z5789 u107 107),(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u126 Z3291 126),Z7189,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z509,(R Z4506 u100 100),Z509,Z509⟩,⟨Z1358,(R Z5395 u90 90),Z1358,Z1358⟩,⟨Z2423,Z6729,Z2423,Z2423⟩,⟨Z3524,(R Z7457 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R u78 Z691 78),Z4776,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1614,Z5510,Z1614,Z1614⟩,⟨(R Z2663 u113 113),(R Z6829 u28 28),(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3741,(R (R Z7693 u28 28) u44 44),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z922 20),(R (R Z5212 u91 91) u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u117 Z1900 117),(R (R Z5665 u100 100) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7003,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4361 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R (R Z5325 u90 90) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2202,Z5852,Z2202,Z2202⟩,⟨Z3335,(R Z7254 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4562 u106 106),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1471 u30 30),(R Z5429 u91 91),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2453 u107 107),Z6748,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3591,Z7515,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z716 7),(R Z4800 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,Z5534,Z1646,Z1646⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z6853,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨Z3789,(R Z7738 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z163,(R Z4219 u107 107),Z163,Z163⟩,⟨(R u20 Z982 20),Z5236,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1968,(R Z5700 u100 100),Z1968,Z1968⟩,⟨(R Z3118 u122 122),(R Z7043 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z4394,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5345 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,(R Z6219 u44 44),Z2310,Z2310⟩,⟨Z3384,Z7332,Z3384,Z3384⟩⟩,⟨⟨Z591,(R Z4615 u107 107),Z591,Z591⟩,⟨(R u126 Z1535 126),(R (R Z5449 u91 91) u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2506 u104 104),Z6772,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3632,Z7586,Z3632,Z3632⟩⟩,⟨⟨Z758,Z4821,Z758,Z758⟩,⟨(R u1 Z1674 1),Z5570,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u117 Z2864 117),Z6885,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3859,(R (R Z7764 u28 28) u44 44),Z3859,Z3859⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36850 ok36850)
