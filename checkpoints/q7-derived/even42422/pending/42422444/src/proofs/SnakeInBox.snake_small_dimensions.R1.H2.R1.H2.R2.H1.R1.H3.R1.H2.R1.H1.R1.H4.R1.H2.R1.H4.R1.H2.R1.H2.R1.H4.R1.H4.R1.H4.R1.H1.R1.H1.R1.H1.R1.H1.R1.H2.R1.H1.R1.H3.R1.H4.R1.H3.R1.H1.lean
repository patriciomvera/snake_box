import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s38603 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359091) (lf 1071975469710950438) (lf 57349)) (node (lf 12819095707) (lf 83566373699608) (lf 12819095707) (lf 12819095707)) (node (lf 13356277897) (lf 123151745450036) (lf 13356277897) (lf 13356277897)) (node (lf 7449976937) (lf 7453178237092054122508) (lf 7449976937) (lf 7449976937))) (node (node (lf 10268844169) (lf 85770966990876) (lf 1071975471858434118) (lf 10268844169)) (node (lf 10920940892388331913224) (lf 9371954879332323426328) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 7449731147) (lf 8265123235300205346880) (lf 7449731147) (lf 7449731147)) (node (lf 1040507) (lf 792714901499150356) (lf 1040507) (lf 1040507))) (node (node (lf 5436088337) (lf 9060171828) (lf 5436088337) (lf 5436088337)) (node (lf 4362477613) (lf 94561490010152) (lf 4362477613) (lf 4362477613)) (node (lf 122610245066955) (lf 999876090942701580) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 7674638250666331865110) (lf 3227927) (lf 3227927))) (node (node (lf 119307280507017) (lf 112155958018059) (lf 119307280507017) (lf 119307280507017)) (node (lf 69823216705567) (lf 94563771777068) (lf 69823216705567) (lf 69823216705567)) (node (lf 1153045214430691536) (lf 999873890375434248) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3506497) (lf 101166210138144) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335429) (lf 3416479) (lf 118759605272624) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 8043555118842196099096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1044953874766020804) (lf 1117019159478976564) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 958515) (lf 828755799320117260) (lf 958515) (lf 958515))) (node (node (lf 81000834017453136398098442) (lf 1008892084880637963) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 59926403915789) (lf 774704901707366428) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510223439) (lf 1035940071327055948) (lf 6510223439) (lf 6510223439)) (node (lf 140204310388959) (lf 828759098391920660) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 12013707411) (lf 126452897726516) (lf 12013707411) (lf 12013707411)) (node (lf 1466515) (lf 126450682724392) (lf 1466515) (lf 1466515)) (node (lf 53332690034775) (lf 122053643190304) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490077) (lf 999917874599149590) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 136347495596043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047604256) (lf 9371810775139363586092) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798918) (lf 972874285662470152) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 114361557975072) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 123154362793995) (lf 8191291214212866113584) (lf 1409392645)) (node (lf 1351717) (lf 83568655548440) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 123151745450042) (lf 14698504387) (lf 14698504387)) (node (lf 958549) (lf 8191210129628363997196) (lf 958549) (lf 958549))) (node (node (lf 90119) (lf 9060384808) (lf 90119) (lf 90119)) (node (lf 792728653582860428) (lf 864776894657544220) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6107619411) (lf 1117012562409111636) (lf 6107619411) (lf 6107619411)) (node (lf 3187075) (lf 8191291198819703324692) (lf 3187075) (lf 3187075))) (node (node (lf 46732801187861) (lf 5771837451) (lf 46732801187861) (lf 46732801187861)) (node (lf 12013854871) (lf 1116998268757737512) (lf 12013854871) (lf 12013854871)) (node (lf 140202833862875) (lf 6272523563778688778248) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 7453232287984164061210) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 1117012563684425818) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 8486484153190006341676) (lf 5033746499) (lf 5033746499)) (node (lf 8121032807) (lf 666609712812425228) (lf 8121032807) (lf 8121032807)) (node (lf 3359063) (lf 130856380121120) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 864774700399067160) (lf 999913478834339920) (lf 1105927)) (node (lf 15503515811) (lf 9371864807339775852568) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 1144050653250650170) (lf 112713566560397) (lf 112713566560397)) (node (lf 1693419988264583272) (lf 8781650055176219508748) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302663) (lf 94561892663307) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 981870486714220572) (lf 11879702695) (lf 11879702695)) (node (lf 16711950553) (lf 1144040757645852758) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 855766396733489174) (lf 3326217) (lf 3326217))) (node (node (lf 10256777031044749778950) (lf 918839882200645643) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 34638576115739) (lf 136347495612456) (lf 34638576115739) (lf 34638576115739)) (node (lf 193520556818464) (lf 6124994647185017716744) (lf 193520556818464) (lf 193520556818464)) (node (lf 3359035) (lf 7674701303260138422298) (lf 3359035) (lf 3359035))) (node (node (lf 990895282651873428) (lf 1144040757645852683) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13758931077) (lf 105558753935412) (lf 13758931077) (lf 13758931077)) (node (lf 7315497005) (lf 6051207673089068548108) (lf 7315497005) (lf 7315497005)) (node (lf 3408225) (lf 8560081975002093977638) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548869) (lf 3252619) (lf 7453277332776530870314) (lf 548869)) (node (lf 14966841503) (lf 83568521183256) (lf 14966841503) (lf 14966841503)) (node (lf 14564253833) (lf 119852807929908) (lf 14564253833) (lf 14564253833)) (node (lf 7449944113) (lf 8559982881516640485388) (lf 7449944113) (lf 7449944113))) (node (node (lf 221195) (lf 85770967089180) (lf 8560226109981379395658) (lf 221195)) (node (lf 10994520702000933650442) (lf 85765396955164) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14027448523) (lf 9150593972437638709312) (lf 14027448523) (lf 14027448523)) (node (lf 208915397509228) (lf 118757188173844) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 14026940557) (lf 105557411659787) (lf 14026940557) (lf 14026940557)) (node (lf 106114751783085) (lf 94563637493800) (lf 106114751783085) (lf 106114751783085)) (node (lf 999920078253867210) (lf 936830094205911060) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3408153) (lf 909828289865531414) (lf 3408153) (lf 3408153))) (node (node (lf 119309428007061) (lf 1035940071326973963) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953575599) (lf 1144008871808237612) (lf 12953575599) (lf 12953575599)) (node (lf 1900740) (lf 6493992579054663139336) (lf 1900740) (lf 1900740)) (node (lf 3195205) (lf 999890383049900064) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597575) (lf 3539325) (lf 972881984928333872) (lf 1597575)) (node (lf 2885984291) (lf 864774695634239512) (lf 2885984291) (lf 2885984291)) (node (lf 1044953874766020744) (lf 105558888153146) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 974899) (lf 8191120057635816423436) (lf 974899) (lf 974899))) (node (node (lf 95118293049477) (lf 1116978477548142603) (lf 95118293049477) (lf 95118293049477)) (node (lf 11068532859376786292748) (lf 9150359765465805717532) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12396644407632502292496) (lf 9150566957436944203852) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153061708850118846) (lf 936849887495585812) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14161207443) (lf 136347495333899) (lf 14161207443) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 112155286781992) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701911) (lf 936845487771353136) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244321) (lf 8781695096670051434518) (lf 3244321) (lf 3244321))) (node (node (lf 87421711769747) (lf 119852807929867) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691389105) (lf 9150503889449974857772) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805324288167) (lf 936849886690279432) (lf 135805324288167) (lf 135805324288167)) (node (lf 3490125) (lf 909831583300042784) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630683653) (lf 702645113813434392) (lf 8781695110963702595632) (lf 4630683653)) (node (lf 10773096719422698307588) (lf 1116976278525132824) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921869) (lf 119852807929914) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147495) (lf 8191246158425383026700) (lf 8121147495) (lf 8121147495))) (node (node (lf 385055) (lf 123154362794024) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 981870486714007580) (lf 1433647) (lf 1433647)) (node (lf 119860928987282) (lf 1144037459110920276) (lf 119860928987282) (lf 119860928987282)) (node (lf 3260675) (lf 1044953870738718740) (lf 3260675) (lf 3260675))) (node (node (lf 86321931657363) (lf 123154362794042) (lf 86321931657363) (lf 86321931657363)) (node (lf 16577257623) (lf 981896874993221672) (lf 16577257623) (lf 16577257623)) (node (lf 140202699612367) (lf 5682263782215928414216) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391789) (lf 7453250302382673575962) (lf 3391789) (lf 3391789))) (node (node (lf 1279039888305635340) (lf 1035951068658057312) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 14161584323) (lf 9150620983040286703660) (lf 14161584323) (lf 14161584323)) (node (lf 1621361843598311464) (lf 6493920523659648335884) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3359067) (lf 972868789983297572) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 918817891967762443) (lf 1044957171689521246) (lf 581639)) (node (lf 22542605918217) (lf 1035911484024717336) (lf 22542605918217) (lf 22542605918217)) (node (lf 990906280989769924) (lf 9150503900445091135552) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 141303956300009) (lf 7674521155976508391444) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1695903) (lf 94563637493771) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 1144000075715477532) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007576) (lf 9150621008329054142554) (lf 136354476007576) (lf 136354476007576)) (node (lf 3260685) (lf 999881586956828694) (lf 3260685) (lf 3260685))) (node (node (lf 10671546515) (lf 105562176667712) (lf 10671546515) (lf 10671546515)) (node (lf 11585104751532957843482) (lf 1117012562409111592) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123710025212121) (lf 7674521149379438624776) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506491) (lf 972888580521803802) (lf 3506491) (lf 3506491))) (node (node (lf 1302559) (lf 702645108243398680) (lf 1302559) (lf 1302559)) (node (lf 12027664488512300269574) (lf 1035933474257109044) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449927727) (lf 7010438364923710062604) (lf 7449927727) (lf 7449927727)) (node (lf 3539297) (lf 891813892429758502) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 1044936280029069354) (lf 548875)) (node (lf 53328528777241) (lf 1035911484024356888) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027366537) (lf 139646433148980) (lf 14027366537) (lf 14027366537)) (node (lf 7315529777) (lf 101164465258508) (lf 7315529777) (lf 7315529777))) (node (node (lf 1269899) (lf 864776894657298443) (lf 1044953874765250640) (lf 1269899)) (node (lf 783720904639398026) (lf 85767544438812) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 112155958083660) (lf 13893198023) (lf 13893198023)) (node (lf 17181671612) (lf 6493992585651732906004) (lf 17181671612) (lf 17181671612))) (node (node (lf 936845489248239752) (lf 9060384820) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 97318457409680) (lf 1144008871808172072) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101305051) (lf 82471626735638) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 1044936278686892054) (lf 3244315) (lf 3244315))) (node (node (lf 972878684850667668) (lf 1144026463994478603) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 140200686117023) (lf 981879282807029804) (lf 140200686117023) (lf 140200686117023)) (node (lf 15570862244) (lf 6494001586253917896712) (lf 15570862244) (lf 15570862244)) (node (lf 3227975) (lf 891809487940616224) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597587) (lf 3441023) (lf 7674737344151785357360) (lf 1597587)) (node (lf 3422904355) (lf 981868287690702872) (lf 3422904355) (lf 3422904355)) (node (lf 12175202411205714526218) (lf 112155823800378) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811059) (lf 7674638245168773726220) (lf 811059) (lf 811059))) (node (node (lf 7526974222789667537028) (lf 3489988619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 103915728511147) (lf 918820090991247388) (lf 103915728511147) (lf 103915728511147)) (node (lf 15101206733) (lf 9150621000632472748108) (lf 15101206733) (lf 15101206733)) (node (lf 17249067257) (lf 7674701299961603538964) (lf 17249067257) (lf 17249067257))) (node (node (lf 1220629) (lf 139646432870411) (lf 1220629) (lf 1220629)) (node (lf 12819308711) (lf 126450682773544) (lf 12819308711) (lf 12819308711)) (node (lf 52232909938767) (lf 936857581996605510) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309861) (lf 101165404782618) (lf 3309861) (lf 3309861))) (node (node (lf 711654513434574986) (lf 126450683002891) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 869299194305118384) (lf 1035922479140995116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 8191210127429340741640) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260753) (lf 999907975236206624) (lf 3260753) (lf 3260753)))) (node (node (node (lf 11074084997) (lf 774702707851493400) (lf 1044939579503476798) (lf 11074084997)) (node (lf 56627600613411) (lf 864774697110732824) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535388872717) (lf 1008926169741606970) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798679) (lf 8191264172823892541452) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187979) (lf 126453166161960) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 864776895999770652) (lf 7449485359) (lf 7449485359)) (node (lf 1531287650685190164) (lf 1008926169741606998) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3482023) (lf 6493947550754970746902) (lf 3482023) (lf 3482023))) (node (node (lf 85772108734610) (lf 136348502523962) (lf 85772108734610) (lf 85772108734610)) (node (lf 1107986675349635222) (lf 119852807913512) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1144037465621479582) (lf 6493920521460625080328) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211569) (lf 7453277323980437848090) (lf 3211569) (lf 3211569))) (node (node (lf 103914386186389) (lf 1117015860944044043) (lf 103914386186389) (lf 103914386186389)) (node (lf 945866985711370435) (lf 5637619764) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 2040041) (lf 7305577262904345001996) (lf 2040041) (lf 2040041)) (node (lf 3490139) (lf 8560081973902582349860) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1630343) (lf 981868290710913048) (lf 999917877283504190) (lf 1630343)) (node (lf 57727112241161) (lf 1008889885857857560) (lf 57727112241161) (lf 57727112241161)) (node (lf 990906280989720716) (lf 1008911876090396736) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 141303956185273) (lf 6051225691885624573972) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1140957193) (lf 1008900883591462956) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 1144000075715493916) (lf 16040583343) (lf 16040583343)) (node (lf 12765696389844703002650) (lf 9372063008604333998182) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 6493992586751244533782) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 1008911878707740736) (lf 13745439023113) (lf 13745439023113)) (node (lf 12684992669) (lf 1144037459110920232) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 6272586614173472079880) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244351) (lf 8560226083593100328986) (lf 3244351) (lf 3244351))) (node (node (lf 6375612447) (lf 702645110390882328) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 112155958018100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114718439) (lf 8781325796003048243212) (lf 17114718439) (lf 17114718439)) (node (lf 3342697) (lf 999900283486847014) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 882806693846089776) (lf 77978150488493595035746308)) (node (lf 53330676293649) (lf 774702702684110872) (lf 53330676293649) (lf 53330676293649)) (node (lf 15638143185) (lf 1144034160575987764) (lf 15638143185) (lf 15638143185)) (node (lf 1657385143260282928) (lf 1071933684510359564) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 42334217805837) (lf 85770967367708) (lf 1044957173837004894) (lf 42334217805837)) (node (lf 24741897609229) (lf 1035913683047612444) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 1117004865827668044) (lf 16040714439) (lf 16040714439)) (node (lf 14093884496544902529086) (lf 7674593213570546450452) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812127763) (lf 119852807651339) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 5637570600) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 936833392740794394) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 8560181045397803286550) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 123154362794068) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 864785692092792876) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 8560036922513145774088) (lf 61029942616103) (lf 61029942616103)) (node (lf 3162443) (lf 999895880608120864) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 9060024331) (lf 8781541988576371720240) (lf 872488965)) (node (lf 11476983971) (lf 1143997876691959832) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1117004865827602490) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 1044936278015803404) (lf 2023603) (lf 2023603))) (node (node (lf 139275) (lf 9328607272) (lf 139275) (lf 139275)) (node (lf 103915728511141) (lf 1008892084880834588) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322190992) (lf 126450683002964) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018049) (lf 8191246162823429537812) (lf 17249018049) (lf 17249018049))) (node (node (lf 29139004497941) (lf 112155286781963) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577405095) (lf 105558753935400) (lf 16577405095) (lf 16577405095)) (node (lf 105784551419033653416149022) (lf 118761215451216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260711) (lf 118757590827034) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 1008926169741606923) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1153027620231119024) (lf 1035922479141011500) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108013067185733798) (lf 1044953869933412360) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3424597) (lf 1044949469739221024) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221601413) (lf 83566373568523) (lf 1071965575314260038) (lf 13221601413)) (node (lf 10847144904496058220550) (lf 9371810764144247308312) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 1035951066443415610) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114783975) (lf 8191291194421656813580) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695889) (lf 139646432772107) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 9371810766343270563868) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 1035951066443415638) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 738672804677025814) (lf 3211529) (lf 3211529))) (node (node (lf 1237015) (lf 139647037456442) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 139646433132584) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 8191020976244990836744) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 936849887898239002) (lf 3424565) (lf 3424565))) (node (node (lf 103914386137229) (lf 1117019160485757030) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 126450682773556) (lf 1614019) (lf 1614019)) (node (lf 1654954) (lf 8191020978444014092300) (lf 1654954) (lf 1654954)) (node (lf 3277151) (lf 999917875538673700) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9739988966106397196292) (lf 1116976279532273688) (lf 8560226107782356140102) (lf 9739988966106397196292)) (node (lf 57727649128457) (lf 8265123213309972791320) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376005711) (lf 981890277923536960) (lf 6376005711) (lf 6376005711)) (node (lf 1153058410315186360) (lf 7674539170375017906196) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2214731785) (lf 1116987274648551468) (lf 2214731785) (lf 2214731785)) (node (lf 3288719401) (lf 9150593952646429409308) (lf 3288719401) (lf 3288719401)) (node (lf 122610379350219) (lf 666609718919331852) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326223) (lf 6494019608349008805910) (lf 3326223) (lf 3326223))) (node (node (lf 84122774184073) (lf 1116998269764829248) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738356244511) (lf 94561892728876) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714764496) (lf 101164196823048) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375425) (lf 8781650062872800903194) (lf 3375425) (lf 3375425))) (node (node (lf 4228112407) (lf 8486204919017992585240) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 1117004865827602484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718383) (lf 6493947545257412608012) (lf 17114718383) (lf 17114718383)) (node (lf 3408241) (lf 8191246172719034187814) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90117) (lf 3391859) (lf 8560289140584953397286) (lf 90117)) (node (lf 14966579355) (lf 83566776352792) (lf 14966579355) (lf 14966579355)) (node (lf 14564335815) (lf 126450682986548) (lf 14564335815) (lf 14564335815)) (node (lf 7449976913) (lf 7674539165976971395084) (lf 7449976913) (lf 7449976913))) (node (node (lf 684626317392527492) (lf 85764591550475) (lf 8560289158177139441734) (lf 684626317392527492)) (node (lf 1400875) (lf 9150620972045170425880) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 8486484164185122619456) (lf 6375989319) (lf 6375989319)) (node (lf 1007707) (lf 101165002129428) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 3892740107) (lf 5436219409) (lf 5436219409)) (node (lf 4362477609) (lf 94561892663336) (lf 4362477609) (lf 4362477609)) (node (lf 122610245066907) (lf 1071933684980760588) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277079) (lf 8191147084731138834454) (lf 3277079) (lf 3277079))) (node (node (lf 119309428007063) (lf 981896874993221643) (lf 119309428007063) (lf 119309428007063)) (node (lf 11732417495893935505438) (lf 981879282806980652) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6913024067) (lf 1044909887320227848) (lf 6913024067) (lf 6913024067)) (node (lf 3522881) (lf 891803990382395424) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597573) (lf 3441021) (lf 999900284157935664) (lf 1597573)) (node (lf 87046201075363972919787536) (lf 9150359763266782461976) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 972891882010476680) (lf 1144040757645852724) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 1007735) (lf 7010528436916257636364) (lf 1007735) (lf 1007735))) (node (node (lf 95118293082253) (lf 1035913683047514123) (lf 95118293082253) (lf 95118293082253)) (node (lf 11068262641749675245580) (lf 7084324429206577840156) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6510223437) (lf 1117004865827684428) (lf 6510223437) (lf 6510223437)) (node (lf 140204310388927) (lf 7674638249566820237332) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161191059) (lf 126450682724363) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 136347495333928) (lf 29140480991253) (lf 29140480991253)) (node (lf 69825498701915) (lf 101166210785318) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 1044953870872936470) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 139647037456468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 918828887621337132) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 108203214782563847118798886) (lf 8560081958509419560968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 14497021984) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 126452897726475) (lf 999917876343980080) (lf 2483134469)) (node (lf 29139809902627) (lf 981868287690752024) (lf 29139809902627) (lf 29139809902627)) (node (lf 8043708269824413548682) (lf 126450682986554) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958517) (lf 8560145011103226118156) (lf 958517) (lf 958517))) (node (node (lf 253963) (lf 5637472267) (lf 253963) (lf 253963)) (node (lf 846773498580123788) (lf 918820090991296540) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839151123) (lf 1144034160575987796) (lf 5839151123) (lf 5839151123)) (node (lf 3195139) (lf 8560226080294565445652) (lf 3195139) (lf 3195139))) (node (node (lf 46732801122309) (lf 119852807700487) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819161239) (lf 1144019866924613672) (lf 12819161239) (lf 12819161239)) (node (lf 123710025195679) (lf 6493884492663606050824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 6494019610548032061466) (lf 3195179) (lf 3195179))) (node (node (lf 18143888187405) (lf 1144034160575987719) (lf 18143888187405) (lf 18143888187405)) (node (lf 6644359235) (lf 9150566939844758159404) (lf 6644359235) (lf 6644359235)) (node (lf 7047274537) (lf 6051198665889813790732) (lf 7047274537) (lf 7047274537)) (node (lf 3408215) (lf 1071984262045827104) (lf 3408215) (lf 3408215)))) (node (node (node (lf 73735) (lf 864774695634010123) (lf 1044949475108126800) (lf 73735)) (node (lf 15503581351) (lf 83568655761432) (lf 15503581351) (lf 15503581351)) (node (lf 121509793849485) (lf 918839882737614912) (lf 121509793849485) (lf 121509793849485)) (node (lf 1693419988264583272) (lf 6124994653782087483412) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433735) (lf 864785695515344940) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 1008892084881096732) (lf 12819243183) (lf 12819243183)) (node (lf 15101272217) (lf 1144050653250650198) (lf 15101272217) (lf 15101272217)) (node (lf 3178765) (lf 891795194289324054) (lf 3178765) (lf 3178765))) (node (node (lf 10256777031044682629126) (lf 105562176651328) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 139646433148968) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 6493929528659879837704) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391803) (lf 7453376403172240179226) (lf 3391803) (lf 3391803))) (node (node (lf 990895282651873420) (lf 1144050653854679160) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630279) (lf 105558888153140) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 6272568601973985820684) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 8781442903887011250214) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 548871) (lf 3375481) (lf 909828291207708714) (lf 548871)) (node (lf 999903581552459926) (lf 83568655400984) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 15637995657) (lf 123151745466420) (lf 15637995657) (lf 15637995657)) (node (lf 7449747505) (lf 8781343810401557757964) (lf 7449747505) (lf 7449747505))) (node (node (lf 352267) (lf 85765396856843) (lf 999917878088810570) (lf 352267)) (node (lf 11745468587) (lf 85765799608348) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 9371954901322555981888) (lf 14027448519) (lf 14027448519)) (node (lf 2105565) (lf 999880487445200916) (lf 2105565) (lf 2105565))) (node (node (lf 11879456905) (lf 105562444922932) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 94563771711528) (lf 106114751766673) (lf 106114751766673)) (node (lf 999920078253867162) (lf 936830094608564244) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424537) (lf 936849887629803542) (lf 3424537) (lf 3424537))) (node (node (lf 119309428007049) (lf 1117004866834595916) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953575583) (lf 918828887084318764) (lf 12953575583) (lf 12953575583)) (node (lf 1900708) (lf 828752500516749320) (lf 1900708) (lf 1900708)) (node (lf 3227973) (lf 1044926379994693664) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1204363) (lf 3359103) (lf 8560145030894435418160) (lf 1204363)) (node (lf 2886000675) (lf 918817891967991832) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874766004360) (lf 981890277923356730) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1007699) (lf 8781415867995595816972) (lf 1007699) (lf 1007699))) (node (node (lf 112710479093893) (lf 1116978478823964700) (lf 112710479093893) (lf 112710479093893)) (node (lf 11068532857727317475340) (lf 9371720694350722990108) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448525) (lf 9371927886321861476428) (lf 14027448525) (lf 14027448525)) (node (lf 1153061708849987774) (lf 118759605043220) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12013756563) (lf 136348770959412) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 5637619752) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690001951) (lf 999895882152001584) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 738675003700281370) (lf 3277089) (lf 3277089))) (node (node (lf 120407194837147) (lf 123154362794070) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197744825) (lf 94563772039212) (lf 141300197744825) (lf 141300197744825)) (node (lf 128108608413863) (lf 118759604944904) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178833) (lf 936853181466918944) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 702645106632753163) (lf 909831590682116158) (lf 4630814725)) (node (lf 11611185315) (lf 1143997876692008984) (lf 11611185315) (lf 11611185315)) (node (lf 59928551710789) (lf 123151745466426) (lf 59928551710789) (lf 59928551710789)) (node (lf 8121147479) (lf 8560181039900245147660) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 123151745089547) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 1008892084880883740) (lf 3288719403) (lf 3288719403)) (node (lf 1531287650685304900) (lf 1117019159478976596) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3318163) (lf 693636808134836246) (lf 3318163) (lf 3318163))) (node (node (lf 86321931657349) (lf 123151745237003) (lf 86321931657349) (lf 86321931657349)) (node (lf 855785096216887446) (lf 1117004865827602472) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 140202699612319) (lf 666607513789169672) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440941) (lf 7674611231267590848538) (lf 3440941) (lf 3440941))) (node (node (lf 1279038238836817932) (lf 1035951066443415563) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 9372062976718496792620) (lf 13624729795) (lf 13624729795)) (node (lf 16712016103) (lf 828743704692031500) (lf 16712016103) (lf 16712016103)) (node (lf 3391835) (lf 8560036937906308562980) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 83571944095768) (lf 1071984267011932264) (lf 1122439)) (node (lf 57727112241189) (lf 1116976278525345816) (lf 57727112241189) (lf 57727112241189)) (node (lf 936861435992506508) (lf 9371864829330008408128) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 141303956299993) (lf 972859992816402452) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1695919) (lf 94563771711499) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 981870486714236956) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 9372063002007264231514) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 1044917583901622294) (lf 3293453) (lf 3293453))) (node (node (lf 711652314142883974) (lf 105558888153099) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11585104749883086422042) (lf 1144034160575987752) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025212113) (lf 972859992011096072) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522875) (lf 8560199061995336056858) (lf 3522875) (lf 3522875))) (node (node (lf 2214846491) (lf 702645108646051864) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 1116998268757737524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8523735119) (lf 7453160222693544607756) (lf 8523735119) (lf 8523735119)) (node (lf 3359079) (lf 909828290939273254) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 8560181056392919564330) (lf 286739)) (node (lf 53328528777233) (lf 1116976278524985368) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638143173) (lf 1008926169741606964) (lf 15638143173) (lf 15638143173)) (node (lf 7047094321) (lf 891789696731185164) (lf 7047094321) (lf 7047094321))) (node (node (lf 1400971) (lf 918820090991050763) (lf 1071975472529522768) (lf 1400971)) (node (lf 1417261) (lf 85767678656540) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 981896874993287244) (lf 14966972619) (lf 14966972619)) (node (lf 2089087) (lf 7674584206371291693076) (lf 2089087) (lf 2089087))) (node (node (lf 1204243) (lf 5637570571) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 3892740136) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832853197) (lf 936831193717538838) (lf 14832853197) (lf 14832853197)) (node (lf 3277083) (lf 8191210135125922136086) (lf 3277083) (lf 3277083))) (node (node (lf 7969822186296669536392) (lf 9060401236) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114325167) (lf 1008900880973905964) (lf 17114325167) (lf 17114325167)) (node (lf 1892455) (lf 828753600028393480) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 909823886718533664) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597603) (lf 3506559) (lf 972886382974910512) (lf 1597603)) (node (lf 11208532131) (lf 1008889885857579032) (lf 11208532131) (lf 11208532131)) (node (lf 12175256455500754599946) (lf 112155958018106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 8191147079233580695564) (lf 679987) (lf 679987))) (node (node (lf 7527046280383705464964) (lf 9328558120) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 85767544537116) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027432081) (lf 9372062994310682837068) (lf 14027432081) (lf 14027432081)) (node (lf 17249067233) (lf 8191237155624174780436) (lf 17249067233) (lf 17249067233))) (node (node (lf 29138736029715) (lf 139647305891892) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819308695) (lf 136347495383080) (lf 12819308695) (lf 12819308695)) (node (lf 69825364451415) (lf 999907976779907142) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162407) (lf 855768595756744730) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 136348502523990) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9445602264933595545776) (lf 1116987273641623596) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365787996358) (lf 8191246156226359771144) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3342673) (lf 118760812396576) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221568645) (lf 774702701744422923) (lf 936856486981271620) (lf 13221568645)) (node (lf 56628003282983) (lf 8043645190834743672856) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928820162573) (lf 1035947767908483130) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114800375) (lf 8560199054298754662412) (lf 17114800375) (lf 17114800375))) (node (node (lf 1187975) (lf 136348502523944) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 864776896133988380) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470535) (lf 1035947767908483158) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 828747003898052630) (lf 3514795) (lf 3514795))) (node (node (lf 83572884127876) (lf 136347495383051) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107989974287171734) (lf 123151745450024) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 9371954918371161129118) (lf 828743704423596040) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309873) (lf 7674638252865355120666) (lf 3309873) (lf 3309873))) (node (node (lf 121506572230805) (lf 1117015862219309152) (lf 121506572230805) (lf 121506572230805)) (node (lf 1613893) (lf 5771837492) (lf 1613893) (lf 1613893)) (node (lf 16040681643) (lf 7453151215494289850380) (lf 16040681643) (lf 16040681643)) (node (lf 3539291) (lf 936849888569327652) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122313) (lf 1008889888475185176) (lf 1044953873557291070) (lf 1122313)) (node (lf 26940786647049) (lf 1035911484024733720) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 1035933474257272896) (lf 1695823) (lf 1695823)) (node (lf 141303956054201) (lf 6125012668180596998164) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 2214731789) (lf 1008900880973791243) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 8265123215508996046876) (lf 1450033) (lf 1450033)) (node (lf 12765696389844702937114) (lf 74775045341192) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 828753600967917590) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 1008911876090232843) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565801250972) (lf 1117019159478976552) (lf 105565801250972) (lf 105565801250972)) (node (lf 123709890961617) (lf 738665108095631368) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277119) (lf 8781587012478017601562) (lf 3277119) (lf 3277119))) (node (node (lf 2080595991) (lf 702645110525100056) (lf 2080595991) (lf 2080595991)) (node (lf 13893165251) (lf 981896874993221684) (lf 13893165251) (lf 13893165251)) (node (lf 16040911055) (lf 6051225687487578062860) (lf 16040911055) (lf 16040911055)) (node (lf 3285391) (lf 1044936279760633894) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 891813893100847152) (lf 1106053)) (node (lf 87045020344130017658339344) (lf 7084324427007554584600) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14564335753) (lf 1035951066443415604) (lf 14564335753) (lf 14564335753)) (node (lf 1657385142991847472) (lf 828753600296828940) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 80999653353768227677749252) (lf 85767678558219) (lf 1071984269159415912) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 1116978477548240924) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040845519) (lf 1144026463994544204) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902398014) (lf 8191102047635353419796) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 5570224147) (lf 119856096297012) (lf 5570224147) (lf 5570224147)) (node (lf 3959857203) (lf 5771788328) (lf 3959857203) (lf 3959857203)) (node (lf 14832738461) (lf 96765278027808) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 8560199059796312801302) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 126452897726548) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 864785692227010604) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 6494019600652427411464) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195211) (lf 1044931877552914464) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 9060122635) (lf 972888581998198832) (lf 1409359877)) (node (lf 12013854883) (lf 864774695634288664) (lf 12013854883) (lf 12013854883)) (node (lf 13758980291) (lf 1144026463994478650) (lf 13758980291) (lf 13758980291)) (node (lf 1728691) (lf 7305766414088694906892) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 105562176487464) (lf 253969) (lf 253969)) (node (lf 97318390243469) (lf 1035913683047710748) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 136347495612500) (lf 1728595) (lf 1728595)) (node (lf 17248821441) (lf 8560181044298291658772) (lf 17248821441) (lf 17248821441))) (node (node (lf 46731190542357) (lf 9060384826) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577405079) (lf 981890277923356712) (lf 16577405079) (lf 16577405079)) (node (lf 105785658228184424664121374) (lf 999913474338046032) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309863) (lf 7453223280784909303834) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 1035947770123173978) (lf 1286173) (lf 1286173)) (node (lf 1153027620096901296) (lf 1116987273641639980) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076870068535266164902) (lf 8781650052977196253192) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473749) (lf 1071971067906097184) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074183301) (lf 83566776221703) (lf 936859785516154954) (lf 11074183301)) (node (lf 10847144907794660253702) (lf 918817892505059352) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121510062301387) (lf 1117015860944044090) (lf 121510062301387) (lf 121510062301387)) (node (lf 2089207) (lf 8781587004781436207116) (lf 2089207) (lf 2089207))) (node (node (lf 1302667) (lf 94567060111404) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 918820091528314908) (lf 7449468967) (lf 7449468967)) (node (lf 12618104422856248672326) (lf 1117015860944044118) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227913) (lf 747680004065984534) (lf 3227913) (lf 3227913))) (node (node (lf 47830433718291) (lf 139646432919563) (lf 47830433718291) (lf 47830433718291)) (node (lf 16711622809) (lf 119852807929896) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 8559955857719852957704) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 118759605092378) (lf 3473717) (lf 3473717))) (node (node (lf 121506572181645) (lf 1117019159478976523) (lf 121506572181645) (lf 121506572181645)) (node (lf 13758931139) (lf 136347495383092) (lf 13758931139) (lf 13758931139)) (node (lf 15973564586) (lf 8559955859918876213260) (lf 15973564586) (lf 15973564586)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 1143997877296545816) (lf 8781587036667273412678) (lf 9740061023700435124228)) (node (lf 10920940892388331929636) (lf 9150566928849641881624) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 7449747535) (lf 1035933474257289280) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315055288) (lf 972862191839690772) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3288473609) (lf 1116987273641295883) (lf 3288473609) (lf 3288473609)) (node (lf 4362477615) (lf 9371954881531346681884) (lf 4362477615) (lf 4362477615)) (node (lf 122610379350171) (lf 792710508083281932) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195157) (lf 8560054944608236683286) (lf 3195157) (lf 3195157))) (node (node (lf 101715094462613) (lf 1144019867529101376) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823350956091) (lf 864785690750517292) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564942040) (lf 891787497707929608) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408193) (lf 747687700647411744) (lf 3408193) (lf 3408193))) (node (node (lf 6375596055) (lf 9150287705672744402968) (lf 6375596055) (lf 6375596055)) (node (lf 14027382981) (lf 1144026463994478644) (lf 14027382981) (lf 14027382981)) (node (lf 140203773452495) (lf 828747003226963980) (lf 140203773452495) (lf 140203773452495)) (node (lf 3457393) (lf 8781587019075087368230) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 8781650069469870669862) (lf 155653)) (node (lf 12819095703) (lf 864774695634141208) (lf 12819095703) (lf 12819095703)) (node (lf 15638077639) (lf 136347495596084) (lf 15638077639) (lf 15638077639)) (node (lf 7449976881) (lf 972862191302819852) (lf 7449976881) (lf 7449976881))) (node (node (lf 1138699) (lf 774704906874748956) (lf 8781650087062056714310) (lf 1138699)) (node (lf 90067113590792198824411146) (lf 9371981900930087698456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 9150566950839874437184) (lf 7449731143) (lf 7449731143)) (node (lf 1007675) (lf 891794094777696276) (lf 1007675) (lf 1007675))) (node (node (lf 9731940489) (lf 9328607284) (lf 9731940489) (lf 9731940489)) (node (lf 3288670225) (lf 864785690750451752) (lf 3288670225) (lf 3288670225)) (node (lf 122610245001371) (lf 1071933685383413772) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293463) (lf 8560081966206000955414) (lf 3293463) (lf 3293463))) (node (node (lf 101715094446217) (lf 1008918475777507404) (lf 101715094446217) (lf 101715094446217)) (node (lf 11732696719620923834398) (lf 1008900880973856812) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6913024035) (lf 6125057697579801018376) (lf 6913024035) (lf 6913024035)) (node (lf 3547567) (lf 936839987327189024) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204359) (lf 3473789) (lf 1044936280431722544) (lf 1204359)) (node (lf 87046201075363972785569808) (lf 9371720692151699734552) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1044949476048404616) (lf 1144050653250650164) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 974947) (lf 7305676342096147333132) (lf 974947) (lf 974947))) (node (node (lf 112710479126669) (lf 1116978477548142599) (lf 112710479126669) (lf 112710479126669)) (node (lf 11068532859376786292772) (lf 7527046286976412385308) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436448785) (lf 1144026463994560588) (lf 5436448785) (lf 5436448785)) (node (lf 140203773386943) (lf 972874286467776532) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10403111059) (lf 126453166161972) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703204) (lf 139646432870440) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690034719) (lf 101166210834470) (lf 53332690034719) (lf 53332690034719)) (node (lf 3178785) (lf 1071975468637208598) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897477251082) (lf 139646433132555) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 175926222913568) (lf 918828887755554860) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407277777095) (lf 8781442887394336833544) (lf 131407277777095) (lf 131407277777095)) (node (lf 3440973) (lf 122058139484192) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630618117) (lf 136348502523915) (lf 1044953872617766960) (lf 4630618117)) (node (lf 29140078370853) (lf 1008889885857628184) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 136347495596090) (lf 1679437) (lf 1679437)) (node (lf 2023543) (lf 8191237151226128269324) (lf 2023543) (lf 2023543))) (node (node (lf 385035) (lf 9060401192) (lf 385035) (lf 385035)) (node (lf 846771849111306380) (lf 85767544586268) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698569923) (lf 1035951066443415636) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 8781587009179482718228) (lf 3227907) (lf 3227907))) (node (node (lf 83417800140907063963435012) (lf 119852807700491) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16577454247) (lf 112155823800360) (lf 16577454247) (lf 16577454247)) (node (lf 140202833862863) (lf 7453115184498247565320) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244331) (lf 828755800259641370) (lf 3244331) (lf 3244331))) (node (node (lf 10477894764999764770828) (lf 1144034161180262490) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 9371927868729675431980) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 6124985642184786214924) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424599) (lf 6494001601647080685604) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 864774700667502616) (lf 122060287705182) (lf 188423)) (node (lf 1035923583015338118) (lf 981868287690965016) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724033677) (lf 918839882871832640) (lf 114912724033677) (lf 114912724033677)) (node (lf 206716307161204) (lf 6493929535256949604372) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695879) (lf 864785690750451723) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1035913683047972892) (lf 16040468655) (lf 16040468655)) (node (lf 136904298930329) (lf 9150593986731289870426) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195149) (lf 936831191234117654) (lf 3195149) (lf 3195149))) (node (node (lf 10268893331) (lf 105558753935371) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957909034) (lf 1008926169741606952) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457250336) (lf 828744803935240200) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440955) (lf 8560181047596826542106) (lf 3440955) (lf 3440955))) (node (node (lf 8117414155484147122316) (lf 702645107438092312) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687883331) (lf 981890277923356724) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523735143) (lf 6493929530858903093260) (lf 8523735143) (lf 8523735143)) (node (lf 3490145) (lf 855785095410728998) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 118759605223466) (lf 155659)) (node (lf 53328528793629) (lf 981868287690604568) (lf 53328528793629) (lf 53328528793629)) (node (lf 14564335813) (lf 126450683002932) (lf 14564335813) (lf 14564335813)) (node (lf 7315726417) (lf 738667307118886924) (lf 7315726417) (lf 7315726417))) (node (node (lf 614411) (lf 85770967138332) (lf 1044953874362597450) (lf 614411)) (node (lf 11611234467) (lf 864776894657396764) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 9150620994035402981440) (lf 14966989007) (lf 14966989007)) (node (lf 2105533) (lf 1044916484389994516) (lf 2105533) (lf 2105533))) (node (node (lf 14026940553) (lf 112159246352436) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 981879282806915112) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253801626) (lf 118757188919316) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162395) (lf 118759605059606) (lf 3162395) (lf 3162395))) (node (node (lf 828746454143238280) (lf 1117004865827602443) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 17114341567) (lf 94563637608492) (lf 17114341567) (lf 17114341567)) (node (lf 15570862244) (lf 972867688592605192) (lf 15570862244) (lf 15570862244)) (node (lf 3162439) (lf 999892582073188384) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3383707) (lf 7305793455477668479024) (lf 1335435)) (node (lf 3422871587) (lf 83568521281560) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 1008911876090232890) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 828759097855049740) (lf 1007667) (lf 1007667))) (node (node (lf 112711552966797) (lf 1144000076319801372) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068532859376786243596) (lf 85765799706652) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 123709085573325) (lf 9150593979034708475980) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153061708313116862) (lf 1044936278552674324) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14161240211) (lf 139646432870407) (lf 14161240211) (lf 14161240211)) (node (lf 12819308723) (lf 5771837480) (lf 12819308723) (lf 12819308723)) (node (lf 69825498701903) (lf 1044931878828441648) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326241) (lf 747682203089240090) (lf 3326241) (lf 3326241))) (node (node (lf 120407060603027) (lf 123151745466379) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115557171377) (lf 981879282807242796) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941383) (lf 999900281473581064) (lf 135805726941383) (lf 135805726941383)) (node (lf 3211601) (lf 118760006991904) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 83571943735320) (lf 936853188446388286) (lf 9463472261)) (node (lf 11611185285) (lf 7527136356769936703512) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 126450683002938) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800679) (lf 8781541968785162420236) (lf 8523800679) (lf 8523800679))) (node (node (lf 647215) (lf 126452897726504) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1116978477548388380) (lf 3288719399) (lf 3288719399)) (node (lf 1531287650685304852) (lf 1144040757645852756) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3350935) (lf 6125012669280108625942) (lf 3350935) (lf 3350935))) (node (node (lf 702645114753925252) (lf 126452897726522) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1107989974287270054) (lf 1144026463994478632) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1144037465621479630) (lf 6051198663690790535176) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3457325) (lf 8191120065332397817882) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305586188) (lf 1117015860944044039) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161600707) (lf 105557411708980) (lf 14161600707) (lf 14161600707)) (node (lf 1908967) (lf 7010429357724455305228) (lf 1908967) (lf 1908967)) (node (lf 3440987) (lf 828759099465662500) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 83568521052171) (lf 8560181067388035842110) (lf 1237127)) (node (lf 26940786663433) (lf 1143997876692221976) (lf 26940786663433) (lf 26940786663433)) (node (lf 990906280989769868) (lf 105558888316992) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136905775325369) (lf 8191029990041315360788) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7600842271574581133446) (lf 981879282806915079) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 1035913683047989276) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 9150621011627589025888) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 1071939182068498454) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 981890280943468608) (lf 1253401) (lf 1253401)) (node (lf 12953559213) (lf 1035951066443415592) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179345) (lf 8191029983444245594120) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162431) (lf 972891879056736282) (lf 3162431) (lf 3162431))) (node (node (lf 2214846487) (lf 7084252369413516525592) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504384708614) (lf 1144019866924613684) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8523735087) (lf 8191029985643268849676) (lf 8523735087) (lf 8523735087)) (node (lf 3457383) (lf 936849888703545382) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 1044953872215113770) (lf 548883)) (node (lf 53330676293661) (lf 1143997876691861528) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564237449) (lf 1035947767908483124) (lf 14564237449) (lf 14564237449)) (node (lf 1657385143260479568) (lf 936825693675978764) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 1663115) (lf 85770967351324) (lf 8781650092559614853200) (lf 1663115)) (node (lf 26941055131685) (lf 981870486713860124) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1008918473160163404) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 6494001592850987663380) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 9060401204) (lf 1543675923) (lf 1543675923)) (node (lf 105564995960976) (lf 105557411659816) (lf 105564995960976) (lf 105564995960976)) (node (lf 14832853149) (lf 765696606900404250) (lf 14832853149) (lf 14832853149)) (node (lf 3293467) (lf 8560145016600784257046) (lf 3293467) (lf 3293467))) (node (node (lf 972878684850667656) (lf 5772050443) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 17114325151) (lf 1035922479140782124) (lf 17114325151) (lf 17114325151)) (node (lf 57731273482311) (lf 972868788104249352) (lf 57731273482311) (lf 57731273482311)) (node (lf 3293511) (lf 936845484885409824) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 3539327) (lf 8191246178216592326704) (lf 7158066364012550996100)) (node (lf 11476967587) (lf 1035911484024455192) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 981896874993221690) (lf 120410416455883) (lf 120410416455883)) (node (lf 111830139851395718072385586) (lf 909828289194442764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046286980976582794) (lf 9060171816) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915460059301) (lf 85767678754844) (lf 103915460059301) (lf 103915460059301)) (node (lf 123709085556881) (lf 119852807929940) (lf 123709085556881) (lf 123709085556881)) (node (lf 17249067201) (lf 7453376399873705295892) (lf 17249067201) (lf 17249067201))) (node (node (lf 46731190509587) (lf 105562176487482) (lf 46731190509587) (lf 46731190509587)) (node (lf 16577454265) (lf 139646432919592) (lf 16577454265) (lf 16577454265)) (node (lf 69825364451407) (lf 936859781019861066) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 891797393312579610) (lf 3211559) (lf 3211559))) (node (node (lf 981871590655615114) (lf 139647037456470) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1153027620231151800) (lf 1144008871808499756) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365787996326) (lf 8560181037701221892104) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3375445) (lf 118761215098912) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 83566373568519) (lf 999907981276201030) (lf 10000375941)) (node (lf 10846892702916925472774) (lf 8265006119719660945432) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 12249124497688531386436) (lf 1117012562409111610) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16712130791) (lf 8781559983183671934988) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 136347495235595) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 8043645193033766928412) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 1117012562409111638) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 7010456384819777716246) (lf 3383707) (lf 3383707))) (node (node (lf 85771907383428) (lf 136348770959418) (lf 85771907383428) (lf 85771907383428)) (node (lf 1107989973884518550) (lf 126450682986536) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1144037465621381278) (lf 7674512142180183867400) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3375413) (lf 8191147086930162090010) (lf 3375413) (lf 3375413))) (node (node (lf 103914386186381) (lf 1144037459715145824) (lf 103914386186381) (lf 103914386186381)) (node (lf 11953868503918561476612) (lf 119852807700532) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1949898) (lf 7674512144379207122956) (lf 1949898) (lf 1949898)) (node (lf 3162463) (lf 118759605174308) (lf 3162463) (lf 3162463)))) (node (node (node (lf 22541666164741) (lf 1035911486239457304) (lf 972891881875308612) (lf 22541666164741)) (node (lf 57727649128485) (lf 1116976278525362200) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 1116998268757901376) (lf 5436465227) (lf 5436465227)) (node (lf 136904835801273) (lf 828747003763834900) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288473613) (lf 1035922481355735084) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 9150566931048665137180) (lf 35737416622125) (lf 35737416622125)) (node (lf 12765696388194831515674) (lf 999873891919446024) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 972868789043773462) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 1035933476472012864) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 1144040757645852712) (lf 1564735) (lf 1564735)) (node (lf 141302345441489) (lf 747672307484590088) (lf 141302345441489) (lf 141302345441489)) (node (lf 3309887) (lf 999917874867585050) (lf 3309887) (lf 3309887))) (node (node (lf 4228112411) (lf 8043483061248158040088) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 1008918473160097844) (lf 15503777987) (lf 15503777987)) (node (lf 16040911023) (lf 6125012663782550487052) (lf 16040911023) (lf 16040911023)) (node (lf 3309935) (lf 1071957877524906022) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3375485) (lf 909828291610361904) (lf 1138821)) (node (lf 87046200935750735069642768) (lf 7527046284777389129752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15638077577) (lf 1117015860944044084) (lf 15638077577) (lf 15638077577)) (node (lf 1657384043480219696) (lf 7453232280287582666764) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 81000833945388945089052676) (lf 981870486713761803) (lf 8781695136252470034526) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 1144000075715117084) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712209) (lf 981896874993303628) (lf 1712209) (lf 1712209)) (node (lf 14093884496544365527102) (lf 8560036929110215540756) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 123154362794036) (lf 10134659219) (lf 10134659219)) (node (lf 3557187619) (lf 119852807651368) (lf 3557187619) (lf 3557187619)) (node (lf 1008927827197264028) (lf 114357061681184) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3440925) (lf 972891878788300822) (lf 3440925) (lf 3440925))) (node (node (lf 50031738740763) (lf 126450682986507) (lf 50031738740763) (lf 50031738740763)) (node (lf 175926223028272) (lf 8043645201829859950636) (lf 175926223028272) (lf 175926223028272)) (node (lf 56631493189671) (lf 828759097586614280) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244363) (lf 1071953475719790624) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 9060171787) (lf 8560199074089963962416) (lf 2483101701)) (node (lf 12013887651) (lf 918817891968040984) (lf 12013887651) (lf 12013887651)) (node (lf 14698520779) (lf 5772050490) (lf 14698520779) (lf 14698520779)) (node (lf 16510501042) (lf 7453340366678639755276) (lf 16510501042) (lf 16510501042))) (node (node (lf 385041) (lf 105557411561483) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 1116978477548339228) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 139646433149012) (lf 5839167571) (lf 5839167571)) (node (lf 1157564758855778496) (lf 7674755343157132083220) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 29138736029701) (lf 5637619723) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819259559) (lf 1008911876090232872) (lf 12819259559) (lf 12819259559)) (node (lf 105785658223678075989245982) (lf 5460866824533992112136) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326247) (lf 6272640667264605274138) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 1035947767908483083) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 1144008871808516140) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 5534689831825006821388) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3490133) (lf 122060286967840) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221666949) (lf 83571943882776) (lf 1044946176573243466) (lf 13221666949)) (node (lf 10847144907794593103878) (lf 8043699234030272217112) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082829) (lf 1144037459110920250) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023655) (lf 999917873928060940) (lf 2023655) (lf 2023655))) (node (node (lf 1433739) (lf 94561490010123) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 918820091662532636) (lf 7449600047) (lf 7449600047)) (node (lf 12618104422856248672278) (lf 1144037459110920278) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260681) (lf 792716001010778134) (lf 3260681) (lf 3260681))) (node (node (lf 10256524826167014998022) (lf 918839882200645639) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136902151184537) (lf 123151745466408) (lf 136902151184537) (lf 136902151184537)) (node (lf 193520556818512) (lf 675614713043927048) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506485) (lf 1044936278955327514) (lf 3506485) (lf 3506485))) (node (node (lf 846763051944411276) (lf 1117019160754192486) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1679557) (lf 139646432919604) (lf 1679557) (lf 1679557)) (node (lf 893005) (lf 8781316788803793485836) (lf 893005) (lf 893005)) (node (lf 3342687) (lf 828759099599880230) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9740061028098481635332) (lf 1143997876691730443) (lf 999917877820375110) (lf 9740061028098481635332)) (node (lf 10920940888539839889416) (lf 9371927857734559154200) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 5302214727) (lf 1116998268757917760) (lf 5302214727) (lf 5302214727)) (node (lf 1121531562716496056) (lf 738671705165398036) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 5435957257) (lf 1144008872412823596) (lf 5435957257) (lf 5435957257)) (node (lf 35737416605737) (lf 9150620974244193681436) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510733439179) (lf 792710508485935116) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162391) (lf 7305703369191469744150) (lf 3162391) (lf 3162391))) (node (node (lf 119307280507029) (lf 1144019866924613643) (lf 119307280507029) (lf 119307280507029)) (node (lf 69823350956079) (lf 918828887084269612) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214564942032) (lf 936823494652723208) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440961) (lf 792723697592205344) (lf 3440961) (lf 3440961))) (node (node (lf 6375858207) (lf 9371648634557661675544) (lf 6375858207) (lf 6375858207)) (node (lf 14564253893) (lf 5772050484) (lf 14564253893) (lf 14564253893)) (node (lf 140203773452463) (lf 7010456379322219577356) (lf 140203773452463) (lf 140203773452463)) (node (lf 3482023) (lf 999917875672891430) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 828759099868315690) (lf 286725)) (node (lf 14966579351) (lf 918817891967893528) (lf 14966579351) (lf 14966579351)) (node (lf 15638143175) (lf 139646433132596) (lf 15638143175) (lf 15638143175)) (node (lf 7449944145) (lf 8191048000041778364428) (lf 7449944145) (lf 7449944145))) (node (node (lf 106507) (lf 774704900767711243) (lf 8781695123058330501190) (lf 106507)) (node (lf 10994466657705893576714) (lf 9372062965723380514840) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449862223) (lf 9371927879724791709760) (lf 7449862223) (lf 7449862223)) (node (lf 1007725) (lf 936830091722489876) (lf 1007725) (lf 1007725))) (node (node (lf 11879456909) (lf 105562176487476) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 918828887084204072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120410684874907) (lf 81372115107860) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 8781442895090918227990) (lf 3326231) (lf 3326231))) (node (node (lf 119307280490633) (lf 1008918473160097803) (lf 119307280490633) (lf 119307280490633)) (node (lf 11732696719070832476190) (lf 1116987273641361452) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15637979301) (lf 6272631650169745866760) (lf 15637979301) (lf 15637979301)) (node (lf 3178821) (lf 118758396182560) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335431) (lf 3506557) (lf 7674701315354766327856) (lf 1335431)) (node (lf 2617548835) (lf 83566776451096) (lf 2617548835) (lf 2617548835)) (node (lf 1044953874094915720) (lf 105558753935418) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 974931) (lf 7453250294686092181516) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 1116978478555529244) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421184014633310388236) (lf 774704903452196892) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6510223377) (lf 8265123241897275113548) (lf 6510223377) (lf 6510223377)) (node (lf 1153061708850118878) (lf 8560081965106489327636) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12013723795) (lf 136348502523956) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703188) (lf 105557411708968) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332690001999) (lf 936845487368699952) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211553) (lf 8560289131788860375062) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 119855827861590) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691421881) (lf 8043699245025388494892) (lf 106115691421881) (lf 106115691421881)) (node (lf 131407277777063) (lf 891813890416492552) (lf 131407277777063) (lf 131407277777063)) (node (lf 3457357) (lf 127555697704992) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483200005) (lf 139647037456395) (lf 1071975470382039088) (lf 2483200005)) (node (lf 29139809902597) (lf 1035911484024504344) (lf 29139809902597) (lf 29139809902597)) (node (lf 44535388921925) (lf 139646433132602) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523817079) (lf 7453376395475658784780) (lf 8523817079) (lf 8523817079))) (node (node (lf 647179) (lf 5771689995) (lf 647179) (lf 647179)) (node (lf 846773498580074636) (lf 85767678803996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698569875) (lf 1117015860944044116) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 999917874464931860) (lf 3252619) (lf 3252619))) (node (node (lf 83418980732527781374738436) (lf 123151745236999) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16577454231) (lf 112155958018088) (lf 16577454231) (lf 16577454231)) (node (lf 140202833862815) (lf 5534689829625983565832) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309867) (lf 7010528444612839030810) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635348) (lf 1144034160575987723) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624713411) (lf 9150593961442522431532) (lf 13624713411) (lf 13624713411)) (node (lf 8121032745) (lf 6272559594774731063308) (lf 8121032745) (lf 8121032745)) (node (lf 3490135) (lf 828753601907441700) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 918817895927611416) (lf 127557845844072) (lf 319495)) (node (lf 26940786663461) (lf 1008889885857841176) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301325) (lf 8486421113790339317824) (lf 121510062301325) (lf 121510062301325)) (node (lf 206716307144808) (lf 828744804740546580) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1433759) (lf 918828887084204043) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1116978477548601372) (lf 11745452199) (lf 11745452199)) (node (lf 16711884953) (lf 9371954915616207143002) (lf 16711884953) (lf 16711884953)) (node (lf 3244301) (lf 118757322391574) (lf 3244301) (lf 3244301))) (node (node (lf 10671562903) (lf 105562445086784) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909018) (lf 1035947767908483112) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 193520556703776) (lf 7305586267904576503816) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473723) (lf 7674755346455666966554) (lf 3473723) (lf 3473723))) (node (node (lf 990895282651824268) (lf 6346382606463792283672) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 56630687948871) (lf 1008911876090232884) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927759) (lf 828744804203675660) (lf 7449927759) (lf 7449927759)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 999900283755282474) (lf 286731)) (node (lf 35736342732825) (lf 1008889885857480728) (lf 35736342732825) (lf 35736342732825)) (node (lf 15638077637) (lf 136347495612468) (lf 15638077637) (lf 15638077637)) (node (lf 7315726385) (lf 792710503452639244) (lf 7315726385) (lf 7315726385))) (node (node (lf 1155211) (lf 85765799510027) (lf 999917878491463760) (lf 1155211)) (node (lf 11745452195) (lf 918820090991149084) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 9372062987713613070400) (lf 16040730831) (lf 16040730831)) (node (lf 1810621) (lf 6125057704176870785044) (lf 1810621) (lf 1810621))) (node (node (lf 14027202705) (lf 112155286732811) (lf 14027202705) (lf 14027202705)) (node (lf 105564995961004) (lf 1116987273641295912) (lf 105564995961004) (lf 105564995961004)) (node (lf 990912328639266970) (lf 82471224082454) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195163) (lf 999900282413105174) (lf 3195163) (lf 3195163))) (node (node (lf 972861642219094152) (lf 1117004867103031372) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200686117039) (lf 94563771826220) (lf 140200686117039) (lf 140200686117039)) (node (lf 1605796) (lf 8560027915313891016712) (lf 1605796) (lf 1605796)) (node (lf 3211591) (lf 101166881308704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335443) (lf 3408255) (lf 8781532981377116962864) (lf 1335443)) (node (lf 6644097059) (lf 83568655499288) (lf 6644097059) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 1116998268757737530) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 7453277316283856453644) (lf 811091) (lf 811091))) (node (node (lf 6346382602072256233604) (lf 9060122664) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292645) (lf 864776894657495068) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206735) (lf 9371954907919625748556) (lf 15101206735) (lf 15101206735)) (node (lf 1148553160883421374) (lf 1071957876316946452) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7748434236364146507923) (lf 139647037456436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606375) (lf 119852807700520) (lf 12416606375) (lf 12416606375)) (node (lf 69825498701855) (lf 14497022075) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227941) (lf 765696601867157530) (lf 3227941) (lf 3227941))) (node (node (lf 120407194820755) (lf 126452897726550) (lf 120407194820755) (lf 120407194820755)) (node (lf 141300197695665) (lf 1008900880974118956) (lf 141300197695665) (lf 141300197695665)) (node (lf 135805726941351) (lf 1044936277747367944) (lf 135805726941351) (lf 135805726941351)) (node (lf 3244369) (lf 118760543928352) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 83565568262155) (lf 118760007991358) (lf 10000343173)) (node (lf 94569074278532) (lf 864774696976515096) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162629) (lf 136347495612474) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523800663) (lf 972888579582279692) (lf 8523800663) (lf 8523800663))) (node (node (lf 81605370723245044590002182) (lf 126450682626059) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1144000075715264540) (lf 4228259887) (lf 4228259887)) (node (lf 12544308434414017740820) (lf 1144050653250650196) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3449251) (lf 6272586621870053474326) (lf 3449251) (lf 3449251))) (node (node (lf 702645114753925252) (lf 126450682773515) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1107989974287270038) (lf 5772050472) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1008928926708908190) (lf 6124985639985762959368) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178801) (lf 828759098794573850) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 1117015861950873696) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 112155286782004) (lf 14161633475) (lf 14161633475)) (node (lf 16712016103) (lf 7231790286609372577804) (lf 16712016103) (lf 16712016103)) (node (lf 3473755) (lf 972874287541518372) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 83571944112152) (lf 972891881472655422) (lf 1368199)) (node (lf 57727649128487) (lf 981868287690981400) (lf 57727649128487) (lf 57727649128487)) (node (lf 990904631520952460) (lf 981890277923520576) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 141303956185305) (lf 8559964871516177481748) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187857) (lf 981879282806915083) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 1116978477548617756) (lf 16040452263) (lf 16040452263)) (node (lf 12765696389844703002698) (lf 9372063005305799114848) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 6272631657866327261206) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 981890277923356683) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953559197) (lf 1117015860944044072) (lf 12953559197) (lf 12953559197)) (node (lf 141302345490649) (lf 8559964864919107715080) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211583) (lf 8191291202118238208026) (lf 3211583) (lf 3211583))) (node (node (lf 4228128799) (lf 7526974227183351070744) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504854511622) (lf 112155823800372) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13503584176538181550126) (lf 8559964867118130970636) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3178857) (lf 118759605190694) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 855785096081817648) (lf 548899)) (node (lf 53330676293657) (lf 774702702281457688) (lf 53330676293657) (lf 53330676293657)) (node (lf 15637979273) (lf 1117012562409111604) (lf 15637979273) (lf 15637979273)) (node (lf 1657385143260479536) (lf 118756651302924) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 1155085) (lf 85767544340491) (lf 8781695128555888640080) (lf 1155085)) (node (lf 26941055131661) (lf 1008892084880736284) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1035940071327039564) (lf 14966972615) (lf 14966972615)) (node (lf 14093884496544902529118) (lf 828753600833699860) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1812111379) (lf 5771788299) (lf 1812111379) (lf 1812111379)) (node (lf 105564995944592) (lf 112155286732840) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101305037) (lf 909811794976522266) (lf 15101305037) (lf 15101305037)) (node (lf 3326235) (lf 8191246163922941165590) (lf 3326235) (lf 3326235))) (node (node (lf 972878684850651272) (lf 119852807913483) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1144019871287591070) (lf 1116987273641410604) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 61029942616135) (lf 8191102041038283653128) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342663) (lf 118759067353120) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 83571943604235) (lf 8560181059691454447664) (lf 1089541)) (node (lf 12013838499) (lf 1116976278525083672) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 1008918473160097850) (lf 13893214411) (lf 13893214411)) (node (lf 2023635) (lf 936849886958714892) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980775231620) (lf 3892641803) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 95119232770189) (lf 981870486713958428) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101206673) (lf 123151745466452) (lf 15101206673) (lf 15101206673)) (node (lf 17249018081) (lf 7674737328758622568468) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801122323) (lf 105557411708939) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416508055) (lf 918839882200645672) (lf 12416508055) (lf 12416508055)) (node (lf 69825364418639) (lf 999910175803162698) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 909811792090497050) (lf 3227943) (lf 3227943))) (node (node (lf 981870491076804746) (lf 139646433148939) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1153027620231151792) (lf 981879282807259180) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1071984270166769830) (lf 999917873659625480) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3391829) (lf 999913472794427424) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 83571943833624) (lf 1044943977549987910) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 9150449835259330035736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386380) (lf 1144034160575987770) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2040055) (lf 972891878117212172) (lf 2040055) (lf 2040055))) (node (node (lf 1433745) (lf 139647037456424) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 9150449837458353291292) (lf 7449468971) (lf 7449468971)) (node (lf 65427317907527) (lf 1144034160575987798) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178761) (lf 8559982887014198624278) (lf 3178761) (lf 3178761))) (node (node (lf 85772108734596) (lf 139646432919559) (lf 85772108734596) (lf 85772108734596)) (node (lf 12953526425) (lf 136347495596072) (lf 12953526425) (lf 12953526425)) (node (lf 1144036915530023070) (lf 972858892499451912) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3391797) (lf 909828290133966874) (lf 3391797) (lf 3391797))) (node (node (lf 121506572230797) (lf 1144037459110920203) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459208065340948484) (lf 123151745237044) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1949866) (lf 972858892767887372) (lf 1949866) (lf 1949866)) (node (lf 3244383) (lf 1044936279626416164) (lf 3244383) (lf 3244383)))) (node (node (node (lf 79790579942186610048679940) (lf 1035911484024225803) (lf 8560199086184591867974) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 1143997876692238360) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 1144019866924777536) (lf 5436465223) (lf 5436465223)) (node (lf 1153058410315186392) (lf 7305604288900155785236) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5435957261) (lf 1035922479140667403) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 9371927859933582409756) (lf 35737416622121) (lf 35737416622121)) (node (lf 122610379350227) (lf 666609718516678668) (lf 122610379350227) (lf 122610379350227)) (node (lf 3293455) (lf 8191102048734865047574) (lf 3293455) (lf 3293455))) (node (node (lf 1261025489527685140) (lf 1035933474257109003) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35738356244527) (lf 1144050653250650152) (lf 35738356244527) (lf 35738356244527)) (node (lf 9445746397716005191888) (lf 792708304429383688) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3350935) (lf 1044953871141371930) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 8264843990133075312664) (lf 6375596059) (lf 6375596059)) (node (lf 15503843527) (lf 1035940071326974004) (lf 15503843527) (lf 15503843527)) (node (lf 17114718415) (lf 6272586616372495335436) (lf 17114718415) (lf 17114718415)) (node (lf 3375473) (lf 8191210143922015158310) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 936849889374634032) (lf 1204357)) (node (lf 87046201075363972919820312) (lf 774702704428941336) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 15638143113) (lf 1144037459110920244) (lf 15638143113) (lf 15638143113)) (node (lf 958547) (lf 8191102043237306908684) (lf 958547) (lf 958547))) (node (node (lf 81000834017446539126980612) (lf 1008892087498440732) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926672416781) (lf 774704901304713244) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465229) (lf 1008918473160179788) (lf 5436465229) (lf 5436465229)) (node (lf 141304358887647) (lf 7674611227969055965204) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10403094675) (lf 123154631229492) (lf 10403094675) (lf 10403094675)) (node (lf 1466531) (lf 123151745187880) (lf 1466531) (lf 1466531)) (node (lf 1826911) (lf 14496473120) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 8560226081394077073430) (lf 3473693) (lf 3473693))) (node (node (lf 50031738707987) (lf 136348502523988) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028256) (lf 9150449846254446313516) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 7305703361494888349704) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 111063023042592) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 9060401163) (lf 972891880533131312) (lf 4630585349)) (node (lf 801734203301724323) (lf 83568521330712) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 14698537163) (lf 119852807913530) (lf 14698537163) (lf 14698537163)) (node (lf 991349) (lf 7674701295563557027852) (lf 991349) (lf 991349))) (node (node (lf 647185) (lf 112159246352424) (lf 647185) (lf 647185)) (node (lf 846773498580123812) (lf 1144000075715215388) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6107603027) (lf 1035947767908483156) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 972891878654083092) (lf 3162371) (lf 3162371))) (node (node (lf 46732801155093) (lf 9060401210) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819259543) (lf 1035933474257109032) (lf 12819259543) (lf 12819259543)) (node (lf 123710025195727) (lf 6051162634893771505672) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 828753601236353050) (lf 3457321) (lf 3457321))) (node (node (lf 18143888236557) (lf 1117012562409111563) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 8265123224305089069100) (lf 5033730115) (lf 5033730115)) (node (lf 1908841) (lf 5682263784414951669772) (lf 1908841) (lf 1908841)) (node (lf 3539285) (lf 127557845188640) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221798021) (lf 83566776221707) (lf 118761215950928) (lf 13221798021)) (node (lf 11745419427) (lf 9150503878454858579992) (lf 11745419427) (lf 11745419427)) (node (lf 121509793849541) (lf 1117019159478976570) (lf 121509793849541) (lf 121509793849541)) (node (lf 2039929) (lf 8560289126291302236172) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 94567060160556) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 9150503880653881835548) (lf 11879702699) (lf 11879702699)) (node (lf 12618104419007622332438) (lf 1117019159478976598) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293449) (lf 101165136347158) (lf 3293449) (lf 3293449))) (node (node (lf 84023517438318590189256710) (lf 918839886160166976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136352328261784) (lf 126450683002920) (lf 136352328261784) (lf 136352328261784)) (node (lf 1585320401457250336) (lf 6051207670890045292552) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522869) (lf 7453340374375221149722) (lf 3522869) (lf 3522869))) (node (node (lf 990878240020267148) (lf 1144040758250029158) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613957) (lf 918839882200645684) (lf 1613957) (lf 1613957)) (node (lf 892973) (lf 675616912067182604) (lf 892973) (lf 892973)) (node (lf 3375457) (lf 972874287675736102) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061028098951421958) (lf 1143997877564981272) (lf 1044953874094161990) (lf 9740061028098951421958)) (node (lf 10920940892388331929608) (lf 9150593950447406153752) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 6375989323) (lf 1144019866924793920) (lf 6375989323) (lf 6375989323)) (node (lf 1153058409375531192) (lf 747678904554356756) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 3288604689) (lf 1144008871808172043) (lf 3288604689) (lf 3288604689)) (node (lf 3288703017) (lf 9372062967922403770396) (lf 3288703017) (lf 3288703017)) (node (lf 121510733373595) (lf 101164466003980) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211543) (lf 7453277321781414592534) (lf 3211543) (lf 3211543))) (node (node (lf 101715094462601) (lf 112155823800331) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956063) (lf 94563637559340) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564909264) (lf 118756382867464) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3473729) (lf 792724797103849504) (lf 3473729) (lf 3473729))) (node (node (lf 10671579287) (lf 774702701744554008) (lf 10671579287) (lf 10671579287)) (node (lf 15637995717) (lf 119852807913524) (lf 15637995717) (lf 15637995717)) (node (lf 1144045712428351662) (lf 7305604284502109274124) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3506545) (lf 1044953871946678310) (lf 3506545) (lf 3506545)))))))
set_option maxRecDepth 524288 in
private def p38603 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec241859b2425486e06786f30db601ea8bac233057645d237cc6f9019d4866031817302bd485e06a80e70621485636d87aea42709e4363c0630d8d1dce06786f50fe61dcc1c15211819e1bd43f98773070d483e26c91a0a3a705cc8e9520d8dde033a905c363070d48268a88256900720844018634a40f0dd41aa520580c609a401e8076a40705cc07c826d059a1cea900c063007e01e28b0c1e901aa039c34a838507320c5239dc063230e1f6c39d82550026001c8b0518780c61b7c3829186a2f745ec12d51ff8fe61dca8b2c019019e459436147478fb61d1a8fec11d23f701b4103816aa3f304ec09c8bd0a3e707d404491f28f1720243c551f7846a0b0a3cbc7770f2d47d608e8152a3e70e0c0d087750fb61c52399c733019d47c602b82b722cf08d412746f18de2033a37dc363019e459c0d041458076018c07c81bd00f21bec0a251efa38e0e928f6c107061947ae8d3821aa3d30ea41aa51e780c603c404d807923cb1b6c373428586c60a128f1c4c10a4213c28f0c20123bf0b8c1cb51cf81ce473a8eec08b0509476e39f8812a37f18fc8df51d985fa0e928ebc37b07394756417876390421d8a8e9c06301f207b410d815d23a31c0439451cf81aa0c528e2c10723891bb63d987770dd9473602d81528dd71d1c3ed86eaa397041c15d830ca3930b8418a5197811e041c15d9196a38f203c3be51c585760c42331c66323871a244068821103d1cfe3fe873ea29b033c8a68078a30b035407091848da71b4c3de51c1a1ea15828dfc6470cc546f641787cb90421f2a3b0c761105a1de48ddc3030739203e408880e8def1bdc06751b98f8e1f9c41947b790421eda875c64306360c9a3a0c74121d60c1a894d1290ec11a6e32785290d3546de18d8324905720b441591388df71bec40d86d8a36b04648d051b3891e03b28d8c49b0aa51b3608286cca35f08cc127519f8c860c6c8cf51ad850e1d0e06791650e8546ae40c8740a35308ac2cf825c8e6f202439b51a78e521b6e40486daa34b01940ae51a382e6086a8d0c065019e45f40b1519f864a445c1b3519d905a1d828cdc643064a44dc33146e590361b9285dc6350d1242ec40051998daa1a6a8cbc057015d465640d8742a2f745ec39b518d80ce46328bbc1eb037e033c04e87338dde206437146cd811e013405746cb8f2e033c36686f88d831ccc39d86c10d961b5c3ca9176a3271bcc06746c7819e1bbc37986c10d8e1b5c3c89177a2ee01ea8c8c0cf07d61bcc8c7c8090f2146361158256a3170f0426c83f0a31304648bf518780ee00140ae475181360c1c372881b0ea146160278082a307025424480eca30345f4067517fa2f2033a380c8090e0145f6380917b90121bca8bcc6f521c205723a9c6cb0ea545de00483eaa2eb015c12746fd90321bf28b9c065007a03e40b9917180ee033c8a6d14d0dad1c4e3f98712a2df1e343925159a2b2033a8aed15d0e6545b60f9815ca2d72064399516980d6020a387c81b0e1d1e3640c878ca2cf1c3c8b2c81b0de1458e392821c8e7303fc39c5159a2b21bda39cc21b019e453439241b5812206d2381c7030fe61ce28b0c15d00ee457e37e915d90321b5a8adc81b0df5456612a91578d961cea8aac1010435454e0838310a2a31cec06786cb0ded06e604881b8a29f08ac12a41b9824a06e28a6c8190ddd1fee30b86d18da21fea8a5c6470d3245268568660a28f008c019824ea28b1a6436ac82b0daa207640e8688a28702440dc5117a22e1d828a0c23b0c791b4e3698814a27f08442b0513d814a11c289dc19b038d44e63239118a21344243b05137901a1d5e41087568d9f203c367877d073944d632084bd0999446e07585548ac71a242b1911b103d44ce32b86b906b219ea898c7e50da61e041cf512fa23a1582896d0dd006944ae10b8560a2531b543bc51278ac2449632084bd0fc61ee42665123842e0e7a890c3032189447e2ae911d8f6e446e41087e0a2331a0434d47598eb20e7c367877ca22f20b43aa5115864e437e34490df0eb1199631f8664900b201431a51138e3a1ee640887b88f931f244168718a223194c354510f8fa21f9c3b4510d905a1f22885c7c9221320b440551078c6a1f344088804a20b136c3da87c1905a1f02881c71d220320443ac50ff86de1a4287ec2e9052143ee289843d08d11fde34086970c2a20ac41687f6a1f3198487bc55d21eb203c40887e2a1e71ac433c50f18c8212f426550ef846a0ad414850ed80d6042c041456b879615aa875c8190e9d43a606a80d90a9d1db640c876ca1cf1ad4872c36d0d21438e3c990e18fe61c0a86fc8111045437611b863ca1b7194c2a650d9893603b286bc1230991435628b846ca1a71ae433f50d18caa19f23eac8190fa9433e28b8470a19b138433f50cb8ca619ea864c4a90f1a20643d550c785ca17fa2b5c0950922110a2a8c5710ad61a4222cc095078e11622a6c55101d2153222cc4590912110a862c689073a207c410877aa187146c860c3710d2142fe28d8690a17b13bc34487c9217720b440e50b984720a4285bc2a5216b1a243a687fd104942ce28b8690a163048c09681e0a15f12bc25b80eca15b202c855c82d105542a631f864b0cc9429e31f86650c520c92852c5df06021872851c6830a42130427750a18bba115284fc3010bbe0a92330c63f0cc1) (ReplayFast.packedGroup 6 0x6c40da812d0a114b1e36b807aa58b01540a952c389d6153a960c48d0aa94afe018812102460fe495ec5ad0c794aee2ee8616a573196c35352b789c20d7a1e6c3cd0c791bee04582d50df51bd604582d506c61bd28aed15d04ad49de25f84eea40b089c93b9204a56b043c18a52b3837e086a958c4790f31492e036820501d9201602d924b10090eb61d68690a55f00e42288079255b479404e52ab8bee1a9a954c01f22d1458e37e9162a4fb013c93e52a785ca0c42952c41f03214a8e1b182d50e1a46ac951801305114a8e1b181f503414a861d482e306294a7e17182092491436610490d88e5f08a4143872f04914a761de83e8a4c708140369262a5371b94393529189364a4294cc347067e18f294bc49707f1436617890d8a52b08149045293a34e0872948c6a524fd4a3e18d8364a51b114404e528b8072487a944c5a507f14a1e381825c8033438400c52858e0245b2233c2bd0d21076e08481db08ce02c21d5c3ab0d214a0e26c8162a5031e648b1527f85e217fa93ec18522d10f161e283f8a4f7009c1275223852e00e491152798b260fe293bc6d722d6095293ac05122d149ce2cd9271877a0faa937c49901d949b63d584a8a4d71d5488684eea49700bc0aa52458dfa480a921c11903d61b9c38091a488cb042423280b2a4470a1c91180768e83022c14a82290e8148de3448783073d48ce1e4863ca44f07dc3cc521f80ee457c8b650cb8d62432a397c72f0e891b5636a8696a43b013c8b452199046484e3f2855ca30b46140b5475181ea010c14e8750a41b1ea44115209823a05aa901c17322d90d4e02a91f486970d2c31c83528e830b2c3a04751810e1d428f3c087248946d60339208a2f7019c8bd51998d0246628bbc0f322ed46a60469212a33f0b3490e518b88fa48da360c0690d8145ce0f69172850b022c142514b81fa12a2850c08d246520b616c91b4905301a48d4482788fe462a0a2c1170289209604391e682bb07b40ae482180e2492a40fc1ed2431206e0f69202903311dc90f4811810e489a404c685233d201602d824e8ffb1a048a5407b80c601ea03bc06300ed01f6031807c80f3018c03c407f80c601fa279c68309e513be34184ee834302240d0425580ce095204fc087013d0a1e0458286834702240d141a78112069a1f6c06907d90fae03483ea8137021c04d4431811a10c21f4c06907d10fc603483f087df01a41f741a58112069212cc06704b10976033825c84af019c12b425b80ce096a0b1c06502c5057e032815e82c301940b0442f811a10ba04ec0870139028604380a08feb128c85043298c860ca2193c643064d0cae321832a89a3190426844cf8c82133a266c64109990c9632183248513022c1444433811a10ca34bc6810d2d0d96342836489eb1a0c27a44f18d0613c21b5c68506d50da6342836886cf1a141b346678c7e199a265c64109951a6634086988d3b1a0434e47f380da490a3f8c81110091f1640887c48e17204438547e79042207a3d1c8210f451d2641087488e37208438d46c590121b12397c8090e5d1e6640c920c8d7f206435f478590321e623c1c7850f051dae3c2876a8ebf1e143af47238f0a1c8a3f2c7e70fc91f463f387d08f8f1f9c3e347bd8fce1ef23d4c7e70f511c863f387208fdb1ff43f647a78ffa1e9a364c82d0d911fae41687ea8eef1ddc3f847dd8eee1f723d9c7770f651f6e3ed87f48e631f6c39847d98fe61f62395c7f30e551b0e40d86c28f13206c3c4468990521a22411c8270d11207e40f8688900f2094344480190461a2231ac8070c691b26400863480331b2400c46c58d8a0062361c6c300311afe35f8018a3d703e403191eaa4d30d8c0fa82d50705453e033914ea2db0464032916ca4bf07ac92f5267820a01348b451b78c8646da8f1c68323c51a6e340869aa1fb024c87e50ef812643ba221c095088502de04780b68167023c059426580de0992148c093052142e604990b88163023c05840af811e02ba05ac08f016905ae036816a836702440d941b1812206c20dbc091036d49963598690a4c70bc48d947418e820a1a8f5d1eb00ed4986149824ea4bf022408b81bd03411d363ad81df8ffa1d320eec1df0d1e0772908c2cf01fe0e6c18345318a6614c490843f980e20fe23bad18707731f6c3ba43b187721a341d8525d83f21cea3cfc7770f3d43b602890eca487013c921470d90321c3292dc08701ea0a74021809a82bb04540b7815c810701bc085808305c2495292cc2c524af041c18a525586ae0c52929c09104064922928c4090b65493e17083108e87035406c85568deb1d0c14440cf8dea033a926c4e30b01492e087848b01d949260879247891a03b2922c733013d490e0bc8082a4830b9418a517980c6033c0319178a47f0e6c10d523d960a2c0c1bd8b10a477022c8d0520f8226483a91cc78d0dad48de031808d0d96488291ac7850f060e928e8d1d1044548ce1e08432a29f0b4c8a75231821e45f2917c78f0f37206c3cd517d81260b7c07646ef80c6033c37788190dae01ec00392088f23033c8be815e8de7033c37786f31032202436b879100f200241f4522d80de0b8407651b583ea02248da522b81b248a60758310a44f00e404f517ba2f6033a912c0d90629488e36d8744a42703ec23e9212a44311d403183c107d5487e03183eaa43b)) (q (ReplayFast.packedGroup 6 0x9929c6d34506e202c29c5c5552713035425c522f88fa0f041f8922f08654e1e08784b8a70b019c11386bea70712041e0859f07e14e062cf83eea6ff023423f8798a6fb09e47f9537b85b207f48c95379820e0acc0595377840206c29bac64d0d314dce16f82af26e308d414850a78ef61df43ab880f214d4dbe415880aa6db12fc278536b8892111c6e75369860243129b3c61726cb1b4440952d5a5aa0fa28ded1bd09e14d8e01c9361889202729afc4ed085d477614b809b0dd647729aec1f3023206829adc7e510454d6604982e901d94d5e22c8dd2a6ab045408c8dbea6a704ac8a153518d861b623c8c0650f214c8e02f8034a6271acc35351818cba18f24f0c2cb04520a5414349db890a165c1f549cb83da46040b04317820e02ca187c31701ae0c3a4ded1010ef926c628d80ad03cd25de4bb83ba933b17942e18616931342ac34b4977a53e160243bc4bd10ed253e29489238d361584451c7e5106521de34d84cd0f7220c23e7c6b90d21055e08f81b082a3055c00f81508f4b1e9439080870f9e228c04493228f4b1e944f08681133a190441188770bba253a467c3dd0b1121de46785d113b51f3e3e789cb119e276c35b887711ef174432b86768f9f23dc4de88cf13b61e944f08089011a4cc43e787a70ba216241e983dd0fea262243bc8f7137a248c4e5899d0f4a2784291808d01124cc43e587e10ac21f343e284bf265226c446789db0f4a278432784dd02de139c43b4923919e276c47b89bd09ca21dc4ce9329027e248a4a7c58907ba262247bc51511ee1a444a788cf13b61ae44bb86b713961e944f0808901160dec1b4876b106a1a6c4d848f78112022c1b888f71246253c18d836b0ece077c2ef9312a69f0bac877534d8c82201a9a5c10909714d2639181caa68f201c368861ca68b042405953438f7a208a99fc5230ac14c3e25e87b70995233e3d289e1119e203440587b70f9642ac99f8989261e26f44ce933b087a12ec2ec85d505d617fc24784cb07a643ea9a0c37b06d14cfe467880f0f4a278431f8681267b177440053018bba4c0299dc5130c8e10f428485d50bc6147c34b53398eca44048755337a65e133298fc513263d4cd63f0855ca667181c34b53318a4613ca997c7bd265b205433253298112023497784bf264f1f3498ec7b909994c66319836aa617191c332530787ba11c297cc2e9072d210e10b85668f4b4c1c35989cb011a021c3d287670f4e210c4c492f38946177422b4843a60e1ad44bb86b313961e943b4872125fe228c8ce86b113b618fc3458843010a02240468087265220742ef88f7015a4bcc4de843d0bb211bc700828d07b60f840d68034a5e71e943b487d1261d1e9698386b313964be440a87e50f4a4bcc4de851f0aba1274251898907ba43ea97cd3070d62233c4ed47a58f4a26f4979d2f30cb618f4044808b06324c62979d3070d66272c34186b113b618fc35a89770d1a1a2c044808d097613d43e687d30fa21ee4391882325fe17742ef88a3131223dc056899d099a04c40f347a5a60e1ac44ed86b313961ad44bb868b1086021498584bb1362267432587a5131210f428685d90baa0bac2fb92f30e3a4bfc45181ab01da0294259846ca5e74c1c35892f313b51e9698386b113b61acc4e5808d010e128c2ee92f90f4a115a985d3070d62276c31f86b313961a2c04680870a1210f44c484a30bba115c3d39329100d4c1e98587d30ed602240459306a627021c045836f06e225dc47b930d86020aa2985d30b13964c4c98789bd263a26242ee899d0c824c2c4e58541264e1aac1ba932926194cae0a081caa6531a144a7530d8d121dac98648cf919e198432589b0919f171c46753278bba4c2c4e58541011a021c322865313b6199440687a308ae12742be531da616272c2a0931d263f10f4284531d887a4c2c4e585411086021428686370d56080435382f10bee03b425a857ca61f0224046930ea62702240468511264d4c2e044808d26264c7498587690fa24ca2985d31d26264c2c451851b263d4ca62ee89890a264c9e98789bca64b0dd41cf530ba63a4c4c32d8089011a4c2c355851f264a1c6488684f3137a144c98f53258112021c991c1cb124605044ce531f8bba262298ec94f263a228c044808b263e23dc873892312ee0c6c97f836b2643467438c531f8bbe4c4a98ed3130d220dc42ef88f6a6371f4427a531986d6253a98bc18903c14c5634486230cc94c4e044808b129e1a1449186432623207418d919d06d54c2e044808b06ea4c2a987d2ef13394c36044808b26170da44a753098f4e1f3a983c94f12464c1618d836aa60302340439300a607470c33253018946115a97fc089010e4bf610a81c8a5f7478c97987cca5f3203c3dc866109964bde2df92f587a61622979c80f0cc94bc635d8690a5df12fc27a52ed80ce1e548c791572326003c12b52eb803e093a974c5130a1d4a6e10d929b01354b9e02c80b0a5cb0f04971c3eb247201ea871c06509b2209c8718162a5c3010403280f325be057437e86e2a5bf070c04d52dd859e0e6c1c152db807e03ec13c807a8ee70b3c1cd8772a5b314640f352d7807e0fac96ad23900f14b4e02680b0a5a307fc09281b08aff138c2bcc57f0d1615e2967c09b25360872966c1f92349488e07d826d05a608ac91152cb81ee0114228809ea593) (q (ReplayFast.packedGroup 6 0x511aa2dd09501a6219c0b680e300de01ac012801b02de054c6ad8d4f0b7609bc18a8d5090cf219ca2bd45721e7194c879486786b6157c439807100d6127421283dd0946219aa2cc03f00f24f961eb87890db14b5e012801b09ce054a802c06d00d6401284ac5d11fff195c1ac93e49f0f0c0c1d24ef5877a4b5a2afd09506b6157a6d0c26704d236822afd4590abe3bd442680e301a601bc0358fff1b2a17447c34fff909a3ffc13682710ba2038c069831520893ffe42680e301a601bc2e88fff04f20c547ef4ef5a8b2516c842855f00e23bd4a2e945f1f5e17447df94350b3609c4466545f80da05cc2dd82710ba23c8aa2ecef501c6034c0358d7f0ba216ec7c3cdb904de0c546d04ef580de01b40358d951dea05cc7c3508581ca0384842545ba12a0d642af806d1e42423c84e945d1f7a05cc0378ffd01c6516c426545d86b64252a2dc26d256a410aa2cc359212942760358db6a12b157c83280e501c242543588554a12b0394070867b210b194c2aa50059cce40146a9806d00d6420e0b78d64a00b01b4733806b1af1399e802817302ea399a802ce8302e23b7a801c25d0e06058a6b4cd6902de3552736c0250036054a2ddc8c9042e22ea2afc55f01c203942aa85bb00d605b403680250036400c6b68ee902ea054c73650038abe038407285550b76400c07080e50aaa05b40358025003636040b781531ab1400e0b68025003605c40b981531d153fe684190031ff2165c8025083a12a420c2cc9084a12b166c2cf909c8b77157c07280e301c216eca2c85930832139c2ff855510f6179484a54598b76139c2e788748b7716ec1ad9458931326243ef54598abe515a2ddc55f0b76515e07180e100de01b41a5865727ca0e5aa2ad2132231514e2f286968b77157c43d866d0b75484e9098832a8a30e74a27c783106916ee2dd835910c151361338da28b7721342dd837b10b916ee038806f06060e743bc90ab22321a7432685e30b7621d24d8c371136150e63ab8326a86f05cc0ba8e688abf50dc33a84e7287210342af884d118a232446083591176085c2b287e10f6e50c4457544b9aea09bc6bb544181c6034c18a543f84e209e47bf455f8d62194c1ac855ea80f2254a03455f804a006c0a9943f288e51142af944112c5511649d8901027e21722afc0250036054ca23806b0abe24444cc85650fc21fa43ab8783236e0e9413a82731b05157ea25887310ae51142af544b81ca038444a813f123a157c3f48783073e47641ba88db0d560dc42a794498a2a1a42a23c06f00d63a3473f82711a9550fe012801b02a6038c069806f00d650fca238971123a21cc09f831506063a9e7538d5104e23a52a23d441042e215c42e855d288b1f843ab91b7288709042c8544192d221844838935287b04fca18943ba76a43aaa1cc07100d6009400d842507a60d640a99439287650f4a1fc86b1332085c4b1543d80da01aca1f891d287a21caa1fd43f10de12f488f84caa87f01b40358217120e50f609f8e6902e63552a1dc06f00d635f47c282711f7150e6012801b02a6213446488c1117622bc10b813f1d0d50de273865321e61064a1994369f9b09b41348fcca86f01ac6d4806f1fda038c0698315286e407c136884ca86f01b40358f0b1b5205cc7d0543580e201bc2dc543380de01b41c6834aa86304fc89a542f8dba1e4c1f4800900f150b62e985b2a5bb07bc96e542b8d82095aa14c12b02420782a13c51503cd509611382db04ad508e3c5879ca84316ac9c74f8b9f3609b47c5541f8be616caa0ec46128370f1c22154198cb61aa28eec2d101ea464a281c503228506861b1829728320684002801323b9506638a87130e8e1ba414280070135477616591dca82f07cc08c8162a82b01940fd86f6a827034c06883c700ba00d2a08c5050ad5503e169825c82af073c0ab540d8f721df2a05c37103c64b64a04c11f2285501e424886b0282215a44ad407111204fc44a5407827604e4488540580de099401680eca8071f240e454018cb21a9a9ffc6490cc14ff635d90e4a7f7189c31493b8a7f314642be53b38cb60e349d9534f8bb24d3c2ea53f7887a11ba9fac28b0bad4fce29184eea41b48343fa53f186e202b416153ef87b20f7c01a53ed80b202da1d9c3b305e6185a9f5c24127d3190c86f53e78caa4f9635c8678a2bb457403d53e38f8213729f0c13b22694f7e2e68588a7bb0dd435453dba6b615829ecc01902b94f5e2588580a7ab146c2364e759d0639d40df8dcaa78b14449e253d3901a1d5c87553d1864e4f3e3af88170cc94f361b793a2a79739f40df8dc2a6934d2434450dfa1be46da9e4c80d0eae46da9e3c81727814f0e31f93c2a78b025404885410a194f0e8e193c18b8e19829dfc5bf0b154ef609f8327276a4eee25f84cca77313349dbc327276b1d7c3df401d803a00b412753b38d6a1aaa9d8c8070da218529d7c7fb100d4eb616180dd01a20c52972c47d25c94eae40386d10c314ea604a80930bb14e9e34287e6a74b177441151e586364452408c03900f2479440853a3811e024428c81e2a7431b4c266539f838606f4701539d8da2201a98ed31d10014e6e9a184ca9c2f070470b539985ce08e41325397a4024e568af91a4a7270b849c7462f80b202ca312c6250c5e136a150c6430eae1f9c150832aa72308f431e538f8466) (ReplayFast.packedGroup 6 0x54caabdc057016155e610a9236aa674feca9955778c9631faabac14127f655a2ab9c241064955c63ae875f0f7a1a2431584cea9c7538c267556f8c864c0a893c529224d55b629493daaad705049945569aa361992ab3c6970c061572ab2c53309dd558e1b687ceaac31ac4a74555f8c7e190c493555d83364c12aadc2e92ab308041cb5557a9020e92aaac7cb2669554e0cc9304aaa300c40118152aa9f46dc9da84caaa9b0f746a4554b896603b2aa4c6b70d2147be8f78664aa8f1f444198696aa8b1ad43535117a22e4a3a8f2c6850c864792aa1c37b237e44249475541a1d644dc8df553f8cb216f2a9ec2350b1552fe2f194bea7ff17049ff553b87ba4f7aa9cc5e50b821ff2a9bc1ff024a06caa9ac2410b1d54ce3329531901a1d5c3db94e4aa5f18cc266552da76a1332a95c2412a530f4c2c75527896215daa8fc5cb2a3d53b6a7684ccaa4b050419555238b961622a90d343099d514e3269452aa3f19542d94eaf9d5e182c754551d828204fc4fe551b9e6a2032a8cc4bf27e5442e25f93f30c8e442aa8bc141027e27b2a8ac9bd0749544e1d291c70cc1442e8858660a66f12f499b551186160b1a87ad0f50ccd543e9829117236d543630883a4a6df4dbc33249238a520dec10a8922aa17050489a549182820854a489134aa13173c2da550787ba163a99bc64b266d5036a069134aa0b0f84126858eaa07440419355018c7e190460253758bca4dd2a7fc3e108e1272e03289caa9fb04fc0a089f6a9f7166c8a454f98b8217948a454f786ae0d2aa7ac6810fce20348df54f386064d1aa78c191082a0632a77c4d129db4ed419554eb842e27a2a74c6530d55539e7448ebf0ab63b1aa72c4cd29c718cc19353118d0a4c429a4c64102824d22a70c6810c8e4c0a8e1d1c30ccd537e2f294dd8a524522a6dc64b260550fe10a935aa8171464a0541a1859e0682967c0f3259d1bee0fa86fa8deb07d437a516381f2458a2d0c64d0b4150be07e942e9f1750fc7c551dd810e47729bdc06726f54e2e246938aa1c707ec871520b85aa482a95fc499257d462e07e918aa90f192ca43409f8086027aa38c06728e14fde28993f6a70312149c0528d81ee4a3296fc04125bd4abe07b92ae850b0b5414254d988fa4282414c2d71051209e0348826828b05d40a2482580722092a54c4752951529610194a4a9af080ca45546f808251ba6a4c51b1a914e36084938c82bb01940ae50cd8d6e4332a60c6b5298152ae10194aaa8bf1ac4a2f41db80aa076a888c6b1222142e617390b8a9ab167ca1554d38112022c98254d18936533e17580eca99b128c2ae54cb8c861a1440346d38da642a2997c64b265e50c2a64c1310655531e4078660a98b172c33c83310b69530e85a82a8a9830e34a0c54bf86ea5062379c6f30006004496a46c18d820962a5ec173210952ee30e93650ccd52e68af8078a35f01448d754b7852a4842a15c6c12855154e24d82090d4a154aa07c22b281d52d635986aaa967016c0aa5487897a137a70bd4871c2e3ce2a58c6510c96193c67854af8cba16caa56c10b062952ae0968502a5a7041496951498c8e452434b54a9877e111c21754a7825a141c8a1516383e605cc8b192028097012c1eb54a5892614142a954a388761752a50c36f293f1ad41da549d85c20992a4dc059015d526628d81e6a92f1e1421854958976132aa49c4bf099552463db87e10acd523e34b90ad0cc94d6e9ad8566a91b15b4961548b8a0a06caa44c1ed01fe1e422b4c56f0ad21a4294dc0f3253522064608881028222baa43c1c3037a3812a42c7e50acd520e1d2856729031f943c0547f83f651f626c815ea8f70dd41a5525d81f64972a3cc301074951de15c927aa8eb144c236532d8c96136c3e3932c8aeb1b9404d45738ae615d293dc01b24f551be0e1946ea8e70adc0575471811608ac361546f81e602722bac5750d21027e14e809ea8db1e6c21843afa8820eb61d783ac8b4317942d0546b8ebe0caaa34c2150acd519e3309137064d519626c89aaa8c708ac8da518d85a64632902c26924095186012801b02a9517e3298676a8bb0a442ec545b8be21aa29e7d3cf21d508be012801b02da054a116c22f045a1b22a26c59d0cc21b2440553d38cba16f2971c793231e43848c9800d02bd3666a268d98a2ef02248bb512f8f361cd2842c2d90e753cd63ab832a9e5b07b47964e13a10a3cd40e08e12a10b070c0de8dfe9ddb1bf48d24e638c8e1a5a6afc43d0ba9352605684709a8f0f042174895a7a6199a433c1bf1a91157e2e8855e8b771d64875455f8b76219c6a3889502e205cc0b6855f093a01c40358025003610941e98d5f1cc6054ca2388c09cc712f489784ce9abf05b4012801b02a6511c4644d47912a219c2dd817102e6157c24e807100d626ac212899307a6158488e84d08d83005c00392e28b77157c44a80fd01c2425443380e500e201bc03685bb1dd23bac7718edb0aaa09c423b859b0d82096c16d82d91dda1a9477045bb82da01bc0368025003605d40a98e6f1cc609c42dd489581c24254069886702da0394071806f00da01ac012801b210a35bc6b68d611aba153c0a985bb1a8e09bc13588951ac6357c28a830d0572472c0f3508590ce01aca2d8d81210a01ac6c180711af601bc6ba859b0b7205b4012801b119a266c0a98921027e)))) (q (q (ReplayFast.packedGroup 6 0x30c479a8c96a04f19d48294f3586f64dd23fbc2410fee190c79a951b204e46dc1928c5b18aa30e4319852309465552813c6810eaa1d7c88686890bba32b4654951919313cd63218f350c5a18a418d8661101a409c3f391490bba30cc2998c34a04f2cd4b3d8c3a9e6b0c943af88172b611fde3fb951b17b659d45f58bf9183a0dec25190268fef57bc3fb8f35101a0c0c3e58b1f163a2c94a8c8b188fef2f9c5f68be522162f822b8c5d9092a02541b885190d22437c125824d2d021fdc2c483c7088615c432e85f5286a59da2b8c589078e1254221967f0a3202542ff80e301ae00d40d6850b0ade15c41fc81e1029245a421447f78bb2125486f85870fee4f7c2ff4d279a4e4d1ab41c06d01c20e5c1a556798bba1a22b3bc51906e200d4b3b81ad0146078aa05c0ed0146502ab3bc51901da06ac2a18035262f131c2854f359026205c36887830c2e17741ce8bfb06f62f3a3fbc5d9092a0dc428c869121be161c2df9681049a092c12095490bc6038c06b80e70bea0bbc17896830fee14642218031228657ac0f081310aae15fc24e93170c363cd43fc5317888600c4af585570afe1274a80931717b62fe434285dd268d1fde1b885870b7e09043fb551b99d61a0cb3c4c8f8bba198a3fbc4430062450caf585570afe1274b42951b2cee323ca58830316d22d2c5bb85330bba1fdaa8dd51b2b6157ae1af95eaaa3714640f081312a3556c633091bf2b615a1e3248ce0ad0b59d498bd5ef26ca4c5ab41c519012a110401a81ad098e142c2b7857107f20784211814922d14c5e28c856b088600c48a1968506960d7c98b81e124fa5a0c21155ef8cc246fcaf756858aae05ac2bf9683893a18542ee8bf317e22fec2999148ad0302b49f8843d05ca0c5406a940aa1bf0dc416282bf01464902647c64318d2323c61785dd0d02437ab3fc495012a18dc263803501c650d42ff567d84de09e46c9567b8bba4f0ab3ccccf1966323c5bb86410bba4ebe18193aeacef31f41818b60aceb2fac1818b22ace714649fe5671896215fab37c64d19bd59b632e85b4acd7192c3315669897e12f463c561bac362072b33c64f23721a5ab32c6550d6e13842e78676a7af1adc27093d6acc7193c8a2524d896249325d5c4bf175556a625f95a8acc312d425680ecacbf589c85454db8c7e536ab2ec7b5099946e68dc84dcac4f203440588150f6e1f043f29626a6df191c9b753e3a7c6202ab2dc7490ef51bb637684a8acb31e1437156578a3e178c3575655a76a133ab29d61b0ea959461f185b2a37b193c2608533237a4462b27c16f09b959360cc81e0a6b7128c9ad552f827e200488a87b92a5d592e09f946aac931f9c3bd9478931326242b056478a4614a45375485842e5212b22c9bd064d590e249854eaa9712acaa5526f80e249bab20c4a3268d58fe88690a2ac7b14842b0563b879a0fe2b1cc2ff0c3558de0f092c503c553be09f94eeac6b162402f824eac67139cb18c5d128bd58be2518842a15b19948568698a5f7192c97d562da70e043c0758312ac57147cac256298cb21aa2b13d13509ba58960b78560a9c318fca70562386020bfc59d5555aaaa13baac9c2172b261a22b10c2ff0c2d587e25185c729770bfca5d561d86024eba9d5c3012755586e88684f0ac33447ca4950d389ce0d7486956178a52514ab0ac3012c270c0c584561186ea5582b07c303161958362518618ac174fbc2c4560987a6524aaf3d5e70a1d581e1808616ac0b0f4c9cd5603805e00cc264558b827e562ab00c0d90aa9459609b9164abff04fc9dd55fd848a2da23c3c6bf0f0e0f5aafdc51f0d5557e610b83a4abef1e9c3dd50f7a1ee199298ac62727354c0e98a875f064a18b43149302abeb18b419255f387b6163aa7fc51b015653faaf8c2ff054957be3248c22abdb0bf41ce525d897a4e6a827cf0d1fde36ac8108eab209e0b640b8925cabd705ac1a555e989261254ac255e789261552af2d5e51832148460855e58a52148c60455e397e614845f851c38c7e470aaf0c55b207d3eb67d6906f0ab641c288ac64322294c5640b9314abbf03ac2a755dd8a425554851518980ca4622aedc5292426398aaecd4510d31575e1228324abab14cc73155d3a6ce46faae8c5e50b821852ae7c5330d2d573686e824eab97066427a556589825592ae4d52d0651571e27390d0ab431a0cad055c58fce570e3bd83a488af128c04c8456ab8314a489f55bf853a0caaac2c6b12b09540ea8186230c5a4f42aded51b0ccd56ee26084eeab7314cc2918cdaaa0718fca8155b78c7e4c0aadacfed04da36a2abbc6472aed56ce323864b19ad56c6324864b19c1198e31f8662aa270854a8951c1a382199297ec09925f9540eab788010c52540aad7c6570c7956b632187e6975713045d546cf8d9e1982ad5d0f7237d56a62608cbaa27b146c89e55a78c821f9aad2c13f0999568e09f9568ab3f1d7cacf55a1897e4e6aacfc6290649567609f9532ab3704ec51c559989b237629dbd3b709a1565e2948696ab2b12f4a9647eb8fd6202aac9c78323b15646120858aa73719049cd558d8c825634411558fa2021ee4a978328ab1b1ef4a18558ba76e50c2ac4c2f32189561e10a820f1465561632986a6ab07191c340956eab03015c05b557f879e18f2a35d46b0d110c36087830ca16b42d4155557d8282) (q (ReplayFast.packedGroup 6 0x20bc41987b70fca132cb86855c9a931914037806d22320dd4a7b49a78b6e5a842948523134d275643d852910dd273e4f185291365272607080250d220dbc0d849ab8ec60d924ccd3650cc12616038806f1fd213647f8497182e205bc6c14949807a4e1496348c9a6a201ea2dbc5b7119124769d0866091e3136440f489fa61e2032439c07100de5bba2dbc5b7113e1734439489f8cba16da439d4350b6d2106038806f2ce916de2db80e501c617fc42089cf1392170c48e855f00e201b4012801b2c66174443989ab1332054c09f8ebb09b239ba420c9c90b8616dc2f186492782204c368884112e20c0c30b861b0bbe177424e88f1130a0f746a4858f113e090448e9575133121062db80e501c6272432485ff278220343ab943306ae3bf44a445b79082273c2db89c90b86157c28f958513aa16dc4e485e500e201b42e88f2928ca421a2dbc07100de173c2db48419082367c4e48f0729822752783c6492782202c855880d0eae01bc036937506ea25241a583571dfb247443990eb027e2662420c8411b3f01bc03893d2908325c406980e3062a21044e48efd1e0e273c32493c11026205c36887831b3d3c1e181807100da157c28f958513aa179481c94651e0d3bf64e489710606034c071831500de3f8c2f289d51dfa273cb15855e9dfb25c44e486492782205c3c188130da21cfc06980e3062a0c0c2e19037108201bc6cf8fdf04f6369620995349b3f0c0c2e1903700e201b4035806104a636948198d9f1dfa40e420c84130bce40c47c8902d01fa07b40b9803f2299369681b806d00d6167c30b90470c363c1c6d285dd082603f41d2902f02e60ef4a2c503780e201bc82490370b3e3f82b86c3d3093a1092ae1c5b1291d50be23b942ea41707d4905551b815a546a9ebc51727ad56fe35d93f8813f03d404f52df81e64b7aa74c6b129d14c5e28a9316aa2b1a04b7154c58cae1adc1ad970ca2c30b748b0517f80ca45fa3b9c1ef0ee54b8e03292e2a5ab1954a62481f82e650bc870881f002a001496a429f853e56fa150d51521d50a7e343829f0542570aadfc7e710021dec88095bf07490c26185830901d95c1635985112e0953a632986a705e253a22fec6590bfa1aa2b88c4c1033613c2b87c14121d55c36272867aae171c3c9ae5103a20643aa1d0c30107415c2618d813927a1323e2e08c8eae0f12fc09d84cd222644ea1c8c391071e03b2b82c5410af95916b2296c4ae0708542b057019d5636ac0b88f0caa23028ca8856ff8bae42e42de56fd8122025428756fb8c6e18e409756f9820a02cab6dc0d52db5068607a81a09ac705d40b78d62adef1c3c36c566f8c8e59bab7ac5af0c795bce25f84ceade308241cb56ef8cba16e2b76d2f90402078ab75c24b0b155ba60f381e3023e4732b43d2070d9d52c6a589686a1073004a498c129ccf14a490c4d79867618f26a9ce671af2420c6a956e786365b62123c247236d5b0e12296c2adcb1a145ee56e38d061a1462b56e185064a3ab6fc68d03cd5b761bd95ecadb7450c0f14e6b812a39aab6cc37b06cd4b06960850ca62f06b498b56d785be0b942eb56d5a9fe459ab69c2df05215ab60ff816aac6b162cb5695e180be16227cbd5e11f2d4a36022928c846f08dcb1a56d18402450a975c02f25d553d66db8ffd04da410a735c3c7006935ae31f94f49aaf35ac7448d5702e639aa773c00d0f3135ae6bf8d6b02ea3b9a6bfc16f02e235fa1e7c3cf08851d663ac8324ad9f36ac810826d1fdd54063219500acdf52c4b3756cd869a060c1aa56cb85da0992b64c1cf032d5b1e0d481e0ad8b0dec1cf56c3abda26f48db56c188821752838cfbd20e20e6c82156bf8356142ab5ec5e116995aee32e96ab0c795ae662d8529189d3f36122950e9b3b36746c58fcd1f8d5ade12291b6ad6b31d41bd8c44ad670d44b58c1290c795abe06b80d5072d5ab62ec91670b155aae18f96aaad0701bc071968288cb016423256a582ca063a884d1090ccd3676b528d9c8ae315c42eb56ab864200d26dacd6f09b236d2a47c2ef04c942b632390ac9f4b191ca474dad9fe236b48118f0f10363e92b54cfef1faa09a46d551d586f644648ea8368ad4f08141cb56a584e6099c6c956a383560782b50c9d5138a14844da569f9b5e40941368ff2ad3b059c0c7569b988e46dc60356998c760d32b4bc5dd2623190c988569586f60d92b23d64714f214cc538569394fa5a462908a769b3b3f747e68d9c8de701a4379568f80ba054ab46c37b06ca475434e568b987a14cc61f56898cae57bab42c5192a915a062ee8c30acff2fd42ee939aacfb0484091863cacef04fc89356758b9619542dc53078a364c1aaf7c32106995556b3e8fdd04e23672a8dc51b08dd546628a8508a8530d6c1a6510ba36e0dec88b50df86f6414e4a48529127d1fde9e491be8ae31fdc2c5824b0b12017c2ec83c70ae202541b890df0a2a59fc34886bd20a6145432a94350c7a50a401a50538ae217643fb85890b16017c12590df0a2a0f1cb3f8495012a17fc07180e7006a06b482950df878e125404a83710886507428d93f105ca0c5406980351362047c0f147f7a1be161c9ef85d9092a17fc126824b0ae2176424a80950bc6038c06b80e705ca0bc43fb8515088200d40d684c720a7155428547f7a7e212e42ec93f10b7e10b42e887f6992f) (ReplayFast.packedGroup 6 0x54c89a87bd102a06544da90a906b6278a1f3c13101ca03842aa85b700de01b4012801b004e05540a981bb02da0f9c294909d0abe3ff47908fbd01f21fc416c881b240a410c7ec824f05260aec4128e5c8fe314a49b7862590ee267a2cec0f125150f9e012801b02a616dc098891513260f9ca9989cf06b61656036806b03290f9e2af953313650c76a2796c482b7196c41e815b0fe2157caaf85b70c8a278c340831d133e12f426d87c30f8e1f143f388330fc6559a18ec83d0fe2157c0ad85950c4a03940708555063a19744ec83e700de01b477b889913c6249c42285b700d6267c759816d0b3a0dd41be837f069606247c48e9b043204dc8bf459d90ee3fdc098833503190c7641e87f10abe056c4f189272abe16dc4cf84bd0d02211432280610cba27641f2859f0b3a1a5cb33882f10661edc40187e5226a046c18e856102864f6244cc0e501c215542af89e30b6e35644cf483d82b61fc42af89b28fe3195c0ad85b70cb6273a312c5b712f2157c329897b0a5225a20adc5950c4a056c2db89690a52196c4bd462582b6189432d89a68c4b1fc40ad85950b6e189428a86450cca20343b18757107a55f44c985290cb6268a41ec51f115a2262312c5b70fe2056c28f85950c6e142c0cc883d042a16dc28f86450cca20343b187570c4a22b6294865b115a23f4b4146258c4a414c49f483d82b620f43f846258c4a25261bd893e91fb23f446b483d8c8a16dc33288170f060e7c1d282cf03fa20343b1883d102a1f9431f806b00c2159c23c81030f321b5c3088303260655bca81804700f633ca3f8c15b0b6e196c7f1891482b7056c2db85950c8a03940708665101642ac3f8865d0cb615544a4897528a625ea4a4c65b0c8a199440b878300de01b403589491a9225641cf839d05e636b419a8ff71b62206c78949598cb6191433288150fca5c0c456856510161f0440687630eae05b4037806d06ea0d2c46b88fd138a130497d84dd03e645b44dd86ff06ee5c2a47ec6370a2a256428591b72d6e066412088fd260a0dc414183af057d352632286650cba202c855936f06f64d424ddc665102a1f9440587c1101a1f2c26092fb2146157426e808908ea46224a4c92f26de0dec4804565902e1e0c40a87e504321594423c1030749130e08a84c309b91fc632e862529f226ba0adc15b01c2165432f806f004a4dbc1ba95ea82b7056c312c65b1369056e2ca80e10b6e1914072807100de01b4035865d0cb6277c4bd8555125e211c43d82171dd23e247d88d8123de056c2cd83e502e209b407d89492b79165632285b71a9240dc75d865b0fe2165431289b5138a21ec26090a9101a202c40a87570f821f9426e856102de18d687589588c4b16543f88ebb206e16dc6a486251f4a19742f289ae8c4b189432e936f1f4a0b741cc86450c6a17944dd4635a15220543f2913f10161f04406875709824bec2b084dd02b605bc87591f28c4b1974a7c88748b2b1fc432d8ebb206e35249d086450cba0d5c9b283752a2a4dbc32f863f136a268c4ef8959097a415418d87b50f7a18d43e088150c4a165433053a180da01ac1ab8194a70b177488a5351a8a625328b7c76320a51fc69a8819901ca038432d85551d7640dc2db8d490c8a01b403587f10cba45bc1ab936506ea44644178763031a414c098893f10ee24ea8b7c65f00e201bc036806b004a006c0a984e91ffa3c846db907d1d8e05c48168874a27312f4406880b102a589c3db90ab0f821f9489a90f12272398c26d855d0ac205041de81ef090a45ba3f8c645136a268c3f89384a2df040410d916f07d54e1625e93652cbe21ea3f8c4bd0c7e19141ba865d13be2564342831b20a61d9440787c50fe219842ca84daa6a3352432f8ebb01ca038432d85550c6e142c28a9351004a006c0aa8d9f80da01ac6cf536580de01b4a7b5351804a006c0aa940709d23b1a8d3c63f274d36ee0cd91e29b6701c40358db30b3e36ea75dc65b1d7520f6a69883c8237046c08a84cca0a70c6c1b34ebba06e16dc6a48645234e26d4829831b1d762754963d04927a13aee18d864500da01ac75d93d0a34f16dc2948d49206e4536854880d0eae1edc4ac91b70482268c843d52921e14156036806b09d2268c89a81310319412609f8992a07312f426d50378cb616dc48a80e501c201c4036806b0aaa24bc29490371e2e36cc81c885702e63ec281cc07106ae415281bc5b7122a24bc29480e501c215546a4865f206e40e4037806d1dee24541ab8984a07316dc48a892f0a5201bc07280e10aaa13a47fe5037a05a1974490502f8bc63e92816c59f29f535262db8d49124e24542af86531fc714a44974d498cb63522783c0f904363bf68d380789ab312f4038806f00d63ff483e8d59105e20cc3db87e5099615741e9849d08453ace2db89cf01ca03842aa899f004a006c43c815309d204fc7634d498b6e195c4f189cf01ca03842aa899f136601c40378d491ffa41f46ac882f1e0e1edca1888789ab3191434b859f0cba27626a4c5b70cae278c4e780e501c215544d9899f097a21141cc864500da01ac0308025003613a40b68d4908263c1c88c86971ab23bf43f04d5985ba15742b0847b020207bc06787990e561b5c10d81bb028205546ac92011d653c1e036806b105e3bf63db91351d7704c46cfc35703193526038806b1a92))) (q (ReplayFast.packedGroup 6 0x343e00880172369322e9ba830328a12bee2948a5194a2085c10a89f294a329441088ad295b32bec6458a5904222b6257dcd0f15f6083c5404d0f842e08544fe4cf385ca489486349df890e11ec2ae49d584c2093a4e7c6570cf12716249844287670dd43fc83b28a6f14dc06749bb8bc61ff24dac38b0761269e220850893470d5c1d8499b80be39aa4a4c45d269524fe3f0882f2666157247ec6b709c219da464c7e727b61dec28f9611073d22b63fa95f721e1227e44f930a913313b479f48718b3e166482b483f80c6486a41ec03b022e06f407c81a32dee01e2025c447009520ee19783392c75200e086806b0412491a3e1c47d07820fa2385c11703d6068a364c1fb2505149e084848908ba02c4011844289af05d40b98e6489a73e647c884d91db90f9e1ab94328787128c2b14323a2de1dea030c061122a0c8c4d983c310de16fc333880d0eae4124875893e87870f0c030886f064601b40358e6d09d25c021e1c06110de0c8c4d989150032056c037806d07860e341aa8873063226bc32492c687870d7c191c061122a21bc00c85b70abe0c8c96b8993027e0f0c1f3944711890f9e28f8217276625a21e1c67520090c8eb18801884b35654875413d86ea57ea08dc0fb00f50186030851f0abe13a4401811a82670dbca24411b90ae21e43e1885c80c300649d9801902360f9c40185b702b6149c0308217026501862db815b0032046c1f388030a4e0184099c935287a258a030c11b07ce01c40358025003621c408d883f07ce200c036806b1dbe3574030827106be19d47754061823601c40368ee309a6135c0358d5d1a2216dc0ad801907ce200c293883f0c86018441d91230efa1de4385822d02ee04f4099832300f61b5c8b5825504b203141f288c88647190c0368d11045a01ac6ae80711dc6038c03080bd017203ec07882551dba377c39a91cb0d863b641e183230d9120ee00c83750a57558427445278a4e14ac038806f00da01ac41d8907042e2404342883f1132343c76f8ee31aba20f426b84d3073e0e941ba837704da467c07d956106aa50ac49383192899226610b807100d6009400d887189b235ec0b881531d0920fe038806f00da3b6c26c8f82907b01c4035877b0efa1e043db880f0fca42a44938675122243c4b868566900701b403580250036054c6ab43e78032215c42e83e70f8658c443c47c3a15220343ab87b7236e21ac2b2c241210d0f9e2db80190236148443888570aca13a442e885727662184358956106ea0e7c3bd875721d6501c28a83e68acb4ecc43085b70a4221c410a88490a2a13a442e93b30d6255841ba886107cf2134b6190c110a1046e00c85b70abe046c43c885721524ecc406881710c221743ab87830aca46dc274806f00da42747fe8f211f7a206c902822f86ee0e7208dc06d0236427479081731f79046e2af84e88033056c2db807100de006408d90a9101642ac117892f0a523e942f185bd28a62482117c15b0032046c2db822f07ce277c297c5cd10e50f9e854880b215601c403785290d363e942f1852f06f616f44a6422f87ce006408d865f09d208bc07280e10aaa16dc0b68189229a14a4817806f00da01ac2948fa50f863bdc7c48d970c4a3a6a3e1c07100da167c6d98fb11e2e3ae4312c0f902ba00eca5c452f8a52192c89c807100de16f44cd452d8f160f5a117c5b7215220343db865f20aa42a440590ab00de01b441e411b8032245408d8131136a191c44c411b87ce006448a811b045e26d44b4930b102e1e0c41f85b700e201bc036806b00c205b44c99533026e050c312852f0a5a1f0c1cf90ad073a086416887912326463c36d80791ac24e046b347c3a1be25a2312c94926dd046e1f3811b003108be32f84e88237197c6cf84e880330f9c00c89b325ae00644d983e70236139c437411b80322454824801913660f9c2db90050cea0d644628969042e511a00cc5b70032249c49785290abd006608d801902da0f9c75985b70abe14a4117897b200a085c33a88d7288e04fc4d1422f86b2401208dc22f00330f9c2db806f00da200c00c81310312046c2af89e306960dd4312411b90060f9c2db84e7139d006640183e701ca03842aa85b7115a139c038806f00da01ac030955f13c6273c4228927133e00643e1835703da25e410c8979133e12f4327884511a623f434d9455105e20c441a87b70f8a1e0c1ce82f70236136c4acc47722fd23f64bc837b12a11f0e25e864f00e201bc036806b09ba599c6b68ef71e2e1f0c242859f01f21edc77a90f0803336047458f891f623ba401d8137003122b6401887780da01ac0c6483da8f61a6a401c8770b6d0f9e07280e10aaa16dc1f38803107921de43c89d50abd20f6036806b03265c044ea906490070f9c07280e10aaa16dc038806f00da200c340883d0c7e191c985880b215621dc294869b213a41f47fe8f211d8e0b6426a902d022a07e40b891a5045a4a1a43bc83d1006191c1f38915132621dc437813f11334f3c49f487780da01ac0c7483d90060f9c07280e10aaa01b4035883d13660d6c6ab886e907b16dc036806b0a52157c84e8f211d8e05c40c788788033135432785290d0215843f087df0f6e42ac11690f10d360ef400c92cc90070f9c036806b031e01b40358d5710f51fc62ee920c87cf0f9c4da813100da01ac012801b1346) (q (ReplayFast.packedGroup 6 0x5d0e1a18dccae7f043c6ea803d2dee164c36b916b2e7e37142d885ab1bba5d063038ddaae7f08a4169826904ad5cf60878dd52e7e03bc0858d3d1b825cf46e280d72e863744ba08264ae8737040858d3d02e607b40458063021e3754077881f09b23e646ec86d70db61e64b9582d71b9a4a446ee5741806603641fc573f88ea11dc6e98d491ba15cf60b982d324095cee2018dd6a7b3082435285d327b2155ab9cc79321c20582b9bc06b021603b2b9acdc72e670abc18757318ada375ab97c1bb03615cb60f782cf0f315cae04582d5232548c616682d31b9248c46e35729891e1a942b68554ae4f09a46e59725866e3712991d23326455c8e0378ddf00ee370c01b8233007e00d49198dceae435ab46e549db87d6276c2c9859b1bba3714a47802122d15c7e3098ddaa5874b0ca54571d8c163722b8dc03d2ded0b0611c823305825c661b682c4ae2f0ea46e542c1847208cc6b382c0ab334364acc48038906200c6ec57158c163772b89c3bd1b9d5c363058dd4ae17107c6eb56f98c263722b7bc0fd00f55afe3038ddcad5b0cdc6de56a1866e372ab4fc3311b95518e0459462ad3318246ed569384de09b46ed8d3d0c1610746ea56759bae062e0c58dcaacbf040c16d826d1fed200e23e84771ba6375404a88029faf16648ae8fd6a05b37542c982cd22ba4ea403982f30dde11dc23d84791ba237746ec80711b82044486c8dcd103636f4103902ca2bb000c007915ca05b0fd49d4826f0b2601c4816916b0dae3ec403d816d006e05acb23c1292d7559163098dd4ac574e646e356279b96060c6eb56118b3e0ef424283f0abf74ce482955f786e2028c0f3559babda26f4aeb4e759c2239d27d6cb5316723eb4abacb5906f62caa8d1c0f9234537866f08299052a37926f0cde1052e3bc2ab3cc7515ae05045f54aa79b2229b250fca1f2ace2a9c09f8a9eaacf04e409d8b7e943f287c4f38141142d557e28a96beaaab146c2344ebdaaaa3af42268dd4aaab11442238dd2aa3b05cc0b054fb877a276aa7bc4992b8616c401983f8a9ab04548bf536981164da2408c0f11021512e02a8154a64f01740aa4fd785b609c43774f8b940228240a089e49d4f12641fc4e9da7324e4c1624d8b802a0fa2135c26b1fae3fcc1348dae84d73a74138826b1b153a767e382771b252b964fc8ae5027e2aea74ad5552d3d384e10184fb0369360e7c5944b1b053646a8e959b157d2a365468d90967b12fc99384ee951b2cf410b821115192cf659e820f152d36465078a05042a27926a7cea71a9e356c1368e9c9b1f04ac0d84d4f9d2a09bc6a74d859b1e36447098d851b1e36447098d889b23363c13a827704d636426c2c26f1b090aae2f082aaa8cb085caab8560a50b0d6c1a54ebba50a1b9a22fc45f09f23aea8fac05d23e951461bd921aa277085489d544d87f61622a23c4a30acd50d60a09114a84712fc09d84cc9cf7385c73d53e58a3249929eec51f27654f2e04a808f07ba11aa9b4c2d522fd3a5613882791d294d0e89a864126853f1631c85b29e57177c9b44e7d86365912738d3cb1ce138367068f2b038239f273fc2d322f5384e138827904ee3f126a5c4c109e1350e34282152b89219e4338d4a9a83384c73f4d3f9a824f7469f82951a854f7614b82991b114f662aa85110a1d366e0df821c9b0f463c1f54d419a82361c14e8d9aa39719648e553d1806213149748d510a114e4621a853f0a114e061629375820e02c29b7d3990bad4d9624a927ea6a329fc2518a5ea69748b42da5239a4721f0a999d23900f94bee07e9200a5af2be40a08cc6a5ab126c2d952c795ce04fc55e529f82120414214528b87720e12943d6472d262a02941c65d06a9491e2f885d6a4371a14862520dacfa00d28f9c34d06a20814b59816aa0eb0e742f193dca04f409c83a51d18bc618528e5c5f10b65472602a80b6a37317c4a60519f8d0620028b7c6b125aa44428a6c5e329813f462f895849f97126c24985d49b3319642f885b49b1f3f2c6cc8d8e9f973f2c13682691fa13f2e7e582731fc13c9e0f981f71e4d44e62ad8220a20b018c07d82cb019d1d461cd82cf0ea143e6ac2929f2221398e2918e62a1bf192c29090f8a13b12f4327869b0a5246e2843c1c3008203cc04d85e128dd41f62888519036541561df843128460f5a824c04d2df140be87884bd22093cc63208643145938468178f311c2140de08f81230a1540be0e18e10a05b0b6412d4ffd8c6e5a627fbc48529a93f8e01f83bf089a4f947ecc0f100f53a160f781010df10e4635a83910d5539fe73f8dd09cf7375c73d81bf1d1139fe74281bf1ced39ce73981bf1cfd384670881bd1bf53cc60e08f309333266430e4ddf807a377a7d8c27900fd3e6601e80789f2336ac0b98f0c9f13099419c91409f0700e404d4f178232057a789c11903453bde0b6816a9dd30dbc0f14ee3a7220a4276cc4930a0a506a76ac4eb1d77124ca0d4eb383da05cc7834e9ba72243f2745c1ef1da9377e13980769ac700e403c4d51840606c226bc4d71ac635426d9c343066e0ec26d8c08b011237da3a0cdc91b861d046e34dad83da36b26cfc1ed1b3e36b68e891a49b3f05bc6e54d9786e25a126c0ca33145e14a451c4d7b8d6e16026b6c5cb0b15359e08591c89abb0494b564d59809e054a6a4c49107960fe2688d2ed07d6) (ReplayFast.packedGroup 6 0x457e8af807ea5c70814908cdc102e636f28c3c5d30b6945e60168dc504e202fc8b08dd909065cec6e85161805a37140f48207041236f46e694bd1b81359e6a48dd2939703fc6e045a983d2081410082091b7a4d54a3e8dd882bf08141008dc122c236f2016d6a1005a5c2c6ed815f1bba062e6eb841b2e9105862d5826482bf36f40c580e702be09940b085a70b521d4e7738d3c8a0737246eb841b2c89057e06a8021005a59d48b4402d9b8236f40168dd68097120c41d402d9a7a062c07c81730a0637740b082330472370c6e3803d00ee1b5c36f86fd0ea600b46e6804b296e272a016c1e9040200b49aa815e8a0734f40b980f903d245e42818003000a00f48bf8dc305a20b5c6e493731b8d140e0b9818b01f207a42818077001a4e52281cfd700c6062c0f480f9243e45c46df82dd040237320c5d7210a0634f4773818a8a07140cb85826102b216a66ed80371b92162420896448a070354073938f04ca370c01091692e16376c13a8dcb1b920d5c6b3418b81ce34f40c5938f1b865c9c6de8dcb0662140a0c5c18b1bb634f42c985a70b5616a46ee8dd1090a461c6de8dc101f23bd49088dcea5bb0c446e4521181c2036c1309727068205a49918dc2a30f062c6ed85a71bba16ac6e88485230e376410485038a0637028c3cdd109b2164c0f4921087db1c1c3cb883a8317372c19b833107d9058607382650b4e376cae18dd10b2607a406a8dd702c2062c8c38dd909065a846de84d924235ce441d5187840e08241f6cdbd009637020c5d169082a01442c641619bb6059c6de816109b237641048dc10316012a0b0c0e702ce36f4132859303d2058438390e10f2e1b740c58d3d00fa00241f649cb9bb6272c6e44fd79bae37040b98dbd1b965c948c38fd71bb605cc6de84071ba203e40f48063040a373416e81ff1b7e02248c9918f2422104cb8983eaa423167c2038dd09faf372c7eb8dd6a30f45e46eb4fd7a2f23f5c6e28ee72d5945e6242847b1ba245ce2018dd49faf09c416d81e91b8203e47eb4ee782e6370241dc4d907dd1d069058dc68a07012c6ed8d3d01f2373407485031b8609cc6e48dcb139637743a08dd10b5620ea4e5c0d501ce169c953831527325c623a0c1e905ba12143a084d91bb2080c6df9355011245fa3a0d2e31396022c379c0111b8e0fc42c993988a07012c6ed8d3d01f2039ca10938f1ba2164c2d38ddd090a3bd4281404b9a7a03e46e681e901c2036c7738ddd0e82012c13b8dc31b9608cc9c9975906720cbc2c98dd10c7a1bcc6ec82031b7e4d5490193970e0e43846e787970dba4c8c03c84c7001220641f58dd508fa4d5a025cee71bba34f407c81e922e6370c01e921f00ee36fc36b86d904061bf43c48dd92a3a469426c80151ba2375c2d883fd1a92100c6e78dd3009637528b9cee71bba34f407c8dcd2eb23744379807f1bb21b5c10186fd22c3480c6df47419dce377469e80f91b9a07a407480e71b920b3c1cd82790eea461c34983b90ea64b749088293217217fc6e385b106c637443a08dbf0de6080c6ec4ee79dce5d1a6efcddf1b853b9e69e80f922f236fc1018dd9090e45cc0f480e101b6018c8b082771b86372c1198339065e18f409693231b9e48049cb8ee70dad45866e68dd901f207a48c383b922c11dd607c839b04f21dd41c2575981ce16c49c746f381f207a406a80e709b2120c37982cf05aa37246e3973d855e0c428bcd1731a7a5cf46e8848522f15cf608c91731a7a45e423d8dd503d234f49cb959987f6373a8bcc119011207a48bc51739a7a02f416b82dd05a2371c6e68dc9040a08046e08dbd1b7e05cc9b98dc3007a09dc90f402d8472371c1198dc3005a009cb9e85b122e656646e8573d8472371c1198dc3006600b40138ea71ba213646ec8dd721b20824b9e972902215afe2d88ea6a5ab4ea44ed9255ad3e37324edc2cf05ba37246ee810f091e48b2360c2710b361b02041c4931bb100de6de8dc12e86042c17093a904ca164c32e803722d205b4041819129e2106c2048dcf1baa37441de847707d61e4c870916d02c236fc26c8dd904064b54b9b40378cba36f46e0974302160b8401b80531b960cc46e6974b24aa373c6ed8dd51b820404032810b2d7e10246e88477077a276c3c7918f0f125cac1eb8dc7285a3af2b5fcdd51bb610842d896be8477042c92a40fd88ee0b8407e823b2eb200f401f8dc30a07161c6e7423b80d21b5c36d878d07d6164c9cc82651b8e00bc11d8343069218f46e6972b03d207f40fa8dd90a0636fabacc0fd08ee01a4b7b807902da35746df80892eae164c2d383eb1bba463c1a18dcd05ba07d48c95757a7265c9c6e15755868218f4919812909915d4e23a83bf08615d462e98dc6ae9f0f041f5574d801a4692ba5c41b1bad5d263038dd4ae8f18246e4574581d6039c34986951bb25cc42aa500385c237241779714802707e4032800f2326468439b801304b9003e006800f2005505e12e8703282d5d0e0f69744ae7f5d0c6de51738b4e376c06c80d501ae03448b98d3d021a5cdc8d5d6f91ba945ce2d38ddb01de00f413b807b0dae46ac8b989e11b9145ce0878dd522e611dc23d8dd10b6237728b9cdc1021e375407786fd0f1a164c045973f1ba2206400a917301920b546e683431b7a05cc8d256b1824e5ac28b9c06322e61e64ba2cdbd03de))))) (q (q (q (ReplayFast.packedGroup 6 0x59146de8065068e00c4ba682e105c60b7c6e28dcd1b8e07e4045927923263f5cb9d8dd48e071c0ca07574dac8a36f41a38113004a00ac01680ed2e6e03bc69e8dc102e607b48d2917f21c2000c36e8078ae7f1dd46ee85b104c949e639b9279281d49a696d8dda8e2b1c541dc87470e221cdc115828504aa0bf493457399ba6164c6a450a188e6126424d84951ba237646e984ed21415c9e016826f04e23724b9b8d3cae4b1a8431e56bf804a00ac01680ef1fae03b42478dd4ac8b35e46e543ed9baa043c0868dc11b9234f40b98fb0868f59146ee96bf1ba20d1c0668113005a0c84b9285930be217ccb7a8129098e36f42ab8dd907da1b22b92c34705925c4e0178264ac8b0b74b228dccad7f0d1c92a834700620b74b5f8ddcac8b5a7c1a34d9fa1c636f2478c3fd1bad0d1e6e282cd1b9200b401582c9068e5cdc69e82d91b9a00946e080ed246237541698dc705b6377406680bd006200bc87e830b25f20c84352962b0be237640948ea71b7a23c46e84347804a37149188dd5059a372416c8dcd05b6377405e82c9022600b424d8dd92c8a0e5c1908dc107320ea42ad96b3068e367c6de56758f3e10cab22c2db0bee3772918c2db1bba00b42479230ac571a8c31e54b983fa0ccc6e65471898e5aeaa0bc0331d4e47ae8f58ddca6ab07ec0fe973ea3d752f4ba04ddf85b613642cf94168eeb11ec24284811baa37446e9809510411dc63498dc103da03bc0688dc905de00b403981730222372c1988dcd13b60e6c3ba83851bb61dc42d386db271e377a01bc17303da044c00293552e5e47aa00ac1f90db601947eb972b1b8e1b5c3c68159001a00543cc82d9059e37146e480371a7a4e642c985b11032374201bc2392732169c01b52e383f201947eb8173259a4b8c36b86db0f1a1bf48d2800d002a46cc6ee94f71ba211dc40c972b0b2658aa971cfd700f14b360fc80651fae000c0048005007a46946e187070e024e4c3cb8593103237442d88ddd236711ec16e91929d0b37346c3c1ef1b81046e136811a81fb373c6e883bd08ee01a404a8fd7005a124c8d98ddd1b8203f4035810b2e6e48b48be82e31b8a371c6e6859f03de361cb9540fd812a46cc6ee8dc11ba2373c24e8d3d084a03f42c9859f26de371207ec3bd08ee01a47eb8ef507d605b40b987971b9636f407e8d5d1b8a0ccc6df82db1b9a022474251b39ba2373c6e0802d09260b94b9b8d3d08ee3f5c8d985931dea05b40b98dbd00da47ec00f80312c8d46ce01f83bd08ee01a47eb85d32522371c6e6808b03de0b5441f91930de21b6c900816d02e636f4bab91fb1b8a044ca384d79864204a46bc51618b4a35228afc3571b9533e617291b285af0b5c67bc1f11b810b5e7eb848500d20b5c04580cf0f321be487086d70f2e33dc67c859f1b8a4e4c6e1803d00f65d5c6de84d91b161b2267cc08b05ae121467b80691fae1bdc8ab86f90f2e1b1c41d8dbd2eae20a46e24cf780d23f5c37c87970f321b5c0168593103220ec0048dbd00f205b40b583210deb04a48c0428785ae0a1a2d4c5930b523714170831506221bbe1b68e9c8b535c2c69e859308ee3f5c034802d0b3e377424d82e5218e4a443498dcd0b5245f40768dc7012208ac37a8dbe8b530b640368dbd03f251046e0839902e60e143b891ff0e025d3406743ef8c1237720afd157281d00b62d48dd51fae0fbc6e8802d1b8a057c23c8dd9040e080c6de8dbf1b821bbc69e916102e6480c13890e11bb61b748af415f82be34f4377c3ef1ace37420afcdc10b5237547eb815f0112000c0068dbf03fe08046de8dcd02e652e4966415f9b8216a46ea8fd702be00b46e281e919ee33e4b228ddb04e245843778dd905b20b342ad8dcd25c601fc36e872b04461834862564587de54766e894bd880e375a8afd20107fe373a7ebc1011b81057e1f78dd102be34f46b3c4091bad057e0af8d668a5b14b48c9415f805a371416c82531b9a4b8c8af815e9acf164c6eb83ef1ba200b46e281e9080e0ff46ed8dcf04e200fc41f808d1acd0fbe2d48dd5005a371403381e901d2039c23b83ef1b7a08140ff82071b9a36fc6ec8dc105b202242ad81012326033c3cc918f23fe1eaca5e8d3d0952375c7eb8ddd2a3a164c2cd85ff1bb61a4c2098dcf1d7a1d062e98740aa3b50ac1f58271077a376c2098dce9faf16a46ea94bd1a7a00b46e2806707de36f46e0810108ee07fc6df808903d208146e682d923261b6c8c78fd70b3e01e400483eaa97b16a46ea847707de36f40ff8dbf011207a40168dc500ce370408082051b9a0b64a5bd19324e7463c9398dd687df16a46ea8477005a371403381e91bae370408083ef09b2376410482031b9a36fc9aa82d90112464c8bf918f02e651f669e9273883e10546ed92731b9d0fbe2d48dd51b82040423b802d1b8a019c0f494b71b9a08046df808928fa52f48c9918f07dd52f6a3e85a91baa3704a5b8dcd041237642ad84770202207c69e8dd7005a371416d82d31bba371c20a83ef1b9e463c3d784a90ba63af2a3ec5a91baa370423b8101103e34f46eb802d28fa3712a5bc5a91baa370423b8101103e34f46eb802d1b8a0b64009947d8b364e5e20f8dda8b5316a4ba58d3c8b5316a49abcddb0832375a2d4c5a922f303e46e045a9a2f200b46e2827103d25cec6e8859b1a220b646e692e30b52) (ReplayFast.packedGroup 6 0x1d41a28dd92c8a36f408980bb02c61bfc3cd86f280eb0e146e283451bb247ac6e8802d1bae01d47eb89cb07e237546e480eb0ada0b9416f854f1bba371c2cf940f225e1bca03ad6451b7a5d5c8f58dd12c8a36f46eb83851b8a01941a381130e06377438a91930de245fc8c786db0e6e09742cd83e51bb601d4128d75b0e6901d61c28dc523d63744b228dbd00ca044c12886c300ea51f212ed6451b7a0d1c03291930e6e463c1c28dc523d609746e84735883e34f2381c703070a37148f58dd12c8a36f403283470b3e3f2c8f58dd1070a37142cf85e3068a376407e8dbf004a00ac016808d0f4a374c249850501da54fc3a14703870a37141a28dd901fa36fc8f58dd1005a03ac381808b011a371c6e982eb0a0a37742ab859f2a7e1e92381c7031b92035c1c28dc52c8a36f403283470226007c8c9917f0e6e05b439a8ddd05d6371c8a7826d22d234f239ad1eb1ba20d1c2cf969304b51c0e1c28dc523d63744b228dbd00ca0d1c17282df1bba371c2cf808b0d934544a074385868a376436482e71b8e022c1a382e11b92272cb228dbd00ca0bb46e681f90df21e7c37986f7077203ac0168dc1073607e42ab869307091bce07e8dbf23d63744275850529b2374a364c0fd1b7e04b4018801f004a00ac01796bb04c90fc6012802b005a03bc7eb80ed091a37521a2c3f11b8a1b2407e8dbf025a04ac1a2863c8d930fc46e2802f0d92272c6e482e10fb6164c13246c99b9a1b248f58dd1022659146de81fb09b203f46df812b068e468438a8ddd069e196c34a89b68d9347ac6e881132c8a36f436487070f2e1c041f88dc503f6136403283470e064684b9586f28e0703f46df812d139637241708f890b261f6a1f8c3f11b9247ac6e887351bba167c38196451b7a07ec26c834702261f6c00791a08e0747ac6e896451b7a044c16f8dc70e061b2239ac3f11b9259146de81fb23d6374426c834702260b94b5f871523410fc6b228dbd03f647ac6e88065068e272c1f88d3d0e6a377438a94b68e6b272cb228dbd03f647ac6e884d9068e167cb4981a687e3272cb228dbd03f647ac6e884d9068e09b40d3859f1bba0fc438ac08b011a371c2e98dd287e359146de834703f647ac9078dd0834f4bb468783f081fb1dcc6e687351b92069c07e8dc52c8a47ac6e88dbd0e2a022407e8dc52c8a36f40f987351b92272c4018593068e45ec136826f1bae4e5c69e47738e6a1dcc6e447358e6a3774b228dbd03e602248f58dd1068e044c012802b005a0b94b5f8ddf01da5cdc0878d3d1b8237540b989589bbf1cd46ee96451b7a07cc04491eb1ba201941a38473092a126c37c8dd31bb21e5c1e084d907d1200e6e481a701fa37148f58dd12c8a36f43b98dcd1bbe1c5640187149bbf37243b98dcd13961cd46ee96451b7a07cc04491eb1ba20d1c08991a109b220b69488dd88ee7069c4e587351bba03f46e296451b7a07cc04491eb1ba201941a38025005600b46ef86f10dee20b43b9879b077213646e38dd9214203b42e98dd3078210cc27587430d260e141cd8dc09bbf47ac6e896451b7a0094015802d08e611dc0768dd5021a1c5669e881b1b81069e4e587351bba03f46e296451b7a07cc8f58dd1068e044c01680eb05e20bac6e68dc706c61c543b981a7090613ac6ec85f90aad1cd639a8dc9139649e239ad00301d647ac6e880fd1b8a59146de81f3022600b416f82e31b8e373411583631bbe20a493c8dd91bae1cd47eb870f1baa52340d35471a442374a93cd1eb1ba21214b228dbd03e60d1c04480650df21e5c37b915701fa37142cf825ca00747ac6e8848501fa37142cf96451b7a07cc0448065068e1f6c7e5c6f70df2455c3cb825d84ba005c1f547dba3d63744b228dbd02260094015802d01de3f5c0768dd5091a12246ec90e31ba503f601780fd0fb6272ca4e8dc88fb706643ed8fcb05ce0bb41708dc71b9a1dcc6e44fcb81fa5c4a3edd1eb1ba259146de8025005600b42398485090611dc6ee8dd91baa0bbc92480ed064204340978d3d098e1dc43a140fdad3e03f23a0c6a50e8503f607e85ef9fae3754ba583eda2f234f207ec5931b9a0fb46ed85a723d637446ee84852c8a36f40f9808900ca0d1c0898025005600b437b86f923420ee43cb84d91bb2375c3a085ef1b92492420f8dd51a7a48846e9841301f917beb228dbd0b260fb46ed85a71bba01948f58dd1090a07cc1a380890dee044c8d08dd709b237643ed8fcb0bde00b4349860b0aaa15b46ea4773ac8a36f4044806506c61dcc6e0474185ce400c6e38dd52e8a482a1f6cdcd033247ac6e896451b7a0094015802d0b7e49e417796bf0e8211cc23b80ed1baa0fb40868dc10dae491469e4741ac8a47ac0cc85bf24f20bbcb5f85931b7a07cc0448dd100ca0d1c0898031003e0094015802d0dee1be406783b90f2e43843648dd909360fac1e08dd30e821a4ca388556a4f35bec2d95269891637521f7c5b107dd47ae934848b093247ac6ea5269ae9a438436e8d671a7a5d746e292791b92375c1fe840724d2373a93cc02f005a49e4170973eaebb359c69e974d21c21b743829157068e046cbae8dc9017e49e2baec3472eb609c4a5ed4bd1bb55d6ebac807a823709b408d9759800e0952ba6d6451b7a5d34babc1ed1b815d36b228dbd022646946b38752ae7709c48ae917aa4f3)) (q (ReplayFast.packedGroup 6 0x374c8c7808d26f60b5eb8b8dcc8107062c69e82db0b5209a46e18dcb055e0ea46e38e8505ae462c04140df831634f46e080f908e603ac07280df00c6004c0169249091248c46ec8dd303e202348c9918f104e36f48af816a8b53062c69e8fd71fed140e0c58d3d26ae1254a388dd4834f48a434782771bb63a742d38345034e37521a2c18b1a7a0d146e043f181d60c541d68dca87db127475e83bf2dee0b06a4b86d683070b046e2818324820fb20c1c2c11b8a060c95383ed9bba167c6e882772979060e13b8ddb2a3a09dc1608dc526ae37546ed85a91bb2375423b83e31fae0a4c13b8ddb031634f4009802d0492370c2c382af1b9e108c6e383bd01165c5c6e6937b231e372c0c183e8875f12542ec424984d2089c01e96f704921cc436f42c18b260b849c993990582375495a971906210b062c982771bb64e646e3802d058237741709405075e37440c58d3d05ae16a46ec42c185c24a9c377831484ef062c69e93a904ee164c36082c11b8a0fc49c985ef1b8600f41d78dd10b2e377403d849509361b5c6e98dd90f1a1f0c6e584d92d590ebe170818b1a7a0e1493442c184ee4ea401685990b3637746e882e524dd09de0c58d3d04ee01bc6e28271119a09dc2df887284ef4ea40c58d3d002600b4160827104ee1b046e28dc31b9648b4119833908e60cbc8bc93231b9e0fdc6e88ef5075e3702160c2c11bba062c69e802d0a060fb46e245038e060b046ee93a90b7e00b491684730a0637447e287711baa122424692d51ba637640c58d3d011a4d548bc86c68ee3062c69e93a900263f5c3b88dc3046619749918dcf0de600fc3cb86e12ded140e17093a9005a140a381d3a9031634f401687031b8a0fc417093931b8617bc3b88dd110420e146ea4773a28209923b8c18b1a7a00f423992e500f6374c36b84930f1a376441d97208e070b046ee818b1a7a00b41f6c2db0e0645f46e383ed231a45ac36b87711ba21214a154771831634f403d803f11e2373a381c2db2752062c69e802d01d611cc2f7942b1ba2140e410974885834ea40c58d3d005a02fc1728dd501da3f5c2398499092a37446e992210f2a455c28186c125ca00f46e1939305823712360c18b1a7a09c413b8dc52726370a281c02d275202fc6ea818b1a7a12546e984991ba248843cb86e10f2a455c24d8dd908e63f5c1608dc50b5e140cb50921100f1140e0c58d3d0026001401f803d1b9e370c11993230682367a160c18b0d8234f20c5c2c10b261dcc281818b1b91140e381970b2e3d0b06b858ddb0ee2359c6e8970b1bb60b046e2859b0316140a381d74b1ba9062e6b38dd1031637749d48dc100d600b405f82e50e060c546ea80ed1ba60e647eb847709360f046ec83eb03e2156c3c9918f0e561ebc11184a902da4dac029c05322d10b060c58ddd2e16376c9d4806b005a0bbca47877301da123c6ea82c10c264b723b9d70b1bb61dc6085810d23551cf6028916683175c2c0c58dda8e6b37246e1871585be5cf2382c2d123250a1e1888293050d020e0418dd28e07125417297368de711dc93842519ba2371416680691fae11cc3058ddd092a126c6e98dd9011a33dc68886f70f32166c8ab86d71bb609446eb445b9bba12546e9849b1bb202340348fd708e608cc11c8dc31b8e0b2c9aa86f70e8e27821c2c38509323774ba08161a82e05821c2c385005a50121fcc02d092e0fe4170838528090fe624b8dc907f200cca47971487e300b41c2922c806f0ebcba18dc91396004c016969f1b9a0e6c1f88dcb066e0ce41978dbd2e4600dc9ca43f19b9a371c0488dbf06c622e21d7c1732e410e166e0810f068f37541a2cdcb066e0cc46de92e31b99046e16686db0e6e046a12ec49d04da0b344e580630b2645743cc902d08f6376c2d28ddc834f12242ea418389b236f40c1816a82c70bbc2d3940482bf373c2068dd681fb07c49bf40bf821e33e203acdc11a7a05cc07e80751b9201c46e8847d1ba602fc066806f1b8a372c0698473240a370ca3b83af0aa2116c25c40fda75200b407e82e5249101d6037807481fb370469e8dc901fa11cc01680ed103637143b8973108e600b42aa40fd85de01d640d8dc4802747ac6e880fd1b7e04ac0968013090a120c23e84771bba37646e98dd50c7a1a84b9894a4802703f46df96451b7a0d1c0898025005600b41a28dd900ea004c0af8ddd0e2a126c07681631baa494c0868dc11b9234f40b9948882c73704009815f1bba1c541a28dd907e201d41c28dc523d63744b228dbd00ca0d1c0f6881f232649cc69e415f868a376400983f100ea03f46df91eb1ba259146de83470226007c012802b005a057c6e492531baa37040f6881f1a7a5cdc085849322d2374c0b6808d0f21057e8f58dd1070a37142cf83451bb2004c1f880752c8a36f41a396932eae069a009c075070a37148f58dd12c8a36f41a3825d02be1bcc6ee859f0026373417182e91b92371cb49860b231a375439e8797270658446e984591b9d057e03a83851b8a47ac6e896451b7a044c05d89cb1b920b9416f81631bba371c382859f02bd1bce03a96451b7a0d1c08982f105d637346e381f92475097603a83451bb203f46df96451b7a0d1c08985051ba6023412e86f31bba0bc46e681f923411bce07e8dbf068a37642828dd309d601d41c28dc523d637442cf922e84bb) (q (ReplayFast.packedGroup 6 0x34f46e081ed0e75020e0b08dbd000e03bc06c80d701a2062c69e80632e4e09a46ed8dc31b8205cc0f680df0f321b5c041800522fd037e0b08dbd1b8207b40c58d3d02e6037a041c00701de062c03c8d3c801b37340418dc502be003400181611b7a07e400380ef031634f46e08173272a01e20afc1611b7a07e400380ef01ae062c69e80630f32464c36b8725231e1c040c1834502be37246e7825125b609cc6ed8dc328424e3c6e885930de5060e0b08dbd03f2001c0c58d3d002600b46ea810f1b823724901839b1b7e5cbc8d1415f82c236f40fc818b1a7a001c07780d301a2004c1a28dc91b960cbc19c811b1b8600f4139883e823708cc991408382c236f46e681f9000e03bc0c58d3d00c6020c842920504e2370c6ed80df0f3245fc36b800500f1037e00381611b7a03bc0c58d3d001a46942c390e11b9e1b74900408382c236f40c58752800f057c6e8811b000e125c67b8dd8800f046c1138dd502be37440388083000e36f40fc81f303f637346df8dd901224364b8a4007844e37540c1815f1ba2020c06f8dc5059a062c69e826d002600b40b5816d04ba1b5c8b5825504b6001c2c98d49078a374c1f68dce84bb062c69e808301be371413689cb00fd046e0c1815f1ba2020c06f8dc5059a062c69e826d1396046c6e7803f107e45740469738823709746e380930306057c6e880710106037c6e282cd031634f413689cb00c600b408d9193011a374c24880ed05d6377413b859322b909de0af8dd101be37141ff87a50b32376a12ec1830106037c6e282cd031634f44e580630116464c08dc18b1a7a020c06f811b1b89094601f96f6844f060c0af8dd100e2020c06f8dc5059a062c69e89cb00c600b4245822726ae4ea407682eb1b8e022c12891930db64b6cacc4251844e057c6e88071091600b49d480ed05e23a12113cddd02be374404184052d31060e6eb815f1ba20ff46e79173031634f401f80cb02be374404180df1b8a09b423a96f71ba61b5c12e8d4882c3004c016818282bf004c01681610196057c0c1d62702d505860b08dd5031634f404189cb01be3714166826d2856166c9ab415f82c2375404180df1b8a0b340c58d3d04da272c6de815f0b26060c6ee942b090601d603a8dd88307062c69e808301be3714166826d13963fda0afc08301be3714166818b1a7a09b44e5815f1bba167c24287a522f5057e0b08dd50106037c6e282cd031634f413693570b3646a46e985d31b8e46348b586d725b6057a0b0c3e30106037c6e282cd031634f413689cb005a597c12884771bba50ac2c981611b8e024c17580ed00da36f40c1883900c6464c41f87372eb1060e0fc82271b99058606f8dc5031634f4041826d059a11dc4e5942b0b26597c6ee83e304a208ac0b08dcd05e2060c1138dbd2496024404a8dbf1ba60f0408d87450f3a0a240ce8432844f07ec41641a789f606ca0c1c0df1b8a08ac0458477031634f404182cd04da272c031915882c3037c6e2822b011611dc0c58d3d01060b3413689cb00c645640c58d3d0106037c6e282cd04da272c009802d03f236f412a916b0dae3bdc03f40df8106037c1778ddd2e1a037c041818b1a7a069c1738dc701160bb46e682ef1bba0b244e5818b1a7a18246ed8405081e37446e78485007e361c41f40df80de00b406f8dd52306374c0c181611ba1069e13c93568307037c6ea806f005a122c0c1416181be3754037802d02c237642468183a75203b20b1c4450861058606f8dd500de4d5c041818b1a7a00b49d480ed091e37742cb82d119ee46a206fc08305e6037cb7c8dda81bf020c06f85a72e29037e06f8dd101060bcc016971d04ca116ca0240df8b560582041c18b1a7a372413b8ddb0106037c6ea81631b8a0b842d5838482c7037c6ea8dc9010601c401681a702c611ec23a8ddd1ba60b9404a80ec82c7089c0b18dc705a6022c0c58d3d01be37547eb8dc90306018c36442279b9637249508e84834f058c6e3822b05a6062c69e8dcb01be37547eb8dc90106018c0758473092e12646ec8ddd034e52e40fd8dbc834f022c37b8747050d058e0c58d3d02c609a439a416381be37547eb8dc9010601c40c1802d1b96069c8be816308e6125c24884991b8637646e98ddd044e0234a1282db22ae0fc48da41a79b96037c6ea8fd71b92020c038818304ee376c0c58d3d00c600b46e3808b05a6463439b915705ae069c0768473092e1bdc6ec83f1a97250546de41a7812a069c46842d79b8e022c7eb818b1a7a018c17282e31bba373474291b2834f16942ed41638e2a372206fcdc904ee376c202808384ee4d5c0418dd1030600b46ea80df1ba6058c6e3809322fa48b46e283f100da36f40c58d3d2eae462c16c82d682c737440c1818b1a7a375406f8dd324421e548ab8163281e37120b1c28301be020c13b8ddb005a058c2ed40df9ba2375423b818b1a7a3f5c0418063005a02549168dc5034e0fc46e3831524820b8c6ee8dcd1d0a037a1f8c02d288245f20d3c083005a02549168dc51ba2060c0d38ddd2ea211dc0c58d3d1fae018c6e583a91b9a3a14b958737281d069e23b818b1a7a3f5c03182db0b5209a46e18dcb075237046e681ef0e2a371c06fd72b0e6e20a2041cdd101d60fc418a922908e6060c13b818b1a7a069c6e28dc101f2037c6ea80831bba126c24a85031bb2) (ReplayFast.packedGroup 6 0x17d42ea512dadd6582a88cc4052899440e0cd9102a20b1774a1a5103aca643aa87acbdd159e050462343ed87da29940a08a30a16b47e47eccfd9144d4286a1d93baa117422c963813b02723012845ca6b13f6050451b508586f61a0440e9199233a18a4b6c504f8bca1b027ddc2152d893bae74689711dd53e767ce8f950c123eea7cec6130c0e3e72816c6410c862f82801c6410c862c626b8c3212c15206e7a18f2f1e7a3b3c40d8d709fef19dc1af41c7a206071a7eccfd9158a04fc4f54fd9828204e451f4fd78b1e0ffc2c542d985b20b547ed4fcb837a5b12560d57d15813f169da83289f63422c8478e5d1b6e11244084d9b83d6366a7c8c5df2c0d2b9628b8ae48ea707ac3a94f8984125ca27c1c64f2b2d10e621c93d09eff022c8824f7d81f63ec27bdc36f2a2106860fa81a09e2f09b49be4d4788fa351a77cc4472ea52d6e35d8b5a9def12dc2bf45ab86b616aa777c47725393bb628893909ac703c46b14ee780723f624a4c48912911c2e0de870a936b0d5c4da4ec18d2659ba6edc65f1bb517ee35985fa9b63021c6d841b983fe06e275ed6cf209d3a7619096b29d0b190c9814de18bbe4eaa6efc6412ae137762ef961e9bb7191ca584dd98a2e49326ebc5152d4537562ea85d90932533a6e9c63f0c86305a1c2c5050709374602d912c9b3703cc6cd4dcf83e63c5a6e6c2971f05074e1009358834f080c08f81d3034d372e28b84b107ba11a26e4d0f5227d112e25f88232b421f4422584ee9b8f1574277849d085a5552647c649191d371617d85e90c2d370e10a94829b8314a4a2a4dbf83aa51d26dec7290e0205726cfd3930b150f1621583c50851361e2e793e68e7b0dbc39e46c18bba1b026bac64f06f6475ca27911892ef53140b543478d7614641b78977068d35ce9f186609acf145c9324d3d8336586a688d3670cc1343e098964c99f35ba416343f18c820fc267bc3d327bd2d6e28c857a95cb138ca934a698c0a0e724edc5df1001272e2e795c69313177caf848f1828213420e3c141038d15262a480ed0a960e422a4c5490bee5512468c5f10ba922e62ec85d510e70bac2ff483f811646b23a3c7471bc2378a41ec0d901ae5bd42ff483b86360ca241cd68f0b1920b61a7835105da1dca414cf811de605cc6c948279fb60d8c7f24821860648d240fc6412639200e321964a8fb74f24985479f8c8654ba364c0690d911e5610385548aa70dec34d40df8d4a154c06f836f09364bc41284791897a192c48e40df85e2082406f477588ee207a3b8c1ed0439154e28a85190aa51d4e0ba883c8e9b04e409f8ad0844f08e42c793f700ae0adc11345fb8cb215142fd86a6836f06c40db82030a111d1e04b8de11dde0a7477c474595ca1d1409d814114691d16534813918051cf61ab83b48e770abc39e444b888e112c90c473788fe4d7a39ac0e927111cc60f1805503c11c5e08f81b28e0b015405847038a462622377c5d9058a1254a0e46df80660a4417594a28d971b2c36f8d7704d23dfa36fc27304ce35d2365cf7d1ae609b47bd46c9a9f6121436546c78d0a56da360c4a30c2917be2ee8d6a8bb7190c86245ab89ce16a632b867c84fb171c9e091db04f9169e107813905410fe63258cd107df56cc1f7864b0c52191435986a906ea0e346248c7907f20c0c1ce877b0ec60d94281c2830bad13ee107923688b70dc40f043ef87de56ca219c64b0c92334a1fcc64b16b50fc609d931c87df192c32485f119a5008e018802302990fb61d78ae102722ffa1d7c13b027e2ada1d4c4b1219d0e161019642868f1aec1b783b4868b01bc08d42e785a6518a16bcf911f450b360a082b1a8761342144c5e1013242d2143c74d064909de2f185d684bb1d7c12dc5df0d1109560a489b084a308242aa4239887a1762113c0af021243ea0fdc47903fa1e620c5c0ff0e09060e76981bf1bcd05861b783b682bf11e407b844909da068c38b87130f3e1ba421780090139020e34596de80eb0404958403780b239aa00ac3af0bfd004e26c8ec0801b11843174007806e004c6e29255000e043c6ea80131b8a01d40b08dbd031634f46e08173001a033406480ef05ba4b346ee80770dae0054776403da6ee43f48a1802d8a2a57da009cdcb02c236f40c58d3d1b8205cc00380ef0106370c01e800d05b237341668dc907520b4c6e38075002600b418782b1243e36fc9bb94272285020e00682d91b9a0b346e483a905a65cd203ac00d031634f403a8dc5059a0b6416982691b9237346e38dc31b960ea4b9940759b82003400380d1031634f4016969f1b9a0b3c4ed83471b9100de6e4800d059e3734166969f1b89003600680751ba2032c0b08dbd000e03bc06c80d701a2062c69e80371b8a020c23d84751bba374c1e58dc102e61cecb9392891bb5020e0b08dbd000e062c69e8dd5021e370440d8dc8806f01d46e88007031634f40418dc302be37540878dc11b9209cc01b8239080a376c0c195c31bb9060e003815f1baa043cba3415f80ea37440c58d3d08f211ec6ec8ddd0b620fe2041c00701ae01d46e894211bb608cc132808307de372203ac1611b7a062c23b84850906375403a8ddc8107001c06b802d021e1dd46ea8ddd08ee16c46e8400d81063714b4f800c810705846de818b1a7a3b9c04140df8d4a0e5a041c08302c236f400380ef0316)))) (q (q (ReplayFast.packedGroup 6 0xc849f740cd8466105c01580cd0822523ca4e8415030a4592197c5570d661aa20c2c4150229033620b8401046601440358263295e0f641ee832f049e0334081c2b70bb103360818415082212942ba8185019915d611993a907b21974081841523560642252c051046601ac20a841700564ea404081030cba1004a5783d927de5aac12782930226098c1ee832f0b56164c0b6823b2346184c30691ab241a53c439d83311d1617c4a0f951501da082c2a68559094a39ec56f94db15b91296252849f1cf616bc8d285751cc916be38387010f2e1ca4819821d2e9e3e4a2bacedd1bca010496740cd8662033475f43438c263b443098f031cca3b746f28eff037a057a08ac6130c0e411a081d3a9046601ac0b293ee819b033420a84111f6903360288115066e02040b6841508223a2c8378f1d1eda06f40668e57020640fc1cd80ff068336f410d40cd837a08cc0798041019a3aec04d839b0526493c81f4337822a4ea420a841100a243b48b4926701de0cdc19c8f1d06823a2c7da815d02de4e7c3808729043641bc1cd903e86831054208833120bd0ce632e806b06821bd408d433788223afa08ad3a900a208cc03583d927de04b408a916901ae5aec9c74115846601ac9d493ef025604b408a841503220ce431e41e9961e0c045a04115a75208cc03583368057104408a802b03d23c7a19bc12527dd07a6208833720c5040e15d924e819b06f40209261253500ae79482ef0466523c2c985af13363d9420080cd022a392c23b805100d60f641ee802b012635c4906823b2eaa39bc78d8f051dae5d3c081878f0dca07a46f782b7209107a602081c126c100ae1ec82331e52523c2c9899b1eca100406681151c9611dc0f48091011e00ac7378f1b1e0a3bec76b8def2e9e040c0208297038215d43c7402b805608cca47859306860cdc1a096f5099213ac8088f151f3640f4815810105aa390a78ac10305964174721c08f010a024423b80692e9e1e3c8c7879b2326351c2248e4303ea38220f4c3d91e5208cca47899b1eca100408a8e4b00a201ac6b893ef2c8e0f64a47859305de11dc0348f1b1e0a3bec906823b011a5d3c08182cb1dae463c8c981e91e4e07d424d85570d4a3c52794c99b022a0144119806b202a099406e80d722d24fbc0b28f050c163ca27b2cf19202a4dba78cc3c700a201ac1198e6b012a5aac1ee92049337033439dc23321da1cec170806b295a0d5ca78816513361762725cf19066e415a08ac115244d0cbe04a8495088635c4906423b87b202449f7812d2d75045606684150802392c08a9399202a3b240ae87070f2e41fc2c985d31ec9045620a8159019a3ddc08a90ed0476064208ad1af080210547258f77271e19742c9810103da0564066805100d641cc8b4816d03220cc4764811502ba1c1c3cb832f1eca404c836907708ea4da27b2c4771ec941ce149810501020b0c346836d0cee0d7c71c92e11d59405620094ae9eef100420a8e4b020207b4066805100d6035c17691691d9205b41978115211a41fc80a907308fa4da2725c411082a4242197c2331cd60c841ee91f9240a175a066c415019a00ac018812300d6419c19c9140819b01ac119899b065e1054200841100a248a48b4816d27de024406e938f0b26033483c908908fa3dda066c0cd010a0244028916902da49f41979227082a1004080917f20ad033606e938f0b26023c048805122d205b41979227082a100420880cd1eee41e47258293235d3dde7b2879321c245b47bb4f65ae9e4232725c0bd1c9641dc7b28449037e490c050517f83da11dc8bf81191eed48a6119806b01a24fba1a4c12323010cbe035832f0fe604741a0834901a2046a197c06b1e2249f419c832f01a24616b3e811a82f305e408e9184a44f10547df5141a282162a90fc5dd094618642f195852423147ca66520f8ba2233a820d12f117140c6359857a9e6752cc993858e9e5b1a043428c609dc31a146474edba08213648184ecd9d9a07ac0f98eda9d9b3cb47664ecb851a175a745ce8b03e607b40fc8f329d173a2c0f581f51dc13a2e7458ecaa41b01bc01a8265098e4602902c495291e506c26396f4a3f34e6432e942c825f131c09751eb812653428edc089244d471e1008d8ea36b307c2998c0aa3674f2433051ad86aa0d5c8fd51ab80d6013c90651a38292077229fc43f0a7d45968498609207d14fe288853f0a19389671281dc80ef00ec07c817500ed42ee187901e9c4b509c0dc4dc581160b2c8c94583a53a00fc999446d8116021c712437988da526c234424786e22af41238adf07ba2b34577868f0d1a163c1208467269e089c8db83a9085a2bd43aa963f15f1091e1b88aef15ce12f455e8acd06361a1432188a511520db456b91a315fa19442ee8689100e42ec3c1875f0da2160c2c28a9b1b223e1c2e182470c2e176c30e91150202371423d837922c946a612091b6a34717741b88acd0d0a2af49f59158a343177440e518d8cb61504a5a423f851a08fa8c5c2112e0d45ee341868517a945e610181b4a2e7443c998515f894618728aec6292871171632485c50cc145662e6858aa2af1f843bd8217224604f42b0432386460e7a8a8c4950885453e17883969b230c0c54d4ae9873e471c8df4aa79b222a9c5748139180d43d687a832aa28359f46e8513f8336071e0a081c6a25f) (q (ReplayFast.packedGroup 6 0x1bc03688e306ea0d5418c89070b160904192875f102e171429780e301a601bc03589af0c9619944068757064a0c541208d84920f14bc49089010d0a16241ee8c8f1219238e1a0852f11c624842e288170f060e74181834091c70d041818341073a1dec3ab834101c6034c037806b0b8e0c546d18fe110de09a4192486f80de01b418c86292d0d21ae1b880ad058d0e8ea4083a289a701c4036851f09a6156c76d8f00906f1accb1446d38da643c22afc0e501c61a4c2f285ff208d032e48380cb10d6032c2af89930c9601b4035818d026224449e7893a8abf238c065c55f019620dc493459589c6165241bc0cb120e01b40358857031a245409893368197241c2af834100da01ac49a81310196063403040cb82860504098806f00da15644af84e310f221bc32590a9097a205c3c189690a3e25b44bd80cb130a3bca065c0790dba1cac41b8979019608744b1839e92f703e407d91ee92f301e436e86db0e564dec1cf897583e208724b6c07100da01ac6b284d91b4d25a685488170f06202c3e0864b0ab213744b1839f073a07b407f8dbd0439257e2ac899b10f2257c437496380de01b4a3d495f80da01ac32590a91e1a36ac40b878312be07b407c8efd0439257e037806d00d647bc1cf82f306ea3af249ac55f2a6624764d9825912a1241e0b6806d00d6009400d81531aa5238e4cf855fad06157c86548bb8a2a43022afc4e709c201821a0c3410abe25e4430c5d128ad157e483855f12ea0d0407180d300de01ac45d83150b8a367440682410eae46dc49a455f8b9a0d0407180d300de01ac45d83151d290d0645d88e30abe25e42e3886106be25e44b485b70c96198440587c1101a1f2c3db816d12c6257c25e91c1226a25b486f84f109ba07b408081bd0681218643080e301a60c54471806f00d6247427194f490c3157c4bc85c712d2192c330880b0f82238c6a0897b1bca15044b68ddf10c2258a48ec55f06bd2186260864b00da01ac48e84dd0262063c6bf88609bcb157c4bc85c711c60394070854f12bf16dc4bc89690c96198440a87e5299a257c40687b712c643c487b83d3093a43ea2afcd4112f6238c2af8db589c258c2471cde512ea22ec2e180e301a6238c4bc8d4112f60c5445d80e512d201c4037806d00d60094b189633241e1744270886112be12e42c58db51b0616dc25191cd286d379647189791a8225ec35886532cca173c33b84e700c1238e6a0897b11c625d4038806f15cb17c4a9f48e38a3e35044bd88e30bc62b946f285b695cb238c2f186490b8225a4290896d1abe1984406863f12be17749d3893491c725a432485c10cc2204c368880d0f6e147c47185b715ca21844b19431120d238e360852112be25b421e85d912c643c41e993f721f6127430a85df11c60adc2c74de780e201b47064ae580e225a432485c10cc2204c368880d0f6e35044bd806b0d66138c572895f0bba185424e8df30845379635992b89a8335044b48de51bce377a6f2cde712f2191c332880d0f6e1a4c07280e300e201b46f28e011bde164c2f285ff1c1b420426c8f249c0301c403585bf084e37ce1e990f112c537be038806d1bde3c8c26c907e9bdf17344ba4d9584e636526f2cde712f2191c332880b215601c403794531bca1a5a6f3c69301ca038c038806f2cca13844ba85ff0bca4204800859b0ba2426a6f2c5e327a625d26efc4e306bd35063498018933701ac03681928f2f17542ec82eb1dc51dbe2f8916e8e87377c193862d0c66548239dc2330b151c1e3838e708e1f066c98847079c1a070c0de8df2834306fc0d04701abca46d460946ff8a22132237ac8f102823f122d7c6850bba4fa22bac087011a3802252c08923110d0e2808493079d0ce60cd91bc84771bfc3c483d6805708ec0158588866f01a4242919083eb07d490583630ede1c3c0d2432f898231ba11dc2330b9a0616a47936e83070cbc2a7415f8d6617f208dc63d00a3131c02840cd8a32116a028c4c5006900ae028823300d64ea4066916901ae4e3c32e8185023659f425280cd00a245a406b938f0cba105c9d4806b04660614200811b022648cc9338337067200ac1a794af0476483478c87411dbe3b4c7848de71e1e060c0f5815e8057105c01593a900a203348b480d7271e0ce419b84a50cba01ac1198185080243b408d80d901aa499c2ba8343295e5bd426391cb0aad15d620b8f6486870cc408994af2dea04b47458342894b105c02880cd22d2035c9c78401005601ac11993a9030a19742ba833702b2046c08985b30c7a3c6426384a5069e105402891690e82164c87684010c2640cc81d90e32085129620a841700560334876805122d2035c0358233275206149c784a50aea0cdc1988613205115d6028916901ae4e3c32e93a900d64612252c06b00a208cc9d480cd030a45a406b938f0cba046cb3e806b00a208cc20b840100564ea4066916901ae4e3c32e818524661294a16811b022610540fc859324ce43b420883370aea04b426385b30be21d0c2bc85af1a821bd438092870c2640d2380c16f1f5d1bd60038e771d6a057c75c45af83f242e414985af1c2e1bd472790e31cb91bd69708f391f66057c7de45af8c263a922bad3a92d751296066805122d20dd406b938f0cba105c9d4806b0466061420a90ed24ce05641a791af05861a341b68ff6830b) (ReplayFast.packedGroup 6 0x14b5d4391800a0e42453c00521f10c260028308911b00147354889800a5982442c0052d552206002940a90f70014aa54879800a4fba43bc00522f921d6002935890df001486c40ed800a03b2433c005215d00d6002803490c308547c3485d8606487a42bc20f0749214610a884d8bba4d6a2ddc20f027216ea424c4a30bba4862422d2c90a1921061ce828305e64fc23e7d39b0c4e56da3a3c4bf027e3f14ad247078a360294b6d46eb86e202b4a8d81e5085a572a365c36f0a361f3a31ac0e701aa0c444da4595815a0b122afd1cb0ad62342213c19b0132072a1f3c637079e0d0c95543d58bba5682142c36d077509a62fb9584845346748d040b7816e4fb402b858e844b5b5c8f6421f8a2255220a9c00500a2269c01a40e5842a511a071c541206103862a0931281a7144c34840cba24a5c0a057c3850ba901c6141827680df0e34a50406d814a4f52035d1310acd018634190bc8053010c14c822901361bac142402784c259b2012d6b102d50016038800506b221840024019877a0f52002c005004a39b2002c005004a21348028027003200a4002802500d6234a014c0710a320eb2013c061004b01bc03884e300490066002807100da234c1ab8071004e00a41b780190775009e0388877004e5182037d3a100e101b600288d3115e2134ace88c080d7501c4579533118100a646088af110254ca013c6bb06de0eea00dd4cd0d82147c2f1954480331ad400c4005800a01c400d802587ce006200dc061000b01c435d855901c6034c037806d00d6006c013800500520d5c06580af0622093c012885110ae212417f824502c23bc46c486cb06ea458c404885c804b01c4014800506ae032c057802501c2249c09f899e81c30094a03813100de01ac013801b049e038c06983111b0a16fc03886bb06de05840f0821f06ea0664a22910920a5009600d80e301a60c4401280e102a601c41b786bb13920782070c0270036093c0128885029a22241228268819714644538889111a501c2e38894815f4ff4038402980e21aec014836d0d2216540028519015e2122014c0e301a601bc035801b004e0c441278d9c800b00a4002807106ae032c00d80250376053403880e101a601bc03593fd280e41f428b80b1044a001a065c02900e20d5c0dd800504824ff4a0385170196254449d957d1201032e34280cb124e24342e385dd2385032e34293e90bba262c2e395bc805301c42ca8029048250cc065887910ba21ec2e387f710ad032e2ca81bb015f006c036806b004a05346a94029837601ac037826b0b7e1654038806d004a006ca19814d1aa621e442e885710f6501caa0400581c6034c037806b062249ec6ce806f00d6038c069831124f636142df801b037602bc03886bb0ab201b4013915900521a444e483a705221b2c745800501ca23e2002c071073201b40358d3f0e8e032c07c8dad0446001477e40e580e2236c47a88df06ae192418d88510272519a014c0e301ca00a401385110a2e110ca2e426980de01ac7478d4d04da3a42112c8671ce609a4383421f81c6034c188806f00da01ac00d802710ae093c10f84d70d95087e17f88da8177089405d821e82b7138489940cb80da01ac3a381731a7d01c6038815b019617441af43418a525192038c06f00d601c407180d3062a109c0ad834100da0c0c6c18e6d09ad109e0ad806102b6032c31a842710f658c41af4427868201c40ad86350606038c0698315084e21042af88748c6b032c0ad92b68987046426145b788ee0fa2297c4eb0885130e27581a280e3056c03084c300e21384469442782b60d7c0654071898601c42e888d280e3130c469807100d6109c1ee842901a6039425c84d38cae23f2261c0cb0cbe056c1af418983c24e340ee415b89a6062432d80e30a5e03940ad84e30bfe130c46688d7118a53e42f28de68987130c26981890c8a4f0440687570cb6056c271806d00d624bc0c781310c69130e26981890c8a0d049e088170f060c0c0ad84e30a5e130c8eb894c89a7032c0c4815b09c6196c297835b11a627644f184c38a5e0d0407180d306060c542af418981960d6c1a080e301a601b403588e3062a22d40c4830310de1d543ae87570f821ef43f2877b1f0e0e740f7895113660ddc261818f133e04c489a44c38a5e032c1ad89d913661944493884502da0d042718419133e16dc26984bd123a08642ae84c309b6256426e486f8312238c065835b117e249c1928da510dd22fe065835b124e0c6c4a8486f81960d6c0c4892700da01ac1938131031d062645a88e30b7e14bc1a0806d00d60624490830310de24544068757117d2456330864b135d24461b882be831322d41a085c5102e1e0c40687b70c9201b4035801b004e0c0c49a83a512c6093c48089150d0a4f0c2ee890d0312063c098913512210626065834109c606242db89b1042a22224b1c93512021a146479507121924d61a088b506061714406875711c616fc036806b10de22fe1928327048204c40c784130b1d22d647185bf0a5e032c1ad88d3115e23343248661101a1d5c45f8241236e22d245fc8b50d0a163c64783dd117d238e471959101960d6c469852f119a192449a495f8bba3a1249ac8af0cca4f2445a48e38b16090447180cb06b616241e98927136624d43df875f236e254249ad0f1133d241e1e990f091c7))) (q (ReplayFast.packedGroup 6 0x132a2bbc0e72bbd13f63258649181910a675392970d4d0e9e1ed858885c31a942be41898bae17642fb844282f74e64170416787ba359c15e83a8804f009c0b3838d06ea4efc120873b02f505fe1208e8482f716742bb89630c1e3a120b3c73b0b3a009c32d93a90b7e059cb7588bf1b0a10a40b28d7106a9059e39d93bf0fb6009c32d865f275216fc975914722ce093c442823321ba0d341aa84c9107a0d7cb66817f02ce05ecb1a8239118a13f42838189074d20f632d834d235a4eca41cc30906da0eda415c129069d1f6e2df95e08e774ea401393bf107a017c1ec88852a76196c2df873b2dd6046c2af473ba752009c9df883d00be0f6444285bf0cb64bac1a28d988dff015c02d81e68beb0db447145b981ce00922cec5c7135d10a62e384292b3a17d22bbc5c70b3905260b2814912d10d2628c86bb21fd005600a85d6804f171c013420ba39a20e2013c0271bb64efc1208429135e16fc2c483d30cca20343ab87b703ef0c9431984ca804f4efc9ef805f27520f6444285bf03ee0d2432f820b06be1aec01383d3048222bc9fe84bb0a32368c985880d0f6e132c58c87db1655009e9ef83d900be1974975824f0e76009c2dc83fb07fa4af437f84c92c6a14042bb420b8cba4efc9ef805f27520f64442834913aa046c43c85bf1a9a4f7c1ec83d32752221432e88af2cfa04a41a78d5306ea28545048a0d0416524c299882b0f6927569d493df07b2017c442865d0b7e1cec8f94349a7524f7c1ec93bf00be22142df81f713aa2304271865d1a9a0d24b5249d5a77e07dc9d493df07b2017c442865d0b7e093c39d80270b72178c1f183fb257a12ec2bf851f1f4a4cb45b1442b82465a3a0fbc5c703ee10aa1d5c033075526be2e08b2086770cec0b480248beb1704508459d8b822cfa215cddb0b822dd45b68b5f0d021802214c5c116a90eae0188d8485c3099417082be874f171c2e08d3e84c3035c07584b88417171c50541f78cba16fc41e820b0b3a4ea441e83df07b222140fb865f09d216fc21482610cba16d48f988af06be0e641d396eb1182046c08992bf025204b41d543a78cba197c27493a907be0f6444291f306be16fc2c5842907ee22bca9d963525d6110c27e850708560e9c941816b01aa02cc3178e7b0b8e35fa130c59d0cbe07dc27485bf085253dca9d865d107a0f7c9d483d9110a098408d85f38ad617520fbc83d0cba16fc0fb820b9a9a162a0fbd3a9107a19742df820b0b7216d41fe81f711824afcb5241f78b7e197410585b5107a0f7c9d483d9110a4efc2dc92bd0bc60ff41fb953b2c6a459c22185010a0e07dc2f98375066642b40c785c702622d64a998b248be720f41ef93a907b2221410593bf22ce16fc32e85b907ee54ecb1a84430b6a4af4280850703ee0d5c120953b0be6171c5928e852d7a2c422f9c5bf0cba16e42da93a9107a0f7c1ec8885257a12ec1fe83d30b3a4c2c40687b70996171c7d641f78b7e197410585b50bea20f42ce83df27520f6444285b9257a0ff41fb859306a23ff492580ef1b56417c7ad90651fde403404481f708f209c473f420ba75220f41ef83d9110a1674a9d865d0b7e098408d820b085215aca7b85d4841754ec32e883d07be4ea41ec888504c2046c2ce854d006a059413185bf07fa52bc457812d0b1626bc198820b0be6506c07685d926e647c408849af8cba20f41ef83d9275200d4b3e816529e10eae2a689af1f7a3dd47638f211b6e06f48e943a7874e0eaa41ec5bf0b11167632e93a90b7e36944ea96eb0b16162412684112a76230488c88bf07b210349c384b9295e16e408d929f01aa20f48d88123025204b4b5289af1aae410c2ce82791b6d3696245848f295d275632e85bf0b16162488c83df13aa16e26d1cb2516b22a741668b348b3b39746db8f210b3a3dd26c4cbd706f62f9a462d3a90b7e0f1421480d9118936169d485bf10f216226bfca9315222a2499789e49ae30994a4793f49acb1a146234d4d880200ac2dc4d418402453a69fcb21153255f45aa4d2faaf60b0a5adcdab1d5605d47d149e38cb60e542a386aa918b352446247318a221a42059c36f0a2a06ac39880b31dd110aeb478d590855276606a96009393063c1998196937b4c3c417417f869a05fc1aa49b591e22c6a4d9c39301d926be86b8d57250d269e2aa82030a1d267e56385331591266e78581731b51264e9d9849b2981262e1ab806e930b1304881490189c61acc48088670b01038e28880e292f746dc4de91d692f317748cf434786ae138c1a3496d84c25bba4b4c1ad025d24fe29491350f6e24fa471c38d11c51806294863f0c01258e853839c92b308d402849519a5e55ba300c93f0c021f9a4a6c681228924ee08e83508c03183430095da926b0e2c076492f897a0504ae44927823e053a490c4bf2caa43aa48ec0ad0a36078a1a3d3cd068e2d6a375c51b0dd524562f985f501d924362f9941f09221752480c5470af523e6a0184f491eb0e34a608357017e0ec2471c357293d20960e0882491bf178ca0c459586e2165246dd259057d235e6ae81e091a708040f043f1897a0fc205ac1070169001600291ea8237001408d4051800a0142466c0051ba123160028dd49183001489648bf800a35c20e9c00503a50d1e00283468a9300142a448b5800a460a01bc005006d02fe00280be915f) (q (ReplayFast.packedGroup 6 0x4ea44da8879016e162c20b840f22b2104c0888f210cb653042fc85489e43163c1e98027207d26d69d4858f07b20f7c44291590b160f4c013802f030a046c790865b136940fe4da8fb384da42e47d9503d922a175a7e5c413032d06d69d48fcb20760db42c787311bde0a4c2c581b5082e104c8ac840f1faa417c6d5817b04923fba81dc6bb071a264c4f18838836b0d241ab81511f960db42c787311bde4ea48ac83df07b221e40bd8d6f110a0cec06c80e925ce06d416396fb23d13f2e7e5868f0d76163c2c0858a9f973f2c1a48731152640061c6949e9f971aec2c7858b1f961a3c2c0c4130b013f2e1ab83490b1e4ea439883df07b22a4c4428189071a196c4f1802521720d52549c58b0b1e45641e980271ade03ac00a90b920622a4a4dac667200220343db89b495cb1fd49ff45a58b4a2b925b2c661101a1edc7e587f516a6524c5b25013901a1edc84187f5202540d658b87f5163d3aee583880f101a1edc31f8eba974b17745d24f23960e3c8a819c80d0f6e40cc3fa8c35292630c2819cc5129263102818cd6f0826105c915826c8feb204c368880d0f461fd2815c14127f654c43304195882e104c0cb8195264d324e6498c312aba2b6a814d3a717a140562fd85f10cb22344070941aa0272fbca498bf2a01b17748af458d8b9a1632802d1370b892df62ee85df16f940066b591c31fef1a1459a4fe189361752422c43d1abe144c45c849b01d221127efc43d1abe08e4146803500a24ba498f812b2e493f3e61890f118652a4e31f8667101a203c3db8ebb15263f3c2ef8b089f9f524c4788b1c95272a54a498a90936b3f3c87889b515253f3e58485e116893f2e5a2949316913f1631194c68e771cec3f34ba58bfa177c8788ba48feb1fd436088db885a3f1212fd39904be236a2d2c5a50be53f2648a8ede9f8b178c2ea4fbf8d0a59ea7ded399030a3ece12f8014937726ec2eb47318d761cc27d7d2910ba93eb62ef85dd17153d6eb01829082d3196c0b44def851a1bba0f4cf5b03d134e63428def1a7135ce3258d729f4b192c3248b5e87cf0f9c2ec4f93a7523dd20b4c39502d20d527bbc4a3140d3d6e1818f5a8547596c15142a785fe0a9a78dc5df1e353dd62fc85f701d93d962e18cec97471f843fc801a8577015c15d43f78cb2500435485b304120fda2fec5df0bba2e8a1c7c6b5071e17f27adc2ff173d3ce61b592ef1e530a0c793c42d0bb13c6632c85f111a23c648734f25968a1774791c6610cc62034342862b0f6e132c5954f218b1e104c20b826c9e3f10f49a74f1b85fe344278cc4f92a893c562ef85dd175128762ef85dd14392c1e2ef85dd160d3c3e18191ee9e1b177cb0e4f098d061a145214f0591124352781d13519a93c0665d8cc11b76331a77fc3e10b1d0f461e880349df717642ea85f926e10d3e32d834f23f61aaa778c189078e17626b4d4371ad13ba6347868d1dd215f2775c29121fa039c07585f903061aba356d6d12286080c3564ee9883215ea76ec1b50402080c3554e6d9cda30d26bbc5f70ba9135e26b8e811aee05c476e43d180a20f42285d5592de2142a76fc5d701265b0401a4edb85d2175a76bc02723853b4e24d88b881cb310456280e5186101ae10b806a9d4b3a94769821715f13aee40087cf1d753b4e52b8ea515ad3b461ed80349d23178c6af4d5b8132530a189c10f0625119623292d892e33a444fd417382e625c46ad4581881e1602189d6d706253b1e028850a8dbf1b7c6ca4ebd81ae03642ff46d58d021b5275dc6810d06330a1e8c44107a10fce1e583f311713ae69c082be9d6b176417585d49d4b08441078c889d2329fc10a8a569d1f33c4676852919bd19ee35b867a9d171a0c3428c549cdf0a4400a4db9abce142a6d0c68b1dd1365621d85d882e73bac0ba81731cdd35bea0d88b892e325c46b746f9acea1be22cbc5970b32166c82c45979fd2165c7fa42eb85d60a426c6cfbf1b7205cc791426d9b2a36846c6826d1f9d36567ef8d951f910a667e38e1b05323f6a73fc03b0072001a73bc0f90445045608a909b208a182c8484e73a0b23fd42cd906a9ce35b2c1a847eb8fd61982736cc330a4230da735d6e71f9643aa732c093011e4eb272ec2152a2618442b34739894617743609447299a18744ef82d103e21ce272bc093011e0b12725c2b708d5390e271953b07ba372c25883a91a921b342114e1782024a02197d669065d383643c858e9b8f14846e34e018606475a6f9c2ff173537be61884a318811d36a8b874d149d36266c48c1e9bcf028c0764dadab0e36b26e6c0f11b99003e062800e9b7b04046de477581f21dd26f2c201036910e6289843893c71acc4f14575811215d214fc643053d34f63428d3c8ddf1bbc2eb4ddf80c645c201ec2010079375624d93d8801f030c0074dd181fe5cb203ac1f100e936f60f891389b6f1a149f444578bc2115a6d6d4eb157136968788b8e9b47205c3c188130da20c0483a8f909aff0c048eb432f865e31b208ac11522c90c5e1f190388167035405942bb85760c5a69fcb0906022ce254cc5c10b8e2a62697c4e30d7616025bac6bb1bb12db68788a92832b065c08e8194967f081c10286aa87ef0fdc2a749d5a61631fa4d7cd2f057d26ae0a093b692d30424abd4963935620ba462c6470d311f6e0cc80971dd11f3e3e7873b8c56) (ReplayFast.packedGroup 6 0x56aa7adc5132ac53cce99f911d27753c96a828fde905720ac31e4f238d62430a790c5bf2b21258e4b186989a5f1a0c29088488d9b1b346974eed8bbe2e1a770c5010a9d1f3e5d98bbb15521f3c5cb4d2982824eec889913a9a4f34a46934eb98bbe170c2f28eb89da717442d54ebb8bbe3ae69ce96209d5f14a4451c55d1146514a0c2c23303093a7632b802f030a3a72750c5df143d3a4613296030ee539ee1ed83e11109399e15b846e9cbb110457281529a5f47240cb48f593c6400434788f51a5d384e665814115f937be0a08b569bbb2ecc0a08aa89b83147c69e4daba26a4474ae04da186da40026b7c6811fed1bd650489e50dea28026b2d34316353536340956c869f00bc18f834e91af482446b47db8eb61d540ef919d055a1f6c8294d398336305a687c19b20a533365358cc704222b9a256c9930a9e4eca1bcc0d9086e12b41bc43b586de0e2c1da4ca58cae18ec8f94c978c9e14cc36a443b8876546a649c6811ccd26f64de8f82992319442f285290da92e966c08a33299a28aa5bcc43d21f612ac45c4b6d851a054a5b2c5172dfa3bb40764af18eae1d8c4fa4ae59da6175256ec43b00692b6e05683710a36165443589b103c60a2c14692b5023e0c549ea941308e1054e28a931702a512ce259913c8b6b16f420385b487eb10dc247955487e70fd41f94a939d5e3a824fcc11f2d1d27d68758d0f20a51ce640a87e510261b4440687a326021ce24f7ce910ff90fde2f883f693cf398c46d93f293770a0c2ec49b5901a205c3ab87630f0639aa4d9c6b3117d23c6359890101ae22fe4f1865b1eea1a9ca0c85451365225631f877b0efa3f143f3483d89d615aa41cc681100120de5bc8aad01322f3a3e7c31b125d05a619081688c03193c300473b8d06586a377c51903c11526068883889ff105c6a644a5871a20f20a9c0e302a507ce0f984a489a303ac82044b78c9e37021f6c1bb21690ebe18f88be84bf4e9c5e742498bc236da11fc5f1106d05ee31487f90eae575a0b2c4b701020442071c091012a1432059d1590b1e02cc12f80e306e2197c01383ed0cce0ebc1ef83d907a6196c40687630b164ea412488850c7a05ec11f805110f23bc4809903302ca0a0c903928e84bf163c0138667101a1edc2c58413081e0fb41e98ba50c7e470c0728d3884930a4c2098417081e0d7c7ea8dab20be09247f7817b84be05ea1f6c58f0b16038c28c83af0d6616021d7c0b301c6163c01383d30cce20343db880b21560ebc31f83ad1ad635943f343af974a15c414183af0bba326c8788ca4875f17741d78fcf21e213fcaa18bee875b18fc072880d0cc2188c98a40e58f6e1cea071c0b307da0eb401384d10cce20543f2880d0c7e470c81486830d0a540c61f8c27158a039407190b489a302cc1d680270cce20543f2880d0ec6163c1f684ff09a2192c2ee8adb17de30c4b848a5b0a92038c72e8c948a933bc41418c9281c7138c07144d18bba32421f6c0270b1e0f4c333880d0f6e43c43e785dd09a10ebe1d785dd19423cd461943af8bba31921d6cddb004e198440687b70ec6152405980270b1e0f4c26590f10c660eb41d783ed15e255f460845498166376c0138661101642ac2a48c47199a3b8464d4549a9c213fc2ee8c9689ff177463144d197e255f456e43edad2a0dec14189ba875f2b1c8158bd2875b2f8c8158ad286771344a4983af07da27d2136c3430ba906d62c784170b1506562c784130b150586b3e8f32825f57bc8fd834a8167163c9d4915907be0f6444280b306da04bc7bd8161032a37bc43c8185036a53040b48f74836b0584059836d0b1e456409781950dde0acc14181b507a6009c6ed8661202609b40988895206509b6406876303ba06649829032832b5b5c1b693a90a2a51248738015051a0acc43c81ad1b410586059812f06da163c1ef93a907b222142c5841722b2104c0da83d3004e0afc146939910f209b40b08fa516c905861b693a90a2a014408d81ad21ce19146dc86612d8e203409887b709a23c92097c0b306da163c1ef858b082e456420981b507a6009c75c9399025e14748738ddb02c209b41d696a8825f163c1ef93a907b22214059836d1d720a3443c915927320a0c0da82930b16105c207841307a6009c08d86450cb6198440688130ec61edc368816104da4dd4b5482f306ae0eb419d8151025e355c0cc84ff1c2617547d885e31b024c1495d8fce82c3198440687b7206a3c944788b6c816745640da80b32dae0c440b089f90a910586059858b2456163c0ca836f082e456420983d3004e1454a2483ad0d6a376c8638f2326de5aa2059c19522b202cc2a486b5071a05822a4c58f07a6162c0138d6f01d600549cc89b4816706541b7858f0b16105c8ac8413036a0f4c9d48027289202cc35a8ddb0a923ecc79145498a2a0f7c43c8051035a36e20cac58f07be0f642c5841722b2104c0da83d3004e279c2a496d724560c440ca80d502a227bc6b789f9a1d24eca4f7c0b727522214549802f036205ac73d8d5313f227bc57289f693cf163c1ef93a907b222148ac81b506ae05442a496d7075a0c4428e80d513ce00bc549c11b0cb639ba4f3c0b70b1e162c20b8413036205ac73d8d5713ce27944f78ddd13ed15262a4858f07be4ea41ec88851526196ca6081890c7a17e47ad49b58cce40c475d45498b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdc416382bf01522db234cc051115d0f861138239051a4cec1f080508ac72a4458c81391411060e43a800503050e2e1c583b68877196c31e42558a3602b41b893a90876162c12a96e8887754149d483711362247408f843b0b2a163c1468ed088774ea42c3843b2081140eb878755221a46749778f2926090ed6b6b89ae86cf18ac31693b8838f071c62f43238c861a142ee91a10d1246741da429b86ea1aac354851f0bc6158c1cd8618838f0c8c14d81c706ea308432186851b6e1a24120876b2dc21a621a3c9b1026243ac3aa8757233a1dec420928e86470a6c0e3837518420d1c64687db05061d845b9429b838e0dd48538afd18420d9c1918d0f19d1071e0e3829b0a06202214dc29b19e2071ca0c86b319da196c357851f0e7a308418d86430d0a1bbc88a81311362212465846ef853633c40e394190d1a1a2c32d873d1d9627742ee8cb12a0a528c44287430069071e39e81c710121bbc2ee87db1962174c1ee951a8ddf1cf41b885e318420c6c32186851b6e4c449d39115048206643fc813113621bbc6588ced277e1b02404cc2106361a1457e8323260a066c67489cb06cf1cf414d8cf113ba177465884391e490c8e61087652202384c87541c7868e323461086430d0a0a0c0e3880915fa0d9c6769579042a17741918cb1033608e46744367853633c432d8c21231a52d466f8ce90a3e13040cd836709e1202661087db1f9e1a6639e83711842190c1a38c8d0d0a562415f41c785060a6c67885e30e7a30844ee8363038e0dc43ed8db70d32090467682c50d66028c45f47db8e7a0dc414d8cf10cb627742ee8cb11b2a1654a82851b110a41043a1d0b10c791a6639e83711842190c6db93a704821fe42ca82bf19620bccb0641c7868e323414d8cf10cb6308457e869919da08540e38cca8d332bf414d8cf118421a64a5a8ce919be147c2608e1322051cf65e48c210bbe42ba34cc29b19e20dd48c6429b98420d1c646868505360bcc3a191b722161d7c141873d19621a649f887da8e870a6c1a38c8d0d321d0c3edc30117911d0e1a38c8d06f61d0c947829b233a090417986430d0a21ac8d08cb08e87090414d82f305060a545e489110d310a6e1a38c8d06f60e743c18643068e32341bd86930d0a0e744bd877b0ec64a3c141868905362f242b886988e7b308432196788d330d1c646837b0d0a30843218afd1cd620d470990eb0eae1dec8eb86891d82181434c43bb8c821d0a1dac75f13e90d9e8879052868f0d1c3458c5f217a2a0c610831b0c860dbc3428b73076a268c1ba83bb17921cf40cc880906ce09043b5886b2cf232c239ec1e103c604c4056938519610eee18d82452bae0bfc2ef87da876b5b5c1a386bb217a2a0c610898b18be3a3c66f8ced0c861a146658259109204c465880831362454a1a3ca83217a1cf41c4835706de0eec1da8c5f18420d1c67682f30c861a1485f8cb10bba128c6db8f21268d42fe4ee887b07ba553489e8310868f42f41a38a839842317c18d8ccb1506562c66f50afa15e36da85ed0bd1962177462f90a7a14e308285ecc5f1842337c57e90bd07a60b3466550bd95fa163c113824119d246dc0cd84c10eaa543c8868f2785063c9c27a50b5848a2622857c24516e5429e57e86850636272ea1a8cca86bb0d744e5509b81f24a02848d3a9122942365a58bf9048a2ea2844c52924263e0a4e2c5051389420e1df844d0e6e596404e508184c20f1283fcbe706022e1283ecbe9146a085c60d507989d615326eecddd170d41de5728508a0eb4c84995507386de1ad485f506f87a6089a836c5df2c4141ae344959f0cc5419688b90eaa0bb085cb3b5059a246513c34d5057827e455c822c7570f6e411218ec31d0aa5411e1b79684a08b0c9c31995a4854308540a082a08ec31d849474f1b8c864e9a0bdc5df1e3605ecb1050438b8e3c6a735c7830ebe1dac7355041849a092c01a503f8cae0d7a6bace7f00f127de2948d7493e739d44fb89f313fa26f44f850359426280c8d98a00a067017c317957b0496054a818c0f900fd0c1e034808d08fa464a14ec0ff053a496c107830687af0ef41eb502983ce078c08f8d5891ef138447b501389fe4f7a800c21711913aee75d8071216d12ae181897a88d720d42a943f58bb213449b8423b87ba163ca9d88b90bb2175406c84ab07ea11ac02b947282bb12f432685291f0626f4b33882f106220cc3db87c50fca44d426d8561009205741f2823a9fef14a425e8f832cce20bc41987b70fca589489a4fd58d7642ca7e7c2411b6d3f0e321946a8de7114486486f293cf203440587cb2156279a7c2c475088e452a6c5c6fd0f1a13642418d8b28fd3b9601f807925f603e47c24df3ac064372214c2ff0606286a1e6c3cd0851369e5288a709b070a2c1624d7d860637ca6b0c0eb2449353eabf844289af0b8c888417389ae05cc6a78d8304f209bc0b78d6092773a1c6be81711dc919ee32b867a829b018c0348da68047008c0a6888512753ec632d838d025e4eca7cecfe909063fc2169c06705a53e6e97c91df05850fce7ce8fb91f86182c7cd43d187e60f4267cc9ff06022812169c22b05a620fa1d3c37119f109561d382551f613f16b65948f22210af634782bd08dd03ee07d94589f674a940c64fb1add600d4126858a9f4b148c88f93ba9ef71a04b3594dd0c06) (ReplayFast.packedGroup 6 0x3fca1ffcf81020e3f740828d93015e3fb47f4847700d203bc01f8ef500f2164c36b86db0f0a182c7fa92911fca07bcb958ef90d463f6a03bcf81090a364a025c0af1fda101c7f9804b1c36041c3098fdc8097036400884071fe60ff47f380af1fda11440258fdd0216364c1ff86071fea01dcb1d86a1218d01de7f380af1fda114404b801101de4af42d680771fd611d4254855913b21a941a643ff9f021ebc3d686db0dca0ffc4d740778a020d0c86790e8802302bc7f68ff10022156c7c0404b880e02bc7f686131fe500467f880771fd2004470d8f810096021c03480af1fda11e407781f1085e01d48c986f10f560fa48ca84a91b261124228810b1fd63f9c7ee861313c23fca217c04b015e3fb423c843b1b26042c7ee82cb1fb61bcc3d787ad231e1e6c2e98feb078211243e18737085e136479f84eb03723bca379c0af1fda03bc25484490d47174c7f5443b83e2012c2f180af1fda11e407780d91a4634941f487af0fae12a4222844908a611447f58fe72836174c27582d90a76598c29c43e980e6035421d40fdad1e3f9a025c0af1fda11e4077804b1fd60f0422484a928da1eb2025cff501fa3f74085806900960fa221dc6db0e9d012e07e8fdd1f0207c40858d93015e3fb423c80ef01b217a42f686f31fce012c3d787d7095214ec22283fb89d6506a025c0d5231e1b6c0258d631de605b41fd43e99f02021c0578fed01aa01d436b89ca81fb02bc3058fec802301dc7f48ff1015e3fb40838fdd002203f41e7c60b1fe903f67f581051b2602bc7f68ff1079e03f47f343cf9f0a1eb43cd8ef881fb17647f58f81020e3f740828d93015e3fb407e810f056e161cb1a410f9b263674b8d8fc681fb0f0404681f100d202bc7f6847901de035436b86dd0f1a03f46e8872b24420fa47f2859309b20bec75e8ef304461a8c0b680248193174c7fa40119f0207c40838fdd00d202bc7f6847901de0324309860b1fe63fd42e98fdb05963714008918f021d00460838fdd00d203bc00883bd0de23f9c8ca89e0821f02bc7f681071fba182c7fa847901de12a42228f8103e204146c980d91032164c2e98ebd1fb61a4c7bf87d90a7613ac1e7843a81933e040828d9300d202bc7f6847901de1eac6658107021d01de7f88cdf00ee3fac0648e1b020e317c7ee40c99fe2337c03b8feb0192364c085810f9fba0b44165810f1fe9032606480ef1f02273474b8175038627769498d62939b02bc7f6847901de0ffc37087b318410ffe03980d507fe358a03bc0af1fda11e406a89cd0f5e1eb436d879b0dca01dc7ee81070216386c7c08d93089251bc4ee8d6287ff05b4904882880ef02bc7f682cf1fca01dc70d8ced1fce0ffc6748cf18802364a676d4a9251a13ac27681bb1bca3cfa674cf171dcd01de17981051b263e046748ff31d2a3df403b816d10524a5474b4ce9815e3fb41ff8ef91fcd27360578fed01de12a422484471c363f9c08389cd1fb9337e0578fed1fe2002c70d8105020e364c7ee8cdf0c26317c7f98feb07fe3e147f34cdf9b26018c7c080af1fda11e407787ab199732348ed816d105232c66ae8f3e991b018c3d787ab0db601d4001807898bf02bc7f6860b0c263fd48b08ff28017002c7c049cd8c260ffc7f9443182da3572205c3ff1fcd002e04380af1fda3fc423c8c5f0f0a01d4005840b1fd61124218440b80c6364c0578d490812102c2bc8ff321a2009c4e64c5f815e3fb407787ab184312a42288fe717930ff47f74b7380ca3bca4face9715fa3faa0c0c1811de527862e98fdb0b0e27847e340af81de04240868e1b1b2600e44fa8079015e3fba57ec1bb037e3cfc08f948a821f174c7ed40af93ea02bc7fa810d1b263e040848e1b021e3f7424e80ef16da2dcc74b840315f92dce36e872b0db21b9436b80631a4634940e192df210e087410d8dcd05ea3f6c2e9921901fa3faa5b6c1f103de3fc47c48fe495fb3fa436e872b13ea02bc7fa810d1b26018c7c081091c36043c7ee80ef01aa2bf423e8f9d1fd615b47c483851fca3cfc1cd92b295fb1b5c0438dd11fca3e247f88d8b1de62a0e0be920893eb043414ecd931f02035424040af821a364c0848e1b00723e0407780af1fe20a7403c848582da20a40ba91fd1d2d0a762438fe9090a02bc7f8810f1fba0b440868d9300c6042470d80871f0203bc36b829d0f3207ac79f448788063fba057cf8103e2042470d810d1b26121c0878fdd1fde02bc7f3806323ba1b6c96d84191fe5272e6c98f810e9f358c240c16d10520fee0ba89ca853b1b6437286d7015e3f9c0878fdd05a204346c980630212386c01c80871f0203bc14e8dd10f323f940f68ef3024a0fec2268feb0a0a06e21fdc09d03764dda14ec0d501ae034424284811fd23faca088505111243a2057cfef07f63fa4242810f1fba0b442f1810d1b26018c0848e1b0072021c7c080ef01aa02bc8ee86db053a1d3c6ef807713bb05b441489cba4123a5a3a7c5871e2d0a760438d9300c61e643a786f10dca00e47ee8d9d1f8e0a746ef40af9f0207c40f58ff11e7e15b405749afa8de3a5a48eca67042a27c2247c43d1abe2b9445c850d091e36fc34849119082162a45fc77b2db91d0e32d956106aa1d0c8fd4841887a0fd2404c1e50506554a3edc64f0c8e2eea3b0caf1105d1d0e32b94288e7b092c126811a8ddf)) (q (ReplayFast.packedGroup 6 0x10547f38f3f1d2e06f48fd8ff1083610247f68f9d0202156c06f92671c3500460058d9300021fca005c00b00e63fbc03b81751d2e20a40b680110046054410281bb01d23cfc7f8811d01f25a3c7f3803f1ffa0d34aaf86572aa24b142748e1b0752420c2218fea804701cc240401180e610c4414400b80e63fbc03b8ff102ea3a5c414811d01f205b431d86390022386c01c833f063e3f94b478fe700523fa47ce85b9196200e47f881f101f206fc8418feb1fca00e47f88063004600f47ed82d9001500f604382910ba60a4c7fa809b05ba1cca014c11d02d6357406d8f3f037e420c7f583cb1a9223342da8fc70ba600a47ed402381fa3f9401c808700c6000494e878f231e1b948c9809b059e0a4c1888fdc802301cc0ba8e97105205b41a9400b86c602242988363011206940fa87130a6d000606880110c723e040008e1b020a364c02181bb001605b40ba8e9700aa008a005c0011c3604146c98063020e3f7401e8ff11f0207c40578fed0ab6002c23c801101de03540508fdb00960adc6ce90310dae1b74395935304463cfc17d91da8143018c0f8855b08f23dfc6e2872b0db6088c18190308097004406b8118808700040518e1a800300f47f88f8103e202bc7f6855b08f203bc043812109521eb43d587b10dca1cac0258dbd043a02740b68001008600e403a8fc71b2643b47ee82f50141012e0938e971f02002c06a81bb037e012a090c0af1fda11440908fe6824f02bc7f6803d1fe23e042ad847901de01040e180df1fce0484376809c8243002c0578fed01b21114224941b1fd5046611e8290801713ac00581191e7e048470d81bf1f01048600884eb02323cfc00581bb1f0206f474b81212895046600581bb002203546c7400b9f02028c70d80af1fda00f47f88479002203bc2ad81f100163f9419f8ef301be3f9c08c85390fba1cb410e85ad1051046601e8ff109b204465e48fe881bf1144376928c801700f47f881f1015e3fb42ad80a31c36004407780d5001608746de816d07363f740858829024e05aa005c03d1fe207c40578fed0ab6021c23c80ef0e4a1cb43ea87b30a7612a434a84491fea3fac2e982d900161e640348fe8814702bc7f6803d1fe211e400880ef020a041c6c98fdd1f02018c2ad80a3067e3f941d8839b059e36f439281fb23b625cc79f857f1ab9028e0578fed007a3fc47c0855b020a364c0778ef310521dc439487250db6362c772843b08163fa201ec011015e3fb40778f8107d200f47f380df1b260a74772803f0dae1b6436e870d0dca1cac0aa8f3f01464a34783821d1c36156408390e91fba13ac1cd81a31fca04640ab40a38222386c7c081551e7e06f474b80110242028ca254155807a3f9c05780df053a364c77286d70f0a028c0088fed01aa04ac0d994d70a01044601e8fe7015e037c14e8d931dca1b5c3c280a31f0200447f680d5037e044479f8feb025606cc27594a881bf028c7c08011020a386c06f81bf03863cfc74b812b009e055206fc03d1fce02bc7f681051c36042c7ee80a300223e041f4928d0dc61c343058ff501be0cfc8e387411de6130c79f40df802218e4040812e814700f47f38f81015e3fb40518f3f0436042c0828fdd1c360114228913d0c163fd406f8fe507620e6c167895d22ee11dc7f7822188123fa210dc0a31e7e06ec01e8fe700223e041f480af1fda03bc6c9829d1dca00fc95786d70dba3c1c70d870d0e56041c10e8fdd0ab20e6c8748fe509d60cfc0d181191de5028e0dd803d1fce00447c083e90c7218ec0578fed01de035c10d8d93053a018c77292af0db6386c08383ff014602947ee8ee328223f6c7f584751b89086e0dd803d1fce00447c083e90c7202bc7f680ef01aa042c0828fdd1c360114228928d052e1ba4395860b1fea037c7f2839b059e088410d816d094200945b991e6807b00f46c985ad882a3fba1f4c1ef03da3f940abc33f1de500f601e8fee8223070c1f4410f8ea63cfa01ecf810b5a3bcc0f68073053a018c00880af1fda03bc1fe8fe908ee04440838fdd021e1b6c6e28fdb047a00f404680891fd63cfc0958036807b00440398f8107fa3fa408881071fba018c2d68ef303da02bc7f6847701de0a7408786db1b8a3f6c11e863b01aa1a847f2818b1fea375409581570079043e03980af021e3fb2350c0731f020ff47f48111020e3f740578fed08ee0a740318dd10dae043e0878587087516b6039829d00c63e0400880af1fda03bc19f812723f63f9418f85ad1d2e065c01d83fd00f23fa436b84770222041c01b8fdd1fd602346e845ad8022049c8fd817d1fdd140627585ac852f004431c863b01ae0a4c14b85008b5b52a47f545019dc63f6a21dcd931ac640c470d81071d2910be23a8fea87d32bf474b401180223fba025c7171e7d0046008810b1fba02bc7f68613083e3fca008c42f00963fa40088f810223386c6c98039015e3fb423b80ef1a4a0fa408880770dce1c44394879d0f5e0bcc6b186d700323f9c21d84a91b36111422484859e7e3b647f5443b810e02bc7f6847700d203bc691855921d213ac21d844908a63fac2828f3f037e07ac10d81a50f320ddc90d443b81de0354a37809d1a8e27d200ccd630db21e2436b878d007211449658eef28de00642ef9342885f0044025810500ee0ffc7f381071fba02bc7f686130826) (q (ReplayFast.packedGroup 6 0x1f420d8d9280fb01f47f480031d2e002c07c80d10dae1b7439580df0376070c70d85270a0a3fc4077cd8b25a23bca06fc489000212e400585590ada08740f88ff081a303e40018e970076002c03c407d80063a5c005841b1b2600ec07c8efd1fd2106c6c980f900063a5c01d8f3f03d606f424e842d0016087420680790ea63f9c36b86db2bba1e3437e807d1b9e4a7477982071f39028e0018e97088a1174a378e1a80fb000445a848900063a5c388925f00fa3f7443b82e3104d01f60f58001116a028c005807d1db63f92051c00b05ca0bc47ee807d1fc901fe275845880fb03fc91f403d89b200f4039c4d903023fba02ac0031d2e002c10382031de63e0479f81bd0ee1008e0058001008a3fac04a8d49080e008c7f94045a5f648547c24043892e352428284071b32155a011c607122a3fd2001cfef0006008c27181508047000c2ac800b0376011470d8055039e3e0479f81eb00863f9c0398fed0202087439486db25f6364c7f78187004501ce0228e1b03b2028a021c0451c360764001807f008a386c7c081cf1e7e07ac04481bb000615640058fed02020874394872d0db61ecc0218fe900d211dc94085ad1b2640c47cc807705f23f1c15d8fdc808733c40228e1b1f02073c79f81eb0006156400581bb1fda040410e872d0f661ca436d807320623e647e380770576010a03bc44508c210bc2544045800606ec2ac80771fce01f46c98f81008a3fb401cc0f10016358c01c86dd1fe21cac4ba4045808a3cfc0e880a3800601fe2b98fee808b3e0403e8d930006156400580451b3501f603b85ad1fcd01de03b80f31f0101de0dd80030ab23fbc03b8ef300fa106c2048fed1fd211dc06f407d837615640058d931f0201143b840779fde000c0dd85590016000408e817d23f63fc43f98d931f0207c44ee40458e521b6c6b140038016000c0778fe700fa01dc0dd807f088a117470d80450142027e6b180f1255901fe00180d100f901de03e8003000201dc22e870480ef01fc6c98077000501fe70d800300fa122403f800b000601f42448001097211144088293100901fe70d800b1ac61b6437280011f8e12e42228811013e0a4c14c8fdd242e21da03ec0ef1fce000c0008feb00fa04743f98d931fde10640be80a3029e015402d807f1c35028e0778fe7000201f43f98d93007e3fac00581bb0146386c6b180f1089a4ab2051c07d1fde04740be91fb1fe23fac00184031fd211f420c8ff300021fcc6c980ef1fce002c0ed81cf1f023cfc28680f909da3bd42e18a0c80fb000c03e84191fdd01f67798feb00fa3fba03fc26b1fc501f60778fe70006002c20d84031b263fa423e807d01461f0c2c18e1b0f263a5413590e100fe465a03ec00308063fa423e841b1b263fcc04680ef1fce13647f8807d03763e04032c48d007e3fa49d480650016000407c81ed1d66480477a86d70b2e1c343cc8f8905923f94076837704064d7479f407d800612342018fe908fa03bc7f3841b1b2600fc1df800100fa1b5c3c28163097101f66c9800b00fa358c74a826b232e386a077c003015f10347f7407f839e02ba001c0031fdd00e6080800b0072358c36c86dd0dca1cac04e93631b361114242401983e2040400587af0f62323436d872b1ac601fc7cc8e771c360bdc7e391971fb9000e7f6800b0006061c0be8f811b263bcc00c8fe907fa3f9c97d86d70f0a03f47f8811301de3cfa07ec00b25f61b843d986dd0e5604042ad84790ee2452c0dd80fc8227125c1c2820325863faa077c00b02264bea00cc0031f0205f477981ed030e364c0318fed0202348c23b877509b213547f8801908264ea40778f3f011200243738711232604847ee81191c3600e40df809d08a63c4c9b18060824300040c582cf1fea21bc7f241198006061c6c980631f0205f477981ed1fda04043ba84d91fe2006420980ef1e7e022423b800923260b2400581192062044e92286d680133fcc1f18d930016463c36d8d6300f201fc70d80091d2a09ac40c859705ca4712077cff31b26002c1c282031fd603bc36d8d6300fe386c74a826b039e465a077d3a900020c1c16480ed0936012a00cc00302fa3bcc7c08fed030e364c3ba84d91fe2002c0008d251fce4bec36b86d90dfa1b9400c8e1b24063cfc0e781a7070a11a438240039fda0004077800302a103f6000844508a21c1470d40038016000c7f380731f0206ec9578e1b039e3cfc04481eb01f9000e7c08113000647d4779400387fa3fa423b8415029a364c2098101001607b43ba84d909d23fc487981210dba358c03c807f1c36000c74a826b019e0b248e241218a9a13ac0f681bb0e263c4c4fc8f3e82270ff47f48477082a05346c9841300ba3e040808001029e249c0898123023a3cfc7668ef301121dd426c84e91fe243cc2a684eb02421c4c0d181bf1c364b9c23092e88243364c00586dd019e0b246b1807f1c363a5408cd1c504d503f6080800b0002364c031803f25f63c1c36b86dd07321cac10e84a10f320b2417d83151fb903be90e8d9281a3000424484b8815f373c79f40a3a472358a050cd9300ef106c7f7404b8c0e3fd2021c5871d2900f66ae8ef28017002c7c0401188123fba005c16d0002002c6c980111de605bc90e8e96804700048b4401182da35740058d9302da000400880231fdd00a60008023a552) (ReplayFast.packedGroup 6 0x331204bc04b0cae31040328c7106f63324358837528b5024e025865718820194638837b19921ac41ba86a90bc601dc1ad8a6700862ebc5a983030b86169c57190c3192a177403ec7fb299501de62080771992012c0328c7116a612ac1bd8241191635b46624077809601ce2e890f280cb42540254059a36e01561209506809b42b48df88170f0629a2025cc410d0a331c013804b198a19243308663101a17743ab8c952a0e46a4600404b998e012c2ee953b1929012e34280270cc6192c65b40458bbe190c1228eba808731042ef8c011b6e09145a9404186020bfc58a403d87261aaa01cc54101c20bc4a5a40378b36406a014c7451d550046008800080333fec2cd907a802321c4739400b9fb20caa004c9ff1e562812001c0d705ca4d2a000cf81006e000c7f6855b00323fac00580011fd200247f380450022364a004c111000300247f380011fdd002600c8feb078200dc0018fed0ab6040423f800b088e01142548d930f5e00a48c785b68003000c01c8e1b006e3fb42ad810103e2002c00084150826002439487af00860872001c03703e200647f580031d2e002c0578fe7009200f47f7841b0806364c7f480f900f21b6c183403d80820282014c037000600f426c807300523fba020c0bd00063a5c0578fe7009200647f5803708fe002c03c86d7090e3fa477a8d8b1fde3bcc20c804b00823fcc7ee93a9017e165a020c0191fd607fc44c80408097000416782cb05a23f947ed8ff50126498a021c1bb00ee4b9a01bcfef006e3fc201cc0031d2e070c01c4037808600647f580371fd20f0423e806900063a5c0058001081a10542098fed1b263fcc080803b00f24ea400486d70f1a1bf41f5859710de3f940f7972b1fb6001410182071e7e3bcc08b91a4808700647f580371fd211f4034808d00063a5c00580011fce010c246841b0832364c7f980f91dea48049d485970dae2db43cc82c901da080c1038f3f1de606f40324043806e3f9c7f480191fd63fb422380031d2e012423e9054806f00647f5800b07fa3f9c1df84031fda11d422384091b260b0497d4023934e153200cc0031d2e3fbc7c080191c36070c01c84030032386c7c080031d2e070c01c80371fce01247f7800b00fa111420d809f1b2500667c080431fe207c4011845d1fda010c02681bb004611747f68f8100863fc42ad847900963fa408084451fde12a420480191b25010e0258fe91f02008c22e8fed02023fbc0018e97008610242038d491e7e364c3a984eb012e15646cc854c809b3e04080800b1fe201642ad821c8087080c021404b80063a5c7c080551e7e07ac044804d0096008c22e8fed088a00dc7f380950002028c16480ed04123f9416e80c905b1028e23b83bd00d20404024852c80ab013401184631fde01540ea86910ade0e1202ac04d0a0a45e2026c02308ba3fb401b8fe708ee3e04080844500063a5c0058ff100b207c42ad821d095206ec0de87af00323cfc8c78d93007a3bba025c02308ba3fb423b8f81020211140018e970016124c21a8ff100b207c42ad821d095206ec0de87ab1e7e362ca9b8ef280473e0401b8fe700063a5c005800100963fb4080802301d211cc2488493092a3fa47f880591fea07c42ad821d037606f496980b11e7e364c00f92fb1dea06cc36b84eb0faa179429d402380463e047f780031d2e01347f4856b282213ac2048f3f0ea6364a026c0231fde01546c992d320920dc42b480551b26412496981bb009a012c7f6847700d2008c7c0810100063a5c1c28f3f08b6045c28a854f04123f9437d8fdb0ba64de4068405580963fb423b80371fce0ef403480230a3e3e0408080031d2e0124216800b1a46349497d8ef50dae1e343868eef0ca201542ac83851e7e022408b81eb037a05140d1925f0d7e56ec260831b0b0a441a02ac00b00963fb401b8fe725f61b74395847700d2008c7c081011fde02540018e970002015407682c901463cfc1c28505138a15bc2ab80311eea1ab2051c08903d606f484d40239f02012c7f68101006e3f9c0018e9700163fc40f8855b00b208740dd81bd25a63cfc6c992fb0dae008c0778fe880473fb401b8fe71fde008c10081ff0695016601b8fe71fde002c39486db25f6364c1108725001600dc7f387290db64bec6c9918f1fe23e047f780031dde00f40398d8b005300a4779404b9f023fbc201807c806f000c74b80371c3602bc01c81c31f0100de02c800108c202c4025941d0a2a00da025cfef082610347f68ff3092a012a01bcfef08260004230862f2dd600dc02c80b1283a06b405140d1879e3f72051c00308b5025e24b83cb0ad6111404a80031d2e000494b809700aa080c10487270e4a1cb479f8f811fca1b943d981bd01464a8c7f68fdb0ba612a423d8ff4812f03b42a78557207a21d40af404180063a5c0ff810f1f0100e604b8d9301be000c74b8039022e3cfc7f680410016027c22284491fd60f1c4e28ff101a23e0204bc5ad01bd00e67f78fed00063a5c020800b01e2364c01c8feb0892027a01cc0f11b263fb407b80031d2e010404b800b1aea1b5c36c870d22b6051c7c08fed0016000c74b8041013e114c06f83d301a200e47f88559070a56843858f3e81e3105406fcfed1fce002c9578d9300063a5c0208fef04424a34373878b08a20f5a068c0031d2e070c2ad803880fb)))) (q (q (ReplayFast.packedGroup 6 0x9541af830f026e408216cca1301660904325802720690b2e10b831c8593404c8ac42c18a2e0de2148c6bb0521044e3248112857708049a9429f8d024d0a14ec64f127d039632080e4853316946cc42978bbe4c32148c0d50a9104f60a084bf0336440c09e95fa84fb085468f885084d7175c141909e84631774116c63f20d5088e2ef8ed68443177c6db421d8c8620041dd910107a6510c19541eda39e477a0edc5d121a5070e0e181cd983a06cc0f681db183646e40e641db804e06cc0f685930c92076a102c3591b4106ce10d8bf50bba01bc1028c1d0c7e4e9c40681b2840b0874102876f183508766c4806f0d0a086c5fa85dd17ce010c3209121163d086e102953b1835081610285c3163d086618c863c840b01bc34281c3183a19245f381ed163e1714181880d1026202c40b87b70e7e1f043c183a501c2090414080f91816323c5fa82551572010c369820f226a12f4a2c862507ca137a0e1c5d10086302c25e81c30b120f4c1ee967e83db086483f8b850bbe081460d81ed183a2c7c18785c30ba21624696804318160f4c92e421983da425460e4205840a07b43b78c1c840b08145f38c1f0d022e1402186411b123caa102c1ed183a0d640f68d87183907b65c285df03d907fe330880d10261d2436881f5a13e01c47c841ed83da306c2e086490386198a0f6c1f503da4f7a0fad24705062e142ef863f237241fc0fa8241038642da0fac027170a177c2c783d3075a010a0f6c3d3183e010c44f8c0a8367009c0d9866083d70f649ef41cd80de07340138c1f237e202c855880d0f96247c2ee8bf504aa54141f08ab91826066c0f594a30bc61c048a441eb915e12ec38084f0839b009c60f91bf039a20320edc06f06da198440590ab101a1edc60d81db183e514c8d385dd17ea0954422870083b71ad40ed88e30bba005c5fa907301a6010c55c94231825076e03786850c924f0c58f41cda34e01ba0e1c68500dd06ce3258c0a834f10e47ef41a58d061a243b590852db24d0429a8231107d068e32181a18bbe208a0bec2ff06022d0a09bc42919f102ee53595a114f501be5eb80bb186e17740378c5b00863b4c5228075189502ee037920f18b501d6ac5862d2b1901be0378c2d03462f5c01380750086567405d813702b30904059413797ae009c03a80432b3a02ec4af8c36817706ec4a3894b034254ec12a889518b22e4c324830128f21b3c688899903de0b742f38e1680eb05f45eb406f8732009c5eb8643128e252c02181a5034e068c09f8143026e05045228acb00de31743408647237e202c625889f00ea02ec2f185e518b219740ac8fb324a206320acc65d0bc6312c25e802700de31748df880b0f820dbc0ac8e25290e35cc1f1853318a21a544f785bd016645d46d940bb804e191c3fe837513460bcc0d08d1080eb12f43e090670322065c7d18159083a02eca438d7320be1ca4393872509060ef48c786c300ea0fac2c2822d0bd201920d1c0270345069e0218bd706ae567452241a5804e04c40d1c0430f22312a0d0c5dd0bbe30dc12a8b92831712f4a7641879d5219d475f418187a616420becacb02c70504021415f8bca1704ae940139d6e004c73441578f9e2e1a01cd705278a278c32d803910cd05561af8e70829f1d34557414d853e07320a3c13915f1005e04f8445028e005c51b4147a41e027e0a38a37029a28ac093945f0bba3ffc51484e1013d05360a385d1146d051e517864b145617743638a26828b0c0ca284127828a28e42e884d3024d051651b81450b8e28020a2ca39146e191c0a28a2b0bba1a043314145828a28dc2228016828b28e49eb8126826b123c4224127824e28b45178a33088a54ec51a85e502b9049e5168a2f0d2636045198a2b174a128c3f088a30f6e28d407dccf721e101261ac94c123721ac41c68fb1069e523a00bca2b024e54ec51a86490cc2204c3688a0101c2005c12a8a170bbe41b4a5d85e3093a5b542eb401794560f74a9d8a3501c20904500822714621a0c51581270c9219844f488130e7e20343e587b71016216442a8a2d067612fc9dd8049026a005c3c383bf25de066c1f640178c7e005c116827d01f609ea093c5c12a7628d2091ce6b0d1104865c38bb31bba0eea08cc1410775045eaf0858a822719343288ce282231784400410f8336140a080d0511eba3e9c8089025034238e207fcb9717960dec5cf40fd8c9e14a425e86810c8255b49a18c9310461b548cc81ef02021f1c23d82dd29aa137207bc241125d03c610c88470acd03be3e687651e7102862f8838f0cb20282070d5070165037e28f815281a312fc4f340c996fa35aa058c5330982575446d84ee815f40542c440a3aaae5c0a050d2472dfe4dc47eb409f944e28cc7988685103a42ac04f8a2f0aa628e446482171e6228b46d68685104620743f387bd0fca42ac3fc809f145e154c51c80a1268643c4518813107a6028c515885d1401028e34287e7013e20748558a2f0aa628e432986b10ff226c450b90fb093a0a6c79540a190461f44ad083d30a42428c90c842d093a111caaa8a2a813f28dc01391c3146d025e2948f7a8127009c33340778a360dc405688090b29019632487eb0b450136013804c808730040218baf00962d4c321806518e201dc1ad8a6718821a1404983030b76431457185dd068e3252049c0970126) (q (ReplayFast.packedGroup 6 0x816494845d040a22a222ec349026b42544a9808d011204d484a89bf13424bbc3e9876b29a624a2229c13f2651114699c94d28343022404692ef2146265209ac1a104221ae409a895b0d02114449e89030112021c9a48133111d11462ef85dd11c23d6c49c41358d7204d4099845308a2070a229c089010e022ca6987670ed21e9c390932b11424c0498885df08c504d6021845329a61d9c3d393010d7204d44bf44538d72114649889170266042444542119252084445480890116114412a898d2d2e254a228c92911f62354044808b048a543c4a94211925208164d08089010e4cac38c919d29a6254a0d0c089010e11440d0892912a6534c3b4872108a622a499589a0834311740d0820511b9068689984e70d6a04cc4458089010e022c00b821103921c64390919d12060dac31081a088bb118422984690112021c22e94d306361d943b491010e424cacaeb88c288bb0224043893d02824cac889845c88d3223ca69831b0eca4404aeb888288c7224c7ad888688c31ad40998461040a221a230c089010e118c0e584610e39118e89981390282139c43644618f7244041938633099a0814474445d927a116689a894088a32744228820511e511460e1845311421144044808700860504995958f0e39114e35a813288a30914465444d86e2145437786ff02a510ee30a96570ab9025628d955508e202ac04a4389871224d221ac51321cd0d762f2835c8863005c87581108427084c0e1442f9ad224ea20dcd3917b5102e8fb82c6880700cc14683fe812b025456e43ff8bae45442ec43eb9d4a25c21f4c689222a1d7c18d832b166609145cb425b84820c943af881701260904192875f04b62ecc51187471785096e745950104b508866028c4504422eca1f2c65307990f860a8926720510f5e00b906502210f061b18110877b0fb455643b38d023ae21aec681129a1f9c1d943378cb652d2172c35711e9084e875806e841b0b9426b41a18d0a06820f9c4a3063e52143ff415d923a293a086d1b700dd0426294868102ba21240ae8445094642242f685eb0ab21a4c084854d271613ac08682110426083419b85550406081c68c81f31a250cde24984971a6a34c4046806907821be2086c6930ab204240ae84452716128c68e410982ba111425190890bda17ac2f285291a7634842ac821104260834084848b091234cc69b83c1011a0cda084c4b9270e04340848d2b19ea34040318d630db647720aec35d241e0d74a9d83dd07961a4c2ac81c70bca585c41787cb02ba2de478041358a263d6c09a43b5a0a606f4875435d87c20ed41ae90951246319a1aec3e10a52193c1de83d7079e022c04487e123aa57044b0835d10d10ef61f2869b106a20cc3c187e52b820ef47dd8c6287cb0dec84a8c6287c30f2c4c683b5038e32641ebc5290c9e0f3c3f0882f2b82157434b860301f90f3e3db80fa879714a434086011ef50ed634085e52c2e20c440783b502ba32642f2961710661f940ae95c11da6296a1dec1db14b50ed632786010cc10e3e2eb80151d7a0ed21bcc4a30bba19049a690c50da20a6a088c377022201ba1bbc00b02b6002c1a5c4e10d6e174433b903f0cfd04d648885cb02690cfe00581111b6a01ba088ca41001604449078a3c822328fc25185dd0222002c2e8858907a643c445687bb085a1b448e885d4822300242df858907a628fc00585c3148e483c3b79665148228f4525806f094622b446d9088801729241a58a490222286419f880b215620343db8a41060e292c07083770482092c1268a470bca514caea851f1486054c0054111867e20343db830714960ddc52385e502210dde52093df120e28fa088ca49060e0a4c1bb833f101642ac4078a4114961a0431f95d5148610f40888a3c86ef0fd4070435384aa0f821a5c5c700110cfe1838a4b237e2922005d1bf101a1d5c005433b8c7e128cb20862313310c7e181900c860f292431f8a410c960c1c01c86b31486009c32d8661101e25e451e8517063e27ac86090731432368c51d431f9492005c520864b004e198440687b72a1628fa183ca4900de29043258017147e13a4abe89eb060e0c7c12a8a190bbe0d7c4a8431f947a02cc188c24112bd0c1e85480272afa27ac42d839920e61ce451e400b802e1fdc00542f9a202203c192862927810bde1228db685eb190c2ed8db70d120bcc120876b2dc20afa171c563027604fc54442d785ae367400442d98a324302004c0091426038450580091426192c332880d0eae280c12091b7002d0026004827d8d6e23da004c2d90ba20b6490780090b16162412083d304fa18b437a427d8012279450385dd141e3ddc504864105b250fc7ff8a048013283c7bb827d05b2282c0048a151d5e422450885e30b120ff4a8f40099412282c25e8a0f1eee00242ae87e10f6e4bd4265400985b21ac4507827d1412190428f85210a5628341ba88bb0266280c342800884fb0b64505827d05ea54ec50882f705c6283c504864119210bd613e82e3141e2824505864105b23ddc17c85cb28be324c50a427d941e0b644f282f5140e0be432a85cb0cee517c35c8a15140a1a0413e42f9941e3ddc50582d914223abc17bd63114290bd690782d885c717742ef8a0704aa27fa16cca0b1426192c5078a0909d20b64a9d8a11004e198440687b7226a537c50a8f8b20e6) (ReplayFast.packedGroup 6 0x316016805d0172156c2518105018a25f44b085231abe25ba082c8e711fe357c29188ee818b021c0458204818302240458db11e9a25247a5805d005a02e4044808b0ab63cba05cc089010e022c4b989d700de23cc22e934080bb0174af480b901825584ac294e90ba60e5404280ed0112022c6d88f45020a041c19983311035030605c805d005a022404580c1018a3cbc04580891e8e0224045830f1e860e6c47282ff117903ae472893701d324242ef9310818b017401680c10d4a175a060d5e90ca6174c88882091dc23a6a05cc05d0ca600b405c85d32b0a4444a558e9a8173017405c83850ca6021c04595610402529c71080ad865a18f202ec6b1005a017405685d5011a02240458f49005a030487e823d21723d042f88f571ed21e943588653011202341e686751ec6166c7b540c1805a0174044808d011644440608f491ebe42e41758f41046a089479d8f371ea2099c1cd88bc818300b402e80b98d6202b60ea81d70d210176329857500ba5584a55879680bb1ac43298087011a022c713857521fa3a6c11e94ab1ca23f4471a83cd0666391c1878deb09b238bc6be88c6805b02b401680c100ba15d405c95612b0a5b4415d812d2c5502e605c80ad00ba15d4043808d0116389c0628e3d2d5e074a062c08d00ba021c05680c51caa00b406080c31ca103160568087011a01742ba8d411c7a02e401681b91bd60304728847709b2391c72783fd2a46021c046808b10e6389a05cc02d015a01740608269010e02340758575037237ac72895591c7a02e424c81a91c8d02e604680871ca2030c72a405d805a017407580e92bd212541cb80b926a6529cad7405d818200b4056805d1b6203140a586531e46558415d8d4e829736c4043808b1a82388c10193f1239e052a101c08b010e36c40dc8de31c5215ac23681a989b211da0a5d1430062047c4d88442818b02b46d880c106e2561406291e10585031604380ad011638ac06095851c5200b40618e2280bb195c060802d0ba6561402e92f901724d4ca53863c81730304ac2802d015a02240438e071c16030c6fe405d8182174cac280ad06e20224043805d0a365bb40628e071c1607946fe8695026202e2062c37129463b2c05680850352526401a805b15b501760609585005a02b4043856b2836110c6a78031018a06e4b6880c708ee052c6808ded1c92391426a820300ba25ca101c08d08d21f7c2ae84631322271c2278060829711dc04380c31c9a13646f840c7810e390471d8de909b226b44db8523135103160609585005a02b404480871c0e382c0618dfd065a37ea061c69508ee275c29089c6818300b40568089010e022c0608203041215d46fb85d322221532060c02d015a590c86d857526a652ac31e40b992b61144498402d86e200b43589448805b14540568371005a078a02ec9d706f601ba016c47513b2036428a81ad015a021405c951908820304061828d006a00b402d805d0b1d030e1b882c5239a079a060d519088214541b881e70296054c205828d1d96431c06082c481730dc405681ab1f361454042808d010e022c2838e271c7a39442ea88b9051a014423b80b908fa235a05cc5930172031c06180c5011a021c6f584d91c8e393c20385b10812394c70e973b1a8911de4b589b706f6250223ac085015a145423b837108ea11f60a581e688ef06b40d5837108ee00d4205828d1d965b5c848801488ef06b40d580331f92397223ac1ad0a2a02b41b881e7239a0b1c6c183148183195446640ad86e203043589449018202b423a82b7083911d677882b38ba21622103d4d31261069649b94d31211030605682930172030406180c50112023404582070566118c4b98987137201bc2ee9341034a1da430f931a88c702240468087011611a43d092f308ea2582159c9d708c62642103c207015a145423b847d015a0224045847b08fe12047a58f61056e0acc17496f10ddd1206044808b0946264449c93410ed620d42a9898088ff02b423f84a313220dec49c447f86e20224046808b1ece3d2c15985d328923d4c7b986091eb219c47b8447d92921cd4960447b8112022c4b089370bba4c444844477840e02a405689870bba14544eb84770d0225cc0428089011601bc9a0876b106a3cd43d284410d320224045828d1a2a1a2223bc9730112023468b850d0a3e421403744759272260c8b9934088d30224045919d08d225bc4e39341128911a68ce910d01120234045933109ea4c644ad44638112023404389c7136e4bcc98491e2840f081c358841d056e15c220ec5d10b15081e0eb90c083a3365c0e841d99c3e39842cf8e4883a304d49eb966509c2146435b968508d212bc2bd81d903a2080c1038463083a517c2ab85051171081e092897683b3146435b84e10af6599423a81d920924d1400f8463040e25da231c18f1aae118c00b44758f4a0224043808b1bee15d485c85d31bea382c2cf85991bfe101470444738d2a23fc180897c88d314646bd4463810e022c431885310be1186a69845d8ece077c14b4205852e596ca3c4135826a081489984e508ba244c4369047112e04e4228893c88bb44cc272845d08c20d244454461a266139422e8461208e212a230d13309ca117409f8451208e223a22ec1cb0e3a44043dc845d0282539222ec01727c2245a0e5c089010e4cac0e5813b002d))) (q (ReplayFast.packedGroup 6 0x534c3a488b7018223842ef8245017103063b194d30f461c6c04480870182223c995893c818309541a48939260201ba05cc08701160a9a04ac095101a1d8c0d24095801a009c330864b12d501762ef82ff055100b648c92ef1225006689491d6801b00b400c800d026a0224046808700ba2464484888b0386244c25f821511f1017602e802d003204d404a81412ad611444a24095932e010c4b281a10f924bfa02ec019001a0224046889d112e4bbc3e9876b29a6223a016c089011a017438c910d233a00b400c891929a6251202ec019001a0224043805d012a227448c932b132d017600681350112021c448805d121102560068089010e025405c81c90396083c43640b99116225c229884a812b5314108402da5de13d42608994803300640168931005a084400681350072222c48481c325fe08543908781264a0252016c0b9005a00644ad40b9805a00e403780b9005a04d449b893d25fe050438e87b908b102e6016800d111d00b6006802d1116225ca6987650f720034044808b2a1e159444d402d805a022404380c10072070c05c8042818300640448087134a03043b48721265624c2060c019040d00b600c802d0422022404592ff0e324674a69836906ea24c404ad2ff0e461fa4ab0851f2e0500b600681350112021c04a88908033003409a802d0032224449b810912d502e683a94d280330224045802d00324bfc38c919d26821c7c3d38693001a023404392f3127254ec4224019801a00b4447801911361dac235402d801a04d40448087005a224449b80959212534c3b4872100bb4cac4b2402d842200340448087005a223c0378903298a0ddc1078139038a1c843c08f87116d00b6044808b26821dac41a8f350f4a1d8c3bd837b042259948dd88ca8033003409a80890116223c9a08890801b00344a9800d1252190c00c88fb0d0a534c228919d026226c48d0898c80330034044808b1252254ca87824511a9003609a81d10019003e09f8042801b0254006805d005a0224045800f00320d6c05c934106f61d8c3bd839d2d8a030417e88f3042e214a060c8cb2246213a05cc0890116030447f4019811202340458f572016556c825837b0031003e32b800d00ba00b4046808b00de238400783750172402c85c8f9f069a0e6c11e96d3203902e6043808b06b6044448188b7042e0bf412282a323b1003e044808d01723d5c1ad800f1e6d02e6046808b01724784aad900905fa22da05cc08d20960d6c7d4800f842e0442006c05d001a147c0168095001e031204ac02d11ca24dc044808b01d1003e04a80890116003c03793410ec622fc465400f812a00b400790b900ba003424980c70ef620bc05c96dd0aa6231a05cc8b705fa57b4afc83750172217a063c0870187022c3a48296812b00b400790b900ba0034249897d11fe256c04a877b0ec6081a04ac09506ea275c46c82fd2bf221f405cc79525090256044808b06d21d8c3bd95ed11b1003e02e802d018600b4044808b01d6017400694a5020a003c044808b1e8a0d6c08882171e5d003e28f8089011647541bd864d0c9e3d1c104839705da3d1479e8333001e3b3a006c05d005a02e402e802d0032022c00680951f1a031c49b821710be0d6c80740c7805a017404a808b018a0224063864f23aa03a2063c96b00ba00b404a80c506f6031a062c0890116239447088ff23aa193c475409580ba00b40628095020e23cc29488ea820f00b402e80c5012a041c03785291281041e02e802d017200b402e80c5012a148c044808b06d21d9c3d380c712de10f49808960818f022404583690ece077c0438296812b0224043808b12fa23fc04a895a818b01740168477018614a405c40c391fe256c044808b018324c47e688d8812b11741b44019810e022c4be88ff12b61184498400d80ba030401685d32172006406180c5001a031c3d28d491ff100360ea81d70d22174c112955b0cde19a433881a924ce041c06b80e7051e0034a53863d02560254838847a820f42e49b88ee305ae141c0dc40c5805a174c00c80c3010e398472c860b061e38ca061c0190ba625240438e61005a42e41898e330c12397c04380c7080a07643d24019805a030402e8019018a041c061920f0e69030e2e990b90186031e32a95088187556c2e981cf1abe06e40618d49018d073ea5382610cae3b8a083c0c5003200b4060830f005a017405c955b010e041c2ad860b1c1d041e0438e3108e638fa062c019005a174c060805d03aa075c0e789490d2202e411280c5020d06a60e796c9032241246af81b8820f041c33783f2820f3ed43058f96818b174c11290b90ab6041c6ae81a91f2e539c78e816f018906a633786730cd6461c3d2814b9a920042083c4e7022a19c482f40c590a60c0443140198182021c016805d0172174c00c8d051a06031424e81070a5223ac6f0896a820f25f46f088fe818b174c0438e5b0ab6386200cc02d00ba02e42e990b903aa075c4a48691044a03142ad90930cde19ac84b91870f4a352400c40c587e619bc7e040c18182174c0168089010e03147038f7912923dbc112860b1ea90316060802d018a041c16f830c820f041c4a48089010e382c70486091bf1041e04480871292381404480870cea37ea062c02d0112021c0628e031ee608947a986091ee202247b686751eb1041602e802d0171) (q (ReplayFast.packedGroup 6 0x177440b81d1169241cc0d441d18b8e199a0e5c13d07de0db41a48fd501c209040e581cf95920736abe8c3e839736dc8db85dd0ebe4f1c5a440c782ee03c40e58049809204f44e08dd31d16031ca838ca9011640ec67240c798aa09048db875d0f7a3304063825515ea050478140c798aa090406341cb81e201240bb813d190a2da40e58241060633040e68ca90bba36dc62a41cd84aa059c62a8af5054233920e5c1cb1982050457a824715b632a46e993e51d16022c67241cb83961774a838ca88397479462a41c9850e427a0dcc283216905de07881770371071635994be8373012409e81b901c22f0c62a85df2bfa36da0dcc24103722f0c62a8c85236e1d6c0ef86d1213e0a0c5b485d7248e178c0e385c31f2106e612081b90bba177c5d38b912a7646dc5869005178106e612081b91b6e2e420dcc2411f9e30ac59785c703fe192c624417781e204f4024817701e106a654a957d16a105dea6085e302ee009c0d48b2f02f62e420d4c31b035212b431a825b01c106a61f78665034b20343ab81a1818646da0bbcbc316d253042f18c552d6e1d6c36880a1038e170c836413d809204be60b8dd3163a04bc09e8bf30bba05dc1fc93c1101a4e9c5ea41778bba2f9418185c7067504f60978c17163a04f455b8c17163a171c12a8b830bbe45ec8e1413d97ca0c0c09e821b07f21acc9e088170f06215c6ec8016827b08547c3877d101e1714a9d8c14825f305c58e812f027a005c2fa8c170b8e2e0c2ef953b182a19248bd8662827b2c745ff85c70cce20343db9073156e4f84604401b902a1f9440986d1003504be5f98b1d182e171c33388150fca204c368891b0cb6530400d85e3039a0fe4821903b17050126097813500922f9209ac6b11b6a58cc2e8801707ee0e646da81b3163a30542e181f3241e2fca097c135017604f4358865320ae36d4097806e827b58c4358865309c2139c0048a6514f20c0c7848379241e297209ac135009344cc2738048826b04d4b198a52826b05b409a804918f104d605d816d009250f4615412f8d62194c82b943d19a1041e35886530d560d3c7e2812e820b588cb078b9c81e330640828ceb01e2321c89984e718ae330c66b943d14f903c60068c19020a33ac32b89c31da6174453e88fd1986339c09f821701d61c243bd87e102ee57e41cf80f10ace15840fc82cf08f21bdc06783b90fb20e1ca1e853c820b30640138105178a177c66183ad2a563a12082c1050b8e2daa082ccc3020a02cc1208cab0b5e315a082c25520562bda07bc0f70b1d03ae09f904481d3161c21140c78b5e32a2062cdef1645030e12080e081772d4413e9095187e02ec65a40c18ba223f205dcc6f17fe010c32b831b01760d6c5328217063a330c35891570eae0c94120841c81770c0c4fb85d121e6330a05cc217008502661e996f2812b36dc78d93b10ff209d430c400b802e044404a82410016422c41d875d0f7a29ac89a8a74812b163c1e9800b13f6005c088831b135629aa005c09514be541c00b8111012a297c12a8a230bbe002c52b90730c862a1c41c9101235102560058a57069229fc00b8111011b0c6c34286430bba200488095730117128c2ee858f0b160f4c2df87f111b64ec2044d1b70221002e00580890116297c53d8a6b011a09042c783d307a902360458a5f0b5e005a045c08d13f604440448a7b002e0e6404583eb227e29aa045c11101162a1c046865b13f6022453d80170d6604f4535408d84aa288c2ef81110112005c6db82410b1e0f4c05d408b802e0dec0468347011502361bd808914f6005c4fd819b211657ea045ca232d86284a044c089150e0c1c00b8a6b0116096453a408b81122a1c845808b04aa288c34280170c8610f46af8efb0bc64efc786408b94be02245438039002e022c51185e11b6e3c6c12087f90b1616fc9a890a48117297c0448a8700721a1453f80170c864d4404585dd274a0dd46db8f1b0fca196c12087f90b1616fc21d4077826201da044c00b0112284a045c017011614541a383710646297a045ca6b002e0c6c4fd908b286a0f5c2ee82830472297a044c37b002e0c6cacd8a230112297c1a389fb23761dec3ab970f14d502262ee80170c860512043c6410d11021617f8eba80cf16fc786406397f22af404c8b86805b019c031827e801b0034016805d901a024a016c02d0ec60034332864b122e534c4a0402d8ec6031440590ab005a01743b1800d010a021c12a9505011a02e40d383531261021e48794d3127101763b18095010e030c02e402d801a111401680b30ec61d2412080c1012900b62228089048200b2044c0b3001900b606387cb0ec601740428089011600b4126824b00a2240c9a0893106d6196c10c40c7801a009c3ab83250c5a08c2062c91329a624f2060c08701160aaa02ec00d00ba024a05cc7630e36022404394d3017102363e587630112023401680c529a60302062c7cb0ec624f4a69802c81834bbc4a2402d8112023401640b9a656223a04ac8dd29a6238202ec095101a1d24043808b017222c4060805d11b90306406800d004e1f2c0428089011a0db406089310d6a4ecc81d88e30a3e070c00b84f31b92246445d888a8183203440590ab0f961e8c00680850112023404380c103864bcc998890f06a62462060c36d001a009c35d90b30bde243a05cc80d0ec6) (ReplayFast.packedGroup 6 0x17049ff8663101a1a1431587b7067e0fb456295a51559098601381511a1a439c06980e10482470cade8b7c81a7038435a8f1f01a50976a8388cf048216fc0fa425ba87a01ba071c0e31d8d08fea9690ea847b36dc614410d821a070a118d1b721e908b602e822d04aa2494590859d0cce202c40b90ab0f0608c421a8353184508c655d886117d108b631f8bf70bba4e9c5ec4229a87a01f20edc4c102ed02be05781db038e02cc1208c0d012620343ab822c83b702bc650841d048230342ee8db7189902be60680af04aa2bb465c8141189a4284166906f19a502be5dc81db177202bc63d8b5f05fa08a453985df061e09f466c82171972190468d959284532ee476981db8452071a057cb5f046202bc670823d181a190c34081db17720974aeb41db997208c40578ce1047a303434086b906da439411f8ca103b614548828aec83b732e4118823d181a334c0ed93bd14e508fe60682310d72034c3658cd315da043c626423d981a0c6c626422984523032118cc0d038e32e41148bb9012655f44068aed0eae09540598241045b46dc62640afa266139c05742298bbe3a141228b5e80fb069463a807d012e31ca0d2c07d18e654ec631807d18e6599402184a30bba2ce48168c6d045a324c63b407d97c201f45cc8b39044a309a03ecbe1184e01f463a8095834a024a03ec07d0bca31dc5f08c2706361a142f185d7050640b4888823106ea3c8c1b2822918c501f659c8c27047a31d403e8c770d0209f45f08043012a483c631423d80fa309c63b802717c2030e06187f680fb259c5f0807d0bba177c6318b9904aa541456881a7184e31bc1188c750126202c1978176846308846da804280fb01f463a864900fa31d41188631012620343ab8be12ae6038203ecbe1205a2ce42e1823d1732309c3428db5008636dc03e93b10946088412082f310d6318a11ecbe120da1fe43ab96b7184d08c601380651a22024c406875717c22ce413391b7184d08b60218c6d0d622f848168221184e08945cc8f231176318c6978c6e844b177c17b42218ab258c40218be109ce1d3411091e5184d08866368ad112ce2f842ee85df18c62e64a828c27034e31bc19785212205086e88a8633103d06ce02181b300de04fc1584219872a05a43a142118c520c9427e4207840e2e445c783d31b8d02ae5be8eff015653fc28d9073004e016c24e81e70d1a177c5808b7b01260c0c40988170da21e0c8dd837511be186a104ceff0165081e6d28b8c840330c48158ac283f7145c9fe40978126203431f875701c2090404b83250c5a1f9c2e681fb0b120f4c12581b9063246dca9d865d2752046c2af85dd186230cc44f8c3a83f7024c406875701c2090404b83250c5a18fc3f38097012620343ab80e1048246dca9d8fac83970a3411c4097aa76025c0fd81c30166024c40986d1101a1f2c40780270c7e4ea492391b90be223441008235085a428c10386851002072c5be8bf303725b0434c4207979e2c4c18f8bcc812f07ec0e18093101a1edc0138207012e08065f88cf70fe907ee0fd8093101a1edc103953b04022df4a704201840207eca9d8203812620343e5880b2156080c1024207982203ec603420581262034013863f0fce35acb7142038bba2fc45f980b117f50806a9d81fb0126205c3c1851127fa080448589051266380445942018166092c0dc865d023607ac44241ffa3e211ba0fdc5fb0072197411f953b0be2175414c833d1a9d06e61269505016505ee013817b05f2178c3a581b882ff177c0bf80e08083177c31f8041012620343a487e703f3177c0fc828301c2090415241f9804e188c13b8d1081fb08b4311862d2335003600680fc83e7003494041d9801a1b220ebc00d03f5033e00680ce83ab00343cc41d3801a1bda0c9c00d0d8905c62e6858922b205c49d485cd2a7619741e983d907be13fc4429181032625b4a5796ef1b0a178c1318129025a20acb3e81d31ffe3b4c47e90f30cf21a2c34696af072e234c6a9957b13e5074e32e8171004e45649d485cd03260f641ef8885230225b46c281292cfa13fca788d530015064e32e915909fe0f640b893a907be22148c084bb07a6090401385cd2a760ff4868819320820d146cc8f151e5a4e6c110417183a617340b8858a832704a4b3e97010326002a0b8c5cd2dde00ac6d7896d2a7619749d48589121a045c0f583af115e21e408d8129025a59f422183ff1e223d74756963523e205c414988251c71074e2e6906707fa16220bec17d17420c0c58841b98372175a0d4cf4f200e0d8c80b41838a8a060a04ac5dd0c86128c04a4177a33a44340cd8f27260904f65dd85df027a16fc2c582411b6e313a09ec301008a2d82083c4a30bbe3784403808b0bc6077c120826a818f1b4480640bf817e229a057c359071a041a00dc0f102ee031c09e801b04aa06a200dc13d003602bc059824103a6009c332880d10261d5c36891b700de30ac597831f1869074e0e98432835306a40b384332a76074e2e6855e8353171c0d4416781c209040e740af827a1acc16c80e102ce09041f781cf0b7e171c2e080af16cd073e330880d0eae46dc0e741d181ae036444041cd8bba56da0e5c5dd29b5006e0e5813d03a201bc0708241039a2cbc2e3894307322b2412a8c3f186a199c00d87390c8a568a0e8c13d01c209048db8db70ebe))))) (q (q (q (ReplayFast.packedGroup 6 0x4efc574820681fb08540e785dd03e60c6c1bd80fd1cfa1d640a082411ada32fa0f9d20f1869073e3218681042a05ec3f3877b10c22cba07bc1c300de2bcc18d8cd100860b341e980f682cf0c0c54a404b8d26006a024c167009642540248093013e03c4340880f1ba6276c5c1404b80964254024809f01e21a04049880f1ba607ec0e7933d17e5073e84a8049009607ec0598241013e03c43238027039d012e0f990950092024c406875703862bcc037970f009507ce0b381f284bf0f2c6244167a12a012404f80f10c8e009c0b341f3a12a012404f81f301e10976aca970e842304e409f8ae08093012460b8c5506363a2c1048af5198250d42ee81fb195101266728c5504122bd402480f102123352104c01b16d22f0c2ef8dd31072440460b96b718a9081e0a08cc08403177c2ee8ba683e70f2c60441d18d0259ea023c6470ffa55043fb86cf0bda011c14a872e82c3058400341bf808653f40e1418d804e172204dc1bf0135062614596d7058505ee1bd923682b304ec6d5404585fe01120aac0f902ea07ca07ecf351cd620d2055c37b0ec23cd2038d06d00e22622020c24502f500ee32185dd1f9e022a012c03b0126205c3c1880d0eae00940708241008246dc05580fd00862b144308b2a81fb03841208041012620343ab803b064a18a4319832b004a3a148db88150fca1f2c3db80272752050c0a0810d02fe177455084cb040206e40d381cf158e148409440ab80820384120809f007601f4049880d0eae46dc04f8ac08083025c04988170f0620343e593a90076009404f81c3008202ac0dc80fd179a2fa455786850c9207345ef81a717ca36ec5f140fd8076024c40b8783004a070c40a87e5101a18fc07e8b13151251a410a950d274d03f601d809f0126205c3c180250386010405581b901c2090440a87e510261b4439f880d0f961edc01393a9063e3e1c181821505022acc55881a7156e524c01f81290a422ad2055cb0116f6218454f40a583864a3c037403b812620343db865b007609549d486df014a02ac104858f110a0f4ca4a863c815700ec12a86df2752024c4068757004e090477d843d01fa055418c8885064a02aa0aac03b013e024c4068027004a090412a8efb087a03f42ef80a50eae043440a87e510261b443e587b70e9206ec32d863d09761334265813107a605548db8b831b8e06220aac5df04aa081a052c09f00fa024c40986d1101a1d5c3a4863f014a1a143f385df03422dfa052c25d171900ee012865b014a02cc0aa8241012620343ab863f007601740fc825e80774ea404f8093101a1d5c120810d102a1f94409873f0f961edc013824d0496056458b8bdf06060a0401d88bb0236054c34f83211dbd00ee5f993bb292600ecaf1812882b3024c40a87e5101a1f2c3db87572a6646dc19281430c660c64265811b186a39b40944155812620343ab802501660904086865b0bba024c40a87e510261b4401384a3299a1b04806843b0a3e178c1798393072a175c353937121de08d415b868b089a098a094c55d042249da052c093101a1d5c05286850c5a2f440ac8324814b024c40687570c7e1f9c040968102b246da040c5dd17dd0096012808106e24e8c4f1803903a226ca040c093101a009401c863f014a45ec3f3808116f90296012805d01034ea44d984b5014a4c1a012c09f004a1acc04083732165020604080b3004a024c4068027048200e45be80fc8103009402ec05d0166090431f8757064a07e431687e6804b1acc01c865b004e024c4068129004a1aac28f8081016609043e580fd0bba2ac45e78bf12e222fca012d3a90049020605982410eae46dc10085dd01f900964d980d9025202cc1208093101a1d5c35980390cb6009496982b70bb20f9c0b092991a9e0c641968325031a354c00b4025936604a405982410072197c201809f0d66196c76e8093101a1d5c4f18027012e0584040802506be055473a8319064a03f42ee8ab08103138c04089c88253278c35980390cb6145c9d489b301ae12d405390cf1e0a0f1c04b90b32a0e39ec74882b5208218f42eb812905c20d5207ec63f0fce03f48bd4211894241520c4cab517c61bac0fa8b8082d30504b2e414b8bba0f0a0a3c147038504be0a585d481d3054400482e31525027e097809f275240ea04fc12f06da238c0b480b30d6a4ecc1c6809f0cbe12b48748735076e49d41578ef10bb216242b584e901d105a69d9838d0cb61ad4097836d013e025c256857701b60edc7489507055e05a46ca9040825f062404f865f0142009c04993b32982203428f85f92a0e1d5c3e582411df64bac9c7842d0422129418c832522f604bc33184ef0bbe2eaa0c4c09f0cb602cc6f98eeb228e0622131c1e32812079a130c6ab09361aa2069c3090616151c1c8409f81a6027c1ab898b1b42024c4068757012e009c05982410c7e560410881f92b6e03f49d3883719fd07e65be91b71f59027e35a81330072197c27480e1048200e40698261013e009c049865b2766203440a851f09ee1d5c3f2863d042610c418c855d1b920ca42518ab0813f038412080d303f2098c78c87450c921704647809f2366080204fc09f156204ec5f742638d0e1a1474283bc83f3287c12080a10e8a3a8432485c10cc63a143a293ff101a1d2404f82e305fe07e2130d0e704c202843a28ea10c92) (ReplayFast.packedGroup 6 0xa478280a716c904ce099801a82cf142400d41658d6650620aac2fb045d053631f87e71ad65b9209acc4523ca3012097c20f02720532093c64310390496223806080330064b73411b85a20b6c13d41058c864eba080c2e31f1500e601c8547030503f607e920f020209045f18c650bba08f2080c41d01fb2f8c07e8ad318fa55f403e40fd98fa18fc07e880f0202041463f868104aa276c5cd4105804a31f2080cc6518fa009463f95770d02073207ecc7d004a275203bd1b721d6090403b40f18072006a074d06f0035038e1f68ac5027e2ab2061c1c3157a2f6c6dd8c0e813f184c8114041827e00de8ae95688023144c00d4001803605c40088001087e35da000c041002200940e3865b0d6a162c9d4809f1182061418781e9046e0004812963b006d027e008865b022e4ea401783af023500462c480410d16045c2c593a9013e175c2ea8235087e21e406186bd005203c42eb858b26e64ea49b880ed056e059400840298a8606bc07140118b16175c15b82351ae216241d3815100223a540748009081a2d6a008c151082a100400880288187027c2eb858b01864dcc1d840f1a7ea093a061d3a90b12162c04f85d7046a21e408b80510baa10fc020868b05d2142c9b886bb1ae209440718153206e0494a7884e9025e00a204fc09f0d1649fc9b2810101e241da04fc58907b23a9c34580c3013e1aec07e8101887e126c28640fd8b1606142ff80e71ffa36e204fc0c31d7a162404f80410d1a1a2c35e8cf30a7e21cc07e85710c5e078a07ec58b00821a3404f957b071e20140808e75004e07a40d48acc8187162c0c28ebd0b12027c020868d0d1603c483b843f0ba63b642ff90c72066039c0c480c30d7a1a3434583d325d606c400080fd0822119474a96e9026205b40829011204a38e49118dae820b041480d8e2d1f1e401c80b90230b36120c07981ef05cd041658381e91a7e0eec2ce40fd8d1a1a2c2bf96e8818703c434580c281e3162c9d486370c76141c39e9634818741dc21f90c70761030621f8fe0813f045c2c593a9087a357c11c823500a24c7c24d869f11710126346868b23e2078c0a8404182e243cc34581170b164ea402085d912b241da020c58b030a010431b867d09ce3292020c589008210542d44041887e483c879868d043e045c2c4858b008254f486e80150cd64202020ce9d1119006e02090950082174400d804918f20694327809f190214a40608ff71f0626f48448a5310620f4c24e84e70f8a0c5c21040c18082012400d85e30bca320ca9d85f32a3d012602480410cae3b4c09a80c1241e006c0938bff03862fcc3408641042e17740bd8bd48177138433d40498082195c060804880970dec17a40498186012402580f10d02041412a80bb194e17740208ed314f2010cac68cd0817703c4024825500823b4c05d8a6514ba177407e40bb8082012412a86810c86085c05d905d109a3272082c0f100822efc7698a21175a41745db40c38096027c2ef80f10186010476986810176087409f8a7901fb003453740c38ba2010204fc27d0081011e1bd80472a850106024804101fa024c406875704aa02cc12080c3013e2f948db8c2a818703f4049880d0eae012412a80b30482030c58e91b7165d030e07e804904aa059c07e80b30482024c4068757064a46dc31686292cf630d2020c0fd012620343ab809f020a01045c18b0d018601545c191b71721030e07e8093102e1e0c04f8b9d073a3e1c0f788ed10261b4439f880d0eae009c02481bb01662e9c1008241063e187430b832b0502127c16e8154808303f404988130da220343a480270082030c059824103e9030e07e80c30083027c07e8be500822cea061c09310261b444068749004e01540fa409f813e2f54061817f01f9030e0f28b91013f03f404f80f103ca030c01391bf10261b44406874901c2090458e80711705030e07e802701fa027c06180f083cb03f402482550166090404f80f1069207948df88130da208143fb8c3500de1b043fa85e507a64f7c629420590261b44024825501e2070c5f984a30fea1774ae883d327be30520f2c04901fa095405982410b8e2d2458e85af165d073e2df93ae81fb03f465485dd16d2305c62a8e8b1ba60824024837101fa32a401d8ce50a3259cc9328c85028a03c207ec04904aa2f0c2ef801b2a0e54ec4678b690482071c2df82ff0bca185c3fc875718aa46dc60b40f78cba22bcb3e812d03c901260e7804918aa073c60b8af5040e43ac3ae8cd50f7a44d466040498092531407b404981fa012407b81cf0696002a0e7c1cf040a024c01280f103e60dec56441cf840a024c0e7802501e226d461f957d039d0816049880d0f6e073c0248ad500fa542c63c41f38d0218fc406880b102e1f9c855878314d223120e7c04917ca059e01280f1040a01341bd8bd481fb03f410881ce81fb07cc07b855902ce0fe455b820f01f907ce0248ad517ca04e40e7c16701ee15641fc80e1048255a20b3c0f702ce05b4024834a82cf305c00d8049190a2bd409c820f1cfa315207ecf0f163903de07b804901fa2f9456a8c2b02ce03c40128c850442050412c8c7882cf03dc07e804918562b540848c7881fb03dc07e8ab717aa3024084801a81fb03dc07e8ac900362bac0b389f681fb006c10a80fd039e097c62a41cf86360dec73e87590482)) (q (ReplayFast.packedGroup 6 0x30e2060c015172d02ce00a8c44816300544aa4097802a309204ac01515ad024e00a8acc810300545994077802a2bfa038c015169501a600a8bba80cb00545b0405d802a2e1a02dc015161d015e00a8abc80a300545914049802a2d02023c01515dd010600a8b56806f0054573402790022074880919d00ed009609f91e480434c5c00d4015802a00840128037180e024c40590ab10261b4404b8c03004e2f44024825517de02042f294f91e6a5744360851f00fa1274adf81c28043010401b8049002a09540598241012e011c01387f71886014403783492d02008403e40518082009404b80272b62204c36880370092005412a80b304821fdc618904f1885013616c8042808300dc00a804904aa02cc1208025012e011c2e395b1101a1d5cb4d40378092005412a80b3048200940dd8047004e024c40688130eae1b44028810d009a46dc01b80411876255c02e404d802a024c406875700920954059824100a2043440a87e5101642ac40986d10e7e1edc3d18027049606e41498025012e011c02b804d00b624b45fd86c1201a5334a2385e313be046c182851f03e217540a981d5085a006c37192f325be4eea02dc015012620343ab804904aa02cc1208051021a092c0dc80d129f2037c00d405780ca0c7c3608be90bca2fb2028c093101642ac4068027002a012412a8025012e0d240348093101a1d5c024801504aa02cc1208349004a15c415b851906e253240f340378126203400a8757009209540598241021a00dc098824b03720dc401280d10036375c0a980c10aa9013600a80490692009404b8c2303860344116801a80430c0c0af4015804a012404b93a901c20fd4026851b108210dc975802106de01448e681e723e20054073914303c101461b786350e0e03b41c496d71345008604b80e125d60094026884100920144010805b00ae39bc073914303b9014604b80e125d6009402688412a2a006c1fa8437085a09047de8093101642ac40687cb0eae009c32f863f22ce175c00a85e305e2039c2ab95eb2ce204348518e6301fa3c345de404d804a0132024c097004a0124059824100a2011c6ed8071153256c44068757236e08c40e88ac280e3009404b8ddb0092014402380250166090431f93c105f220343ab91b704620cac3408141267a30c202ec31f0e710126028809701c2233c1ee82410b7e0094113801b00ba56c44068757236e01bc02480d10a4653e4621405d81c2017401283dd044e233c2df824100a2025c1d482b72b62175c40685e30eae46dc118832b22925a2c0a0899e80a3009404b804709fa01440388bdd1f7e2fea038c05100e201741b6802504061cc40e1809709fa024c40a87e5101642ac0238681012a59ec5f840958a52585ca668bf680a301740388025012620343e58097108a07ec00d87010386014406894f9180501c60128093101642ac40687cb004e025c0348845003601c455f8bdd180e066c977842d047501c640590ab101a1f2c05880fd17a60dec0f9406980ca17740a6406597ee2fec5e78f3517bd0176012805d0192025402385c7012e56c440590ab10261b4440687cb0e9203844228241003601c40588b8080bb032404a805d0732011c2e380972b62204c36887ed0e7e20343ab874901c22114120801b0fee01c4192832b0c62287c0b68b950b8e54e4a7c85e50b4207f429a853300ca01a4129838323fe033c1828281285e186a064c0950c8e1a0402385c7012e56c440986d1101a1d24059824101921fdc038967b1715032602380950b8e032204ac0470b8e025cad888130da220343ab874901c20904038809480bb011c2e380972b62204c368880d0eae1d24070824100e2017404acaab17120cac0a08bb480bb011c2e380972b6220343a488130da2038412080710eae53842ee805d16fa2a9419581410bf90176a7085dd008e171c04b95b1101a1d2440986d101c209040388757108a006c11d842d00ba2dec5cc95251545017640b878310261cfc40687cb008e171c04b91bb1f0e0c0c1be802d050203e402e85e50d2a49dc5d8405d901642ac40986d12292398c30d853503ae49b2026c093101a1d5c059824103f2009c02e814c80932b3cabe8c46808f011c0248095008e2a2cabe8b2a8093012412a80251ade009c33391c3101a1d5c02385df01c246a45814049816609040138025008e199c4068757236e2ca459a85dd2b05011e0128d6f164a191c02381cd162d011e0238a89004a35bc12a82231601011e5898b1b008e00940848b24808f024c406880b0f6e1f2c8558049012e00946b7804716322c6c5908b25191e43c405880e9162d011e049880d0eae01240238a8b00b20132023c047012620343ab87b7065643ac1208b2b2a52538a023c0251ade024c40687570092052431f880f13b6009c0a0933d16562d645848b45008e07ec03e414983862a5c0b18212809b012454480b306222a3a024c1830692013412a8371030614649328093101e009c31f8049003625e458b8b4d166e011c5944049809a0dc40c1851924ca0954059824d04963994024904110f20f42024c8bb06e214649328321035a05242b8804903c101360128d6f0c7e024c40788010bbe2c14588923d0099060e0e18093101a1d5c0d0806e82ff070c2a98bf082f70dfc1c08bcc80a32afc5ee8dbb182100a600f843d00a2) (q (ReplayFast.packedGroup 6 0x7ec17282db007202b44b493a90aa2062406a8866815b00e42c5840f0b1d00e616d82e503f60db4b3980ad00720b842c783fb0ba900e6056836d01b60afc32d93b301a600e206dc36d015a395c17283090d7602b487282db05ca163c06a854708be22e2069c0ad06da0c2c13f82c703f659cc96986bb050a0d5c199800b02a206546ab40ad81a602b417286bb0afa036c14740ad85ca59cc1b681fb05c21aec1c7826d26e60a141db83350159034e32d80f105be090406293b3065608743aa910d2752034a172c4af05ce0b940ca857885cf15142498ae485cb03640fd836d2ce64ecc1c7950100520a0c11781fb06da031435d82410e2a0cac3aa875f076e46741ba928f2cf20322171d0411c19036e17180d581aa036cb39836d03f64ecc17086bb071e1754765852f0062383438a838a85c759cc1b681fb27660b8435d93a927ea0b8c18480ed04fe0cd414242e383f61aec9d485d527ea0c2429780ed2afe09fc196828485c321cc1c742dface60926a8080c2840b03142ef8197834a03044c280688323177c060415b8bbe046a089c097028201da062c34902b6089c35d8dd909c6056c0628349006e04c41ab8191032e4b449698e10818b0d240ad86bb044e37642718113018a0d5c1a4813103221b349688e74818b0d240ad80c50d76089c6ec8113047a015c0d88093048a0922089c64102b60d2408980c281a703c41b686bb0a3e151427780d3085a3ebc1db41138226056c1a481fb028206c42ee8227040a190441c82e500ed044e0a086412202056c1a481fb036217740628227040a0db435d82df048245640e385c305ca0d5c089835d00ed0b7e8db809285b71aec14790e4818b03140dc40e381c6044216bc18302a6091402042d19e1605bc7d042cfa0c213b47ac42cd9f86018a108c21101a2148406f42c58556004475a82af02ce00bc6a8414b818601740a582c31e56052c1ba8337012e0dec0c242c38d021a0c078809684731deca3c805c8297052c0c2401b80220aac00d414b80ae030c02e81a70d0a4e9c344877b0e461a140e18215034e02140eb83a10602356c1b192fc8187015c0d38029030a030c0d093a70ef6052c11c8685034e08244d9833706ea13ec77b8016829700a401e81d700ae061434280c303424684886851f0296070c078819b1a9607d211cc2390385030e01e8185034e030c9d387e103ae00a49d980f12422070a061c029041240ec0c28685034e207488680c2807b0614342802900ae069c40e910d007a439c008818303364f749b6403d830a069c01e8057274e1dec0e181a10473085411c403d8052061402b81a70412145c35980f103ea130469e851f0cb6278c01e88890af90aee275851c856b13ac26442b189d6450a00dc50d00350abe287801a855710f400d41ab8356006a154c441003506be0d7801a854f152c00d42a589f2006a151c4c500350a66263801a8523145400d428f8a22006a001c0e700050a1e35883e484ff036414840dd915e1dca001c0dd000509ae3208c96848f0c8441542399f0e01420a5c215029503ee0fa80fb030500a611c8185012e069ca8080290a224ff412340298052075c04b9501034e070c2518c9303e908e6a80801b012e1a040d388230fa208e42f185d5085a55940fa42478342051402842398036069ca808c9703e900a612a8057012e0614014826b038500a612a8209030a541402b809703f600a40d082870035069e1048297037608e42ee81d72a0a069c04b827f051e00a40e141a784120a5c0dd85dd03ae08e4a8281a70036060c25f8247053213d406182a1885a372a14cc1f5052e06ec0c185dd03ae08e41049505034e006c3e687cb0f721f849f0800b0532070c28b88f0853307d414c81a1052e0854b1e42998bba075c11c8209030a541414b81bb06da07ec0e1827f012e069c00d81832316238c005429780ae08e42ee825503ad0a3e00d81850bba08e40eb827f04aa070c02b81fb03420a1e1bd833903e900a628b843d108a10e4897802884ff08e40c2825504fd0216a8080850b7e233a042c2930472061434295070482021402842818946075a13fc05704d704240fa40b580ae018c0d08215016a58b470a41cb848a058a014c1cb005200d2133c04b0125098e0f2879f03ad06b60d6801a84bf1dec30291d6802b005496b4135802a04d2061c0150185051e00a814680c700540314251802a5ae209ec0150279031600a80c480170054005424f802a0fa2123c0150835055e00a81568243005409040ff802a03fa11ec0151bb9071e00a81c6847700548464239802a3bb211bc015199908d600a8f648463005478a422f802a3cb20f4c01503d108b600a8d90844f00548454223802a091a110c0152acd087e00a96b4843b0054ad44211802a56e2107c015131d082600a892a840f00544524205802a22aa101c01513a5080600a8cba83fb005462741f9802a336a0fac015181d07ce00a8c2e83e3005464441e5802a32620f1c0151751075e00a8bf883ab005465141d1802a31a20e6c015195906e600a8a9a8363005456f41a9802a2be20d2c0151551068600a8bea830b00545ed4183802a30120b1c01516dd057e00a8b7682a700545d9414d802a2f1a0a4c015173d046e00a8bca81d3005465940e1802a318206fc01519c5034600a8cee819f005466740c9802a) (ReplayFast.packedGroup 6 0x13040d481472205016e16f81c28067016c019807f003e03bc07880c521d61d6c3aa875d03be1b4488687212372071c1a494c12766178c28f8061032e109c0dc804705fe09142e196392b76112415640618362076c0ea4033838603141a480630065016e02d805d03ae08240e181a10602007c02283731366035c4f1830f00ce0184078868501de036c26085bf01e21acc48088670b023ba41af8d272a02147c092901880b7016c03fc14d0396007c0778db680cf03c4359858b0b123bec1fd807f0a8a4fe202dc01f00b6019c024c2250091019e077805b0c86007c3428db7048208ec2c5816500cd016e00f868501de05240f181651b6e09042c585bf020a016a022c6b300c21a42019c65b016e058200fc01f01de03240c280c101020bfc1228033038e170c04585c30089022e341862d01e20c9403780c70eb500ce0c280c10102091417f86430be2175c050828303e6072431690b680630a64460401f816200c481d80ef003e00c405990e705760614321919f0f7257fc145403181de061400f803100de1acc16c82848063061432180ef003e032434181f30162128c05a808b01320204126824b050253cc1b885c31b0a0eac0e390b1115d007e07880ef275203240c2806f0102128c321801f006600c415488d10baa071c70685e30b86090436087f90eae57d49d8401fa752063c2ec828d003e0b8a0c7c0f100de4ea40c7801f803e0a64086418f885a03242518081275203bc820858f0b160f4c2df84550f521ffc18f86c1229a07ca077c25f0bba03ba054c371015103be0778231034e4ea40f2826d031e09fc0988141038a088c054c45b2bee079c0d681ab1f2602a42ea8ecb055200d213fc1e50512069a136c1e501de08c40d390e704fe0a440d840ef834e177407781b104da097a077c5dd03ca0a3c0c78231034e097c18d85dd052a4404077819908b604c41444295851e08c41b881a704be0c6c25f818f21d646dc098824103c2163c0cc83d301de1ee4265428f834e097c18d85dd03ca4ef4145c98b00150a2612c81d484ff0c6c3429435028209642ee81d4842317740e641138022439a06fc0cf01be044c89a41c583ca05040d841c19c6e3d640e08ea882cb11142f185d50bae1acc32d81650d4e0d0c74d4085810a017207dc27f034e540440087b900a203eca7985c3038d02d60c78061016a07440d081f10c8607140458fcf03e5071634281f2820f201c04587a70482115c7948288816b018404781c503ae070c13f8249016e017403180b5060233ec67e8106838b01840c7808f038a1a1418d8211286a08d20e2c08f00c2024c06480b300de128ca4881fc80c301840e2828f031e023c142c0990503024c0a080b28133540434188010f721a243af832b0482163c04c80b280c30a3c3419501031e023c06181a10296087402e80630a3e0c04a618f2900c10716a80828f031e023c0e280570342052c130c21d1b81071614786832a02063c047868f04c202546db82410b1616fc14081a51e56071478642819b6e09042c585bf05ea0dd40b285e3020a06e2130c28f0d0654040c7881d043a05da0c7c08f031e069c12f8261051e17740d8826d821e0792130c1a70d0e084411a970f0eae1dec2ee81cd10c201c2086c65b021908460d4803b03610436442863c814b49dc279819b006d023e0dd82910a360294068810d052e097c0c7808f0bae17642fb842d07f6163c12091b7043a49aa0c7c5dd03a1023e08680d10a361a2c32d851903760a5c118828304be08441ba828b052217740f281cd20ae002c0478241056e543c0cc81dd02624282047c2910d1e162c2c783d3124204c40478e25031d023e32d868b04c2023c59f818f8826063a12fc5dd0191084614886830a32146c947876522021ee48db8241042208d6021803b03c90846b04858e831f105c0c7410d81a2177428d80d1014a06ec0648297063603a40e8837b046215c4141928f2d1a1d8c12f40d18096146414886832a020294108823501a2112c0f840d1852214643419501014a012c1088235021a0344225806e81a31a0c1bd80d10076025a086c6830d121e0c347810d073a038404b815f05fa0bd408d4235aa02029414880b300fa033c1bd810c8423146414886832a021a243c188070da21a2c32d8211046a01f40218041053646ea11ac51905221a0c02582112a02207488680a524ee10b4468826d03e2058c11a94f284db1a0c22542118a320a443419501103a4434052804b042209b213fc281038509b62518042842349dc22395a080970a4434195010d121e0c40e919d0a361a3c34581d7019207446db8241009603a432d821105ea0dd435485e300e204142e19159038d084628d81d7019208ec6db404b9b6e0c6c347969523ae012c14a81e2821b1a0c40e90ab2332189c13640a584221464148851b014a073429081d4814b1774345851f0cb61aac1ba95010a320a44341868f014a043429081f100de0bd40e1410d85221a0c34781f503fa0bd407e40a58d061a243af881d233a09fc29081f1014a04340a68295218909fe0fa80fd00d20c042ed42118a320844148426d80c2236c34e4189812e070c6a681f481b7036c07e413d85460aa415740db827a07d206ad10d214601a2047c08f1bcd034e0e8830300e102b6167905a800f0904402800704620b3201cd67306da)))) (q (q (ReplayFast.packedGroup 6 0x842c7816705464102016c5dd004603bc07481e5007200640ea802d0baa2b942f18044805b17740ea8559054a0e14016404599ee26f2016c5dd01de03a412f81090362088c0f0813104b2069a011c039003215649d49505008a0134016801105561a442ea85d900ce00d414c816709361a7c011402d8072069c12a8019005a02340598281012601fc7d287b701c21f842ae94690a3e4ecc0f9408d803200b404695dd040200e400c802d011a57740d38255097e011c0bb8168811b00b401c81a704aa006421685d9050602343b4875d260a066c27680372c320f4c2c7824100c1023621685d9050600b40d380190fca157427693050eca440401c81a704aa022e02a8060805b00e40d38255093a0f74a83824100c21d743de807f005a10b472585d880ff02cc14093ba805b4ea401c81a700320954a83824100fe54ec0e380610eb61cfc308860d04f6094c01687570ef61d548ce910d094e12842ef831b014a1494291855b05a6074c1d2928b06c901fe12a80810372016c0204061a36e0a04195404da75200e40d380190d1a1a3c02683dd2a0e0af4233842d055611c424e95dc809b088c100805b03f9011612595068073069c2ef80c1063608c4026950704820c943aa90ab038e00e400c804520e6055a022c2310bbe056c1fa864d0bca0114a2982ab0ab61c0a026d53b0461011675780688073069c0c88045046200642ef803904823bec8db842d055603543aa4039aa0e08c200cc5df003200e4118814d0692069c02280330d663762022c5df029203040ad80450ec61dec0f491d6808b177c07f80c1251e056c14182770bbe03fc0a481e90fb6576201cc5dd04aa03bc10880e904be59cc0e8857106f60a0c01c928f034d00e60e8876300fd00669d4801900720db40d38045034e00e400c85dd03ca08440d882db021e0322022cfd5009900e600c85df029a03142ef80c1034e054c0d2825d00d1006600c82312a76177c00c814d038e177c11882c1034e1a1c06d80390236390c01940398ca21a4c2f288b9085a0aacab285332a8d00660d393a90072022c00c80610089016e02d810f0021022e2ee80e903ca097c0d881d12e1e1d5c03fc77b01a6475a030d3a900c2006428b807f0126025403b9507048208b44bd407fa752016c070808b0bb209dc2168141013254ac03f408ba752016c0a084bf011610b404c82410b1e0f4c267808d0f6902661958755011b4434ab281fc81174ea402d85d50bc601fc1e98e670b1d01fe0a084bf099e1ed43df90ab0ebe0c9c0fe86292b9d019e1ed8e672be5018628b9505055613442ea85d9051a016403081b7054600d2030c517053206bc0b38f05014e001202dd5052e1e043c3aa82ab233a1764141828d260a066402cc13d055e0a6401a4019819e01f401b80b3043e0c6c0208303237600643bd819b0ec60aac4dd96948073007c02d80f10a2e499410e8223007202cc0bb875500b100e6078801f02824eec3df875f0071016e00f93a9009b010c022c1f9002a06a4022806f097a1d7408787bd0556133c2ec83d3051a013414c82a305c5011600a8212806700cc005804500b6007c12a806300c21a1c06d4063a0e6007a030c02503f9016e01981fd0016011409f801f0636428487593b70eba0f4c3de95a50976013600882ab0b1e0b14081846e808b0804019c00b0c86007c01980450086013412a90730166054c03e86850bbe085cb24404d80660114274822702a208dc7444045801650c43df875f027e007c01cc055065500ce00f84b100660f749e5913d136500ce359801f0a2e12c42be851f01e21a0c3218227006607ec102824e8067089c359801f0a2e12c42be851f01e21a0c0058039006600dc03e8153025e1c840d14033803e00cc07840398d66007c28b84b10afa147c078821d1ace088c88180b300670a8459e401f8072007c342803301de5404022804d03ae060c0618057097a207c083823c807301140308037006603bc00f8685009a016ca80881d233a2004880865b00721ad4424884d0a3e1aac1ba83b480c300cc077801f0d0a0134022805b2a021f9c32d8039097a4e6c97b8ba280b707940e29342808b00e44c580ef2a02007c34287e70fc2016c02281d680b7002c00f805b01de009416b8db680b700cc026950100721ad400f80ef00b6002c03081d71a5e04ca030c02503ca34bc14890c080b7262c01c404d803e1a1401981f500760752025c1a5044a06e2022c03300724f74a664039808a03bc01c801f0d0a0c6c88a81c5009654044009101236e0794098943504c6002c120820f0476088c0ca81b52d3a5a940f082b10151011600f8039011a00ca01cc01f0d0a00cc2ac80fb034100ce02281c3007203bc00f91e5026201341018033016a02a4022801f038603bc00a91e4809b007c02281c30c8600e40e680330d0a468402681f9098202d40bb82230d2101360198039008a007c34281f10386190c0e691a1233a03bc8f281311b6e090402681c70d1a0bd41ba865b02c6007c34280ef0b8604142f1858f0baa3b54357404d803e070c18d80ef0be2175c141836b0e1e06640d480d108b50116359803305b209240198039008a088c00f80f10d0a03bc10e8177024d00e6019804d237200e2026c03300b61ad49d4836d003e07e44c9838d2766238c1db851f00160c24a1e82a7009a) (q (ReplayFast.packedGroup 6 0x5040288b71168652440c584a30482541c5a6404b96c600dc25e8a9d16862c943218057169a0954588817d0bbe35bc9cd86891e560f4c0254057800e2c942ee80751da6002202ac6112bf1012e3c194792a6a016200fc047006e001c025864300fa05440288043003e015409c8d071d063a2442886751d1a015c9078b4480af0c0c4308dc30ef61834ad64055806e001c321807d001221843bd87830eae1744907858b14b60904afa967880a309f4003404b806e001c03e8b190606011c00b8857008a1dfc3c08bef0da21f942ee80491b6a5994603899d1805012601b807d2c5e010a023ced3000d01169078006808300dcaba807c807b193432780ae807314842519618806f42540034033800e104c20c9026805b14bc056400f801e070a014c7ef0eee45ac3708257017a01ea013c05f2b99009600382b307a606ca00dc01b2d222a0200dc5330035008e1818a58803f01f405c815c8037148c53840198a42148c6084015907a16ca008d07920c1003600d82ab035621ec03680ec8017039c88d40078046005400f80970d0201440c1805d2a02004400c81f5097a009402b8839076600341f887b9038e031400584cf16ea0f4c003858c804b00441a4800daa02008c00a801f012e006441c87c503ea193c0c184bd03860624294800d2c9e009a00fc023002a021400f4023802a00a400a8011003e439ca80851b00790056008802d002a03041b68023050200944718032805b0054059801503fa0a4c00a8023050200b200ac64300321a1418d80370d121d7c19380230022031400a40378046006401b822723c900de01c816d0c860064011868510461ef418d8041006e0034a1a80468083008c06f4037806e0424100403980461a143218019103a443401c851f0022007c0208113014a05b4344875f10461ef41cc821d1a7a13c401b8207008e06740cf913521e24f6c90c915502860efc394819300c2090c0dc40418046012c011864300321a14344875f06360184a1a82d680734ecc00840238022018c0088025004659cc1178041003236dc12a8235027e002c12081310071010601281310022008cb39806f01c202cc0fe82511362032402294cd1d5e1f841e781c6804b006409a822f0435008e01180250236057c11280e0804b004406286430082009405980c1027e0ecc00581c706ae05c2012c041003208940a9814d004a00340344041803201040b18081004a00340324023845e008a022c06f09460322013d1350f7e4d0c3af86810c5a025c08d95d702bd008ea808019049d001eac080068023009c0088023044200648f281f280470044013864300320154011822f0d121d7c0304023803200440138023048201242c783d302320114090404980aa009c0088019045e012403b822304cd0156008804900aa1a1404940598c861a243af91b700cd0156008801f004e190c00c86890ebe022a024c027004600640a0821b02820d9a011c011004e00dc05986850046033c02483030081012634286430032176c6a1837500860cdc13080f0804f060c00880570342190400880190186052c02e851f0602012402a81f5097a009c02c95a70586028c0e1405980221904061823880ab1904061805d0032025c34095a70ef635fc0c240498c8200440a5851f003207d402480cb038501261619342804f08540e181bd0e7603c2011c07d002200dc00c95010246060a008c011003e008c00c80270236038404b822502bd009e0708027012d008e01186810032540402480c102a6017418d8087222a36dc3c1876b028601fa024d5010092004400f8019275201540598059038e07f434087e7105e514c28f85e504d6008446081cf010101661b8808f0ae217340f591591182045c15b80f680ab004400f808f00520dc402a804906f60c8a02ac0490046004404781d70192078c1bd837115e21dec8dd80708093008c008801f003205240f981a1004f4794098808f21821af4066819926220a0c2b840238046068402481f28047009c32180190d020c042ed837b043e008c1e9808107664f7c0e3402380321a0418085db06f6008c34081a30f7a190c00c86890ebe07da013c185030635fc3c186810032021a008c011045e0164a80802700aa068404b805d06f63caa02ac05500b101fe0a481552d2a051439740278022540402c8019004e00a202cc0b300220954060953b0c8203840e383b3010100460dd805903e6095405995010d260064060807f0d06004203fc301030a11143f38f2b0ef651e4011806783de201c0ef8fc3216e0ab40a182d501e602741c3876d0dc5016602a82550109015602a80191b6d009e3428026809b0aac2ea85d90bc60a0c4b14045848a06e201cc58f0b160d5c20b8fca806b04b415a40118556176400883dd03fe541a016c18b04b20304011c24501010016a828011055601642ea85d900ce00d414c812b035e059c31e80050cb6276200cc0190bba008c07781e501d200b4291803907a6586430189bd03a900e62ee80ef01d2148c2c78241034e03242ee90a1236e050c3aa875d221a1ef43f28129292500b62ee802303aa00b42ee802301de03a40f28019097a14a401c83d3099626f43db8603266900e600c80390bba079402282a92752163c1209041034e00840e2818a808b177407780e92752175412f85e3021226f40d883d30522) (ReplayFast.packedGroup 6 0x4ea403e851f0a420244056800d0522430458340078002400c05c80290012001c02b401f800200a4004802b004200ba001c00101720184014801f012e05440808e8d0006086c6b24003a752183c3068e810006026c0584057800200a400481c316ba01d4021405580ae010a01ec30106062c0201cd60527bd0096112811080030004005808a800301740004011968e430c585400182e201640428011001602d4012803d00723cc402280011a5e298201cc025007a0154603800b016a0114009800117f60f4c01c40558c86015400580b5008a00046978c9a80ab015403dc0750bba011403d4055a8621edc3f087bf0f06210c02a8074804b00440128a808023002c05a803d004601649d480130b1600041d7840d20f214cc8f9801120d24e4c04f403d807a33743408a710386010c007821b0bba011464f403d805e00f453b8c11042e32f4049c0eb0ef63e1c025403d807a02bc017800b016a1a2c34680c3002e030404980ab022103062f280c10169030e005802f042e02d401e80af0bca03063818000817f1f84041d5f90c22210a01bd267006e020a02cc0590016419a02cc5bf0046016205ec6850c5a2cb4595958b162500de345868d07c1009601b8024817700dc0a74007a002001a05ccdb5000d02de1068006816b273c00340b38432001a058c0bf000d02b613480068153217400340a78e86001a052c037207d028e01b925681433c8c003409d806e10a204dc037239d026601b874c812f00dc5464095806e2b62049c03714a10246a748006811f23f4003408dac62001a045d0f3000d021e8888006810b139c00340818cee001a03fc671000d01f6358800680f700dc6354079806e219203bc03700f901ce01b8bde80e300dc557406f806e2932036c03713d901ae01b8a5480d300dc52c4067806e2fa2032c03717d9018e01b830e80c319d400340598cfa001a029c03716f5013e01b8a1a807f19cc003402b806e2c9a014c35b000d008601b82291629000e00580030022001c1ad86572cfa082a009c2b3000d002e2e880068007001c0c380070022002c1ad8ec300063a8c015800928be0084b32804f00c2147c0148013081210ba005c00b00b23b0a010c03700163b0c029804b00563a8c8e78007007e0084269855480a7001c01f851f1b6a014c030c04f1d863424685860f26864864021403f80163b0c01f805980b2012a01fc007009e0044ab08029065a0a1c0094029800e0cccab04021806e001c005804f1d8600446b08ea3005600a4025849b0932558419980128017014c003804f0042002c7618d0b002200ac307958d007d013e761804f00b300ac029c0031d4500ae137827904ea3a646aa802b1d25013e0038ec31a1600445a780031d46183c58d879f007f0d6c00440298c123b12001c037000e00fc32a85931d864ea4008830f1ac2162c4608003059207ac08b9373238a355474f8e7f00523a6419880dd1d620d6c6bc8031006a10bc1e08e78805309c41158029031900fe0038037007e355476193a9002235841e28d9f0cda13842738e9904e20ebc74380092c7635a42128eb71aba0ccc1e9859b1cf23ac45988b5520fa0d849db403f800e0044085858906b6014a010c007004209f402140339b2e001a00fc01f152100b600f89f0804300dc003801106b601f4010802d096e298a016c37b0221008601b807d0d26085c03588430fd21e0c7c3804080170044010800b006e001c1ad801700fa085c42180330fd1002e003801106b6005c01f8021005a001c01b802100220d6c00b804f00b203f43278529211212f42ae82dd0fc21f8c3db87c5226a13740bd816f00150166027837f06f60df4003801106b6005c42187e30f8a1f843db821717a6002e0038037002219d42ac86930c9e14a484490f120720f4c1f1842524ce3edc00594ad1f7238547ca80f503b1013e003801106b6005c02782171f69013e00380370ab21a4c07e852921123abc84785e317d2002c4ec85cf062a045201fc375004200fc25b8037002e01ac07e403f800e0d6c00840338f065b145e8402f806e03f2016c037096e3eac10b80fc804301440e1401b803e2aca008c00700e6001c00885d120c500460038021012216fc86686570b56006c0088031075e18f2011c657000d0086003802109ce417a010c007006e3d64019802d0012013c32b805d064200fc80f802302e200440178299001620b483080211f42047457d81bf1d5100be0038037064200bc32b826506a25a9cb44403f806e001c32b91cf23be091a019c007006e00b400490f321960164019841f052636a401f8fa101f201e436c86e500c2407c1069257013638da030c007219643cc20f8da90b9e56d41398fc504663f4a027c05d002200dc02e802d00b204440048fa1009e369c56c806106060dec80f81ed2099018601b89ed02122952027c371052258da00dc02d00b10046016801b002100b601b802d1b5205b47d081751336417c754811d252a4734962804f150641347e98e370376473c80f82730ea1013e0168da902da05447d081751d5100b682f800700ba05b420a841f21e601841688ea9009e3564aa8815122d2047c06c84b313b200b40104061806e01740b692671f4205e46ae8ea903ba07040078217029d017605d800680b300dc09b90ba80af1384003404b96b22d8c01b8b250096))) (q (ReplayFast.packedGroup 5 0x8684e816f129d00563408217129e2e04795864117f9004e5c48c0700ca012c2ef95ed0ef603941e98012800f000c01f81c3000e019402583030056128c12a8bfa800f00fc0e1801504aa001a00ac4b7005e00ac1818b1a800f128c003905917e1000601a816d0006000404781c3002a085c00e8641004e00845e98c110ef61de4342837b1e661edc855884d099a05fc31386330099009e8939135009620843df401d980e2f441658bfc802b00d40b68001011e070c00e800300ca00f4020801501023b2401b816d005e00a48fe8d8c802b01dc04781c3004e00bc7fb85e30bca019c86085d521860054148404180ee0a74017403d838601dc0218070803b00d40018023011e007403b802f00a601942ef829e803b070c10b801d180e2e24608940d28f1007601e81c3042e00741a08bfc803b1a043209127003a2e0201ac035008201da021c159005d01062c4858b07a60904a774035808a00fc020803500621a04021825b0bba327a021c803077609040c04041806a00fc02140358062000c02080310d0203ac3bd80348083085c73e8217187a14a44a794650606010201ac79f01d602fa018c003006200d45ac8303008a326c01f804300925204afc403f8046023a01ac031000600d40b68001011d00d601a8cdd042e024a01ac0eb0fc21dec03a85dd010601146574031800601dc03d802e805b0aacb1a40298052009c29490988057085c1d1884280030294000402980fe0002013c03f0001004603b80112b8900860178f871635007e0448016803b177cae24011ac2a01da006c001000600a455380e302760dec05d400380060232003c4a300e5000e00080610b1601140008011001a00a400e93a908560f2412083d3000601840188035003e00840038017022246dc3ad875d0da21ef43f2949300aa01dc0548a5a804302dc05181dc800f0004006802907fa00740088061275223046bc842b082a001c001401f8002003405c802907fa00740088061275223046bc8031085612ec120841507a6000c03e82bb0d220ae400f8007800e05ca00fc0010052005c088954f0059007602f83d927520432008c001048200a400683d30006008c01392eb003a12ec31d842b068a02cc053816b06ea0f7400880010052005c0888f31143a027434291b70eba1ef426590c500ed00460008061001a105403181730005003600080610b11001e0008331010e0bbc8e5938e800700040148009017202f4001801f000e177c2ee8011001a070c12d8042801b17742ef800d0041004603e8010804300040148009042e51942b087e10042028458b80eb16890086000802900122c040759612801b) (q (ReplayFast.packedGroup 4 0x5bac00485dd14c2095400289fd1a520442004c0030002001c006800f150229b479880090606004440395c50da2025412a8a61063e170c53b8a85097a00e2008c0010d0a0442007c017144a0094004400d8002002400380170b1609042558110800f001c001800100d201dc00b8111001a00bc25e8033013208fa006c07900ee0034037825500b601b2006c06b0d0200ea003c001009e177c00180690d023cc400b86890ebe0024122801e8003008c04780110002001c09f8077001e085c00686810c8605b40098303020209544268b44802700440008007027e01dc0078217001a1a04321816d2b8a1774009810104aa2d12009c00d000e000409f807702da162c12084ab01c6095461840118002001c09f8077001e085c00686810c86004402285fc801b00c4003c0070002004c006801a8027000c01f81c30026007403b40138006001c01f81c30026008c00a80650a523fdc32785e30bca019c2d983e325ea40ba00ac6410006001c01f81c30026085c010804b002a0c0c00c9464804300fc0e184bd000e008c2948ff70c9e0dec89585e30bca1f8c5ec87c52ca2136a00ac00317ba1a144268bfb04aa00b2009cc11005e0dec5e940078006000401f81c302da001c553801b0276008455a40078006000401f80070026070c00a8077005e) (ReplayFast.packedGroup 0 0x2c0238051000e000c0008017001a29b443f8a81001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38603 : (runProg 6 (evenMask 217) (s38603,get4 s38603 0) p38603).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h56 h64 h80 h84 h90 h91 h93 h100 h106 h107 h114 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s38603 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3833,(R Z7629 u44 44),(R u1 Z3 1)⟩,⟨(R u71 Z745 71),(R (R Z4752 u84 84) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1848 100),(R (R Z5375 u90 90) u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u56 Z2879 56),Z6926,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u100 Z185 100),(R Z4050 u84 84),(R Z7829 u44 44),(R u100 Z185 100)⟩,⟨(R Z996 u28 28),Z4888,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1993 7),Z5625,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7071 u80 80),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4258 u90 90) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1197 56),(R (R Z5057 u84 84) u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2332,Z6089,Z2332,Z2332⟩,⟨Z3425,Z7243,Z3425,Z3425⟩⟩,⟨⟨Z581,(R Z4519 u107 107),Z581,Z581⟩,⟨Z1569,(R (R Z5199 u90 90) u107 107),Z1569,Z1569⟩,⟨(R Z2506 u80 80),(R Z6790 u80 80),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3618,(R (R Z7413 u28 28) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3875,(R (R Z7693 u28 28) u44 44),(R u65 Z22 65)⟩,⟨Z782,Z4776,Z782,Z782⟩,⟨(R u100 Z1865 100),(R Z5410 u90 90),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2937 57),(R Z6972 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z271,Z4095,Z271,Z271⟩,⟨Z1095,(R Z4923 u93 93),Z1095,Z1095⟩,⟨(R u56 Z2038 56),(R Z5720 u107 107),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3254,(R Z7118 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u65 Z421 65),(R Z4294 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5083 u84 84) u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2402,(R Z6337 u80 80),Z2402,Z2402⟩,⟨Z3456,(R Z7287 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z620,(R Z4583 u106 106),Z620,Z620⟩,⟨(R (R Z1630 u30 30) u64 64),Z5246,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2634,(R Z6835 u44 44),Z2634,Z2634⟩,⟨Z3671,(R (R Z7448 u28 28) u80 80),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3947,Z7724,(R u1 Z40 1)⟩,⟨Z864,(R (R Z4817 u93 93) u107 107),Z864,Z864⟩,⟨(R u117 Z1914 117),(R (R Z5544 u93 93) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7006,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4150 u84 84) u106 106),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R Z1125 u118 118),(R Z4966 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u57 Z2095 57),(R Z5766 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3318,Z7164,Z3318,Z3318⟩⟩,⟨⟨Z459,(R (R Z4387 u93 93) u107 107),Z459,Z459⟩,⟨(R u91 Z1381 91),(R Z5125 u84 84),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2430,Z6719,Z2430,Z2430⟩,⟨Z3517,Z7326,Z3517,Z3517⟩⟩,⟨⟨Z657,Z4644,Z657,Z657⟩,⟨(R u1 Z1672 1),Z5287,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2671 56),(R Z6886 u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3716,(R (R Z7485 u44 44) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,Z3998,(R Z7760 u28 28),Z88⟩,⟨(R u91 Z958 91),Z4858,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1957,(R Z5586 u93 93),Z1957,Z1957⟩,⟨(R (R Z3092 u44 44) u64 64),Z7035,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4199 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z5013 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2285 100),(R Z5810 u107 107),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3359,(R Z7193 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z518 u27 27),Z4427,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1459,(R (R Z5163 u84 84) u107 107),Z1459,Z1459⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6751,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3589,Z7365,Z3589,Z3589⟩⟩,⟨⟨(R Z701 u80 80),Z4707,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u114 Z1757 114),(R (R Z5342 u90 90) u106 106),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u62 Z2792 62),Z6903,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3759,Z7586,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,Z7637,(R u1 Z7 1)⟩,⟨(R u71 Z751 71),(R (R Z4758 u84 84) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1853 100),(R (R Z5382 u90 90) u107 107),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2885 56),Z6930,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4058 u90 90),Z7835,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1049 u53 53),(R (R Z4905 u84 84) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u71 Z2007 71),Z5636,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z7078 u44 44) u80 80),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4263 u90 90),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1210,(R (R Z5063 u84 84) u106 106),Z1210,Z1210⟩,⟨(R Z2342 u125 125),Z6149,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3433,(R Z7251 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z588,Z4535,Z588,Z588⟩,⟨(R u91 Z1584 91),(R Z5207 u90 90),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),Z6795,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122)⟩,⟨Z3633,(R Z7420 u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,(R Z7701 u44 44),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R Z4786 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1869 100),(R (R Z5512 u93 93) u107 107),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2941 57),Z6979,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z290,Z4115,Z290,Z290⟩,⟨(R Z1100 u30 30),Z4935,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2052 u36 36),Z5730,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3259 u125 125),(R Z7132 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4307 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),(R (R Z5104 u84 84) u93 93),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2407,Z6515,Z2407,Z2407⟩,⟨Z3471,Z7292,Z3471,Z3471⟩⟩,⟨⟨Z626,(R Z4591 u107 107),Z626,Z626⟩,⟨Z1637,Z5266,Z1637,Z1637⟩,⟨Z2648,(R Z6843 u28 28),Z2648,Z2648⟩,⟨Z3677,(R Z7455 u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,Z7732,(R u1 Z44 1)⟩,⟨(R Z887 u50 50),(R Z4824 u93 93),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1928,(R (R Z5551 u93 93) u107 107),Z1928,Z1928⟩,⟨(R u57 Z3020 57),Z7019,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4162 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z4971 u93 93),Z1129,Z1129⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5773 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3323,(R Z7168 u44 44),Z3323,Z3323⟩⟩,⟨⟨Z467,(R Z4394 u93 93),Z467,Z467⟩,⟨(R u91 Z1387 91),(R Z5140 u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2441,Z6732,Z2441,Z2441⟩,⟨Z3528,Z7337,Z3528,Z3528⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4654,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),Z5305,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2690 u36 36) u50 50),Z6890,(R (R Z2690 u36 36) u50 50),(R (R Z2690 u36 36) u50 50)⟩,⟨Z3733,(R Z7497 u44 44),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R Z7766 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,(R Z4863 u106 106),Z973,Z973⟩,⟨(R Z1971 u118 118),Z5606,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z3102,Z7048,Z3102,Z3102⟩⟩,⟨⟨(R u71 Z331 71),(R Z4215 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5020 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2291 u106 106) u107 107),Z5830,(R (R Z2291 u106 106) u107 107),(R (R Z2291 u106 106) u107 107)⟩,⟨Z3376,(R Z7199 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u91 Z531 91),(R Z4434 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1471 u30 30),(R Z5170 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2481,Z6759,Z2481,Z2481⟩,⟨Z3595,(R Z7384 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z705,(R Z4735 u90 90),Z705,Z705⟩,⟨(R Z1787 u36 36),(R Z5347 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2832 56),Z6908,(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3764,(R Z7590 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7650 u28 28),(R u1 Z14 1)⟩,⟨Z771,(R Z4763 u84 84),Z771,Z771⟩,⟨(R u100 Z1857 100),(R (R Z5389 u90 90) u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u56 Z2894 56),(R (R Z6936 u28 28) u80 80),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4071,(R Z7844 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z4911 u84 84) u106 106),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),(R (R Z5708 u106 106) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7084,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4274 u90 90) u106 106),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5072 u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2377 126),(R Z6175 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,(R Z7255 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z595 u80 80),Z4551,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1589,(R Z5227 u93 93),Z1589,Z1589⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6807,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩,⟨Z3645,(R Z7437 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7713,(R u65 Z32 65)⟩,⟨(R u1 Z828 1),(R Z4791 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1894 u53 53),(R (R Z5532 u93 93) u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2946 57),Z6987,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z295,(R (R Z4127 u84 84) u90 90),Z295,Z295⟩,⟨Z1104,(R Z4941 u90 90),Z1104,Z1104⟩,⟨(R u100 Z2067 100),Z5745,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3291 126),Z7140,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z440,(R Z4311 u90 90),Z440,Z440⟩,⟨(R u91 Z1372 91),(R (R Z5110 u84 84) u93 93),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2412,Z6633,Z2412,Z2412⟩,⟨Z3495,(R (R Z7297 u28 28) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z646 u93 93),(R Z4603 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1653 u80 80),(R Z5272 u106 106),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2658,Z6853,Z2658,Z2658⟩,⟨Z3692,(R Z7471 u80 80),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R Z7739 u28 28),(R u65 Z64 65)⟩,⟨Z921,(R Z4829 u107 107),Z921,Z921⟩,⟨Z1937,(R Z5559 u93 93),Z1937,Z1937⟩,⟨(R u57 Z3032 57),Z7024,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4172 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z4981 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5789 u107 107),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3335,Z7177,Z3335,Z3335⟩⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z4414 u93 93),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u91 Z1391 91),(R (R Z5149 u84 84) u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2450 u107 107),Z6737,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3546,Z7347,Z3546,Z3546⟩⟩,⟨⟨Z684,Z4667,Z684,Z684⟩,⟨(R Z1706 u113 113),(R (R (R Z5330 u90 90) u93 93) u106 106),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 (R u100 Z2706 100) 114),Z6894,(R u114 (R u100 Z2706 100) 114),(R u114 (R u100 Z2706 100) 114)⟩,⟨Z3739,Z7520,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4018,(R Z7791 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R Z4869 u107 107),Z980,Z980⟩,⟨(R Z1976 u118 118),(R Z5610 u106 106),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3115,Z7054,Z3115,Z3115⟩⟩,⟨⟨(R u7 Z335 7),Z4226,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5028 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2318 u46 46),Z5868,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,Z7204,Z3384,Z3384⟩⟩,⟨⟨Z548,Z4442,Z548,Z548⟩,⟨(R u126 Z1546 126),(R Z5177 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2488,Z6767,Z2488,Z2488⟩,⟨Z3609,Z7390,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z714 7),(R Z4741 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R (R Z5364 u90 90) u107 107),Z1791,Z1791⟩,⟨(R u117 Z2862 117),Z6916,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3800,(R Z7594 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R Z7689 u28 28),(R u1 Z18 1)⟩,⟨Z778,(R Z4770 u93 93),Z778,Z778⟩,⟨(R u100 Z1861 100),(R Z5396 u90 90),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R (R u56 Z2902 56) u64 64),(R Z6945 u80 80),(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨Z267,(R Z4086 u107 107),(R Z7849 u44 44),Z267⟩,⟨Z1082,(R Z4916 u84 84),Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R Z5715 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3233 u64 64),Z7102,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4283 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R (R (R Z5078 u84 84) u90 90) u106 106),Z1235,Z1235⟩,⟨(R u126 Z2390 126),Z6273,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,Z7276,Z3451,Z3451⟩⟩,⟨⟨Z599,(R Z4562 u106 106),Z599,Z599⟩,⟨Z1606,(R Z5237 u106 106),Z1606,Z1606⟩,⟨Z2620,Z6816,Z2620,Z2620⟩,⟨Z3661,(R Z7441 u80 80),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3903 u84 84),Z7717,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),(R Z4798 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,(R Z5540 u93 93),Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R Z6999 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4136 u84 84) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1113,(R Z4945 u90 90),Z1113,Z1113⟩,⟨(R Z2080 u120 120),(R (R Z5756 u106 106) u107 107),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3303 126),Z7155,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z452,(R Z4379 u93 93),Z452,Z452⟩,⟨(R u91 Z1376 91),(R (R Z5117 u84 84) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2423,(R Z6675 u44 44),Z2423,Z2423⟩,⟨Z3503,(R (R Z7303 u44 44) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R Z651 u93 93),Z4623,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1657 u80 80),(R Z5280 u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2663 u113 113),(R Z6879 u44 44),(R Z2663 u113 113),(R Z2663 u113 113)⟩,⟨Z3710,(R Z7481 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3987 u90 90),(R Z7753 u28 28),(R u65 Z68 65)⟩,⟨(R Z941 u27 27),Z4837,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1951,(R Z5567 u93 93),Z1951,Z1951⟩,⟨(R u121 Z3055 121),Z7028,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4187 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z4990,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,(R Z5797 u107 107),Z2207,Z2207⟩,⟨Z3352,(R Z7188 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z493,(R Z4418 u93 93),Z493,Z493⟩,⟨(R u91 Z1427 91),(R (R Z5156 u84 84) u106 106),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2454,Z6745,Z2454,Z2454⟩,⟨Z3566,(R Z7357 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z695,Z4702,Z695,Z695⟩,⟨(R u114 (R u100 Z1741 100) 114),(R (R Z5335 u90 90) u93 93),(R u114 (R u100 Z1741 100) 114),(R u114 (R u100 Z1741 100) 114)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z6898,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,⟨Z3754,(R Z7561 u44 44),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4042,Z7825,(R Z163 u36 36)⟩,⟨Z989,Z4876,Z989,Z989⟩,⟨(R u7 Z1986 7),(R Z5617 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3119 u122 122),Z7063,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u7 Z339 7),Z4246,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u56 Z1189 56),Z5040,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2323,Z6031,Z2323,Z2323⟩,⟨Z3390,Z7227,Z3390,Z3390⟩⟩,⟨⟨Z574,Z4462,Z574,Z574⟩,⟨Z1556,(R (R Z5194 u90 90) u93 93),Z1556,Z1556⟩,⟨(R Z2502 u80 80),(R (R Z6783 u28 28) u80 80),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3614,Z7396,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z722 7),Z4746,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u107 107),(R Z5371 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2866 117),Z6921,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3827,Z7615,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,Z7630,(R u1 Z4 1)⟩,⟨(R u71 Z746 71),(R (R Z4754 u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1849 100),(R (R Z5377 u90 90) u106 106),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u56 Z2881 56),Z6927,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4051 u84 84),Z7830,(R Z188 u84 84)⟩,⟨Z1023,Z4896,Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5627,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7072 u28 28) u80 80),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4259 u90 90) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1200 56),(R (R Z5059 u84 84) u93 93),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2334,Z6097,Z2334,Z2334⟩,⟨Z3427,Z7245,Z3427,Z3427⟩⟩,⟨⟨Z582,Z4523,Z582,Z582⟩,⟨(R Z1574 u27 27),(R Z5200 u90 90),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u57 Z2521 57),(R Z6791 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3619,(R Z7416 u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3876,(R Z7694 u28 28),(R u65 Z23 65)⟩,⟨Z783,Z4782,Z783,Z783⟩,⟨(R u100 Z1866 100),(R Z5411 u90 90),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2938 57),Z6973,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z287,Z4103,Z287,Z287⟩,⟨(R Z1097 u30 30),Z4924,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u56 Z2044 56),(R Z5723 u107 107),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3255,Z7123,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z422 65),(R Z4295 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R (R Z5086 u84 84) u90 90),Z1296,Z1296⟩,⟨Z2404,(R Z6409 u28 28),Z2404,Z2404⟩,⟨Z3458,(R Z7288 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z621,(R Z4586 u106 106),Z621,Z621⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5258 u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2635,Z6837,Z2635,Z2635⟩,⟨Z3672,(R (R (R Z7449 u28 28) u44 44) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3955,(R Z7727 u44 44),(R u1 Z41 1)⟩,⟨Z866,(R Z4818 u93 93),Z866,Z866⟩,⟨Z1919,(R (R Z5546 u93 93) u106 106),Z1919,Z1919⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7007,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4151 u84 84) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1126 u118 118),(R Z4968 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2099 57),(R Z5767 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3319,Z7165,Z3319,Z3319⟩⟩,⟨⟨Z460,(R Z4389 u93 93),Z460,Z460⟩,⟨(R u91 Z1384 91),(R Z5126 u84 84),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2431,Z6720,Z2431,Z2431⟩,⟨Z3519,Z7332,Z3519,Z3519⟩⟩,⟨⟨Z663,Z4645,Z663,Z663⟩,⟨(R u1 Z1675 1),Z5290,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u56 Z2673 56),Z6887,(R u56 Z2673 56),(R u56 Z2673 56)⟩,⟨Z3718,(R Z7488 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3999,(R Z7761 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z961 91),(R (R Z4859 u106 106) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1959,(R Z5598 u106 106),Z1959,Z1959⟩,⟨(R (R Z3093 u28 28) u64 64),Z7040,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4202,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R Z5014 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2286 100),(R Z5816 u107 107),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3372,(R Z7195 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z519 u27 27),(R Z4430 u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1461,(R (R Z5164 u84 84) u107 107),Z1461,Z1461⟩,⟨(R (R Z2478 u46 46) u64 64),Z6753,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3591,Z7377,Z3591,Z3591⟩⟩,⟨⟨(R Z702 u80 80),Z4730,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1765,(R (R Z5343 u90 90) u107 107),Z1765,Z1765⟩,⟨Z2825,Z6905,Z2825,Z2825⟩,⟨Z3760,Z7587,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R Z7646 u28 28),(R u1 Z11 1)⟩,⟨(R Z754 u80 80),(R (R Z4759 u84 84) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1854 100),(R (R Z5383 u90 90) u107 107),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2888 56),Z6931,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4059 u90 90),(R Z7837 u44 44),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z4907 u84 84) u93 93),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2010 71),Z5637,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3202 126),(R Z7079 u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4264 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R (R Z5064 u84 84) u107 107),Z1222,Z1222⟩,⟨(R Z2344 u125 125),Z6151,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3434,(R Z7252 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z592,Z4546,Z592,Z592⟩,⟨(R u91 Z1585 91),(R Z5224 u93 93),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R Z6796 u28 28),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩,⟨Z3635,(R Z7421 u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3880,Z7703,(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z4788 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1870 100),(R Z5513 u93 93),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2943 57),Z6981,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z291,Z4116,Z291,Z291⟩,⟨(R Z1101 u30 30),Z4936,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u100 Z2057 100),Z5731,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z3260 u125 125),(R (R Z7133 u28 28) u44 44),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4308 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5105 u84 84) u93 93) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2408,Z6521,Z2408,Z2408⟩,⟨Z3472,(R Z7293 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z629,(R Z4594 u107 107),Z629,Z629⟩,⟨Z1639,(R (R Z5268 u106 106) u107 107),Z1639,Z1639⟩,⟨Z2649,(R (R Z6844 u28 28) u44 44),Z2649,Z2649⟩,⟨Z3689,(R Z7456 u80 80),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3975,(R Z7735 u28 28),(R u1 Z45 1)⟩,⟨(R u114 Z897 114),(R Z4825 u93 93),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1930,(R (R Z5552 u93 93) u107 107),Z1930,Z1930⟩,⟨(R u57 Z3021 57),Z7020,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4163 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z4972 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5781 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3326,(R Z7173 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z477,(R Z4395 u93 93),Z477,Z477⟩,⟨(R u91 Z1388 91),(R Z5146 u84 84),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2443,(R Z6733 u80 80),Z2443,Z2443⟩,⟨Z3530,Z7338,Z3530,Z3530⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4655,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),Z5312,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u114 Z2694 114),(R Z6891 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩,⟨Z3735,Z7499,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4010 u106 106),(R Z7768 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,(R Z4866 u106 106),Z974,Z974⟩,⟨(R Z1973 u118 118),Z5607,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3103,(R Z7049 u44 44),Z3103,Z3103⟩⟩,⟨⟨(R u71 Z332 71),(R Z4219 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5021 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨Z3378,(R Z7200 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z541 u107 107),(R Z4435 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1472 u30 30),(R Z5171 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2482,(R Z6760 u44 44),Z2482,Z2482⟩,⟨Z3596,Z7386,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z707 7),(R Z4737 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u36 36),(R Z5350 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2833 56),Z6911,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3784,(R Z7591 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,Z7671,(R u1 Z15 1)⟩,⟨Z773,(R Z4766 u84 84),Z773,Z773⟩,⟨(R u100 Z1858 100),(R Z5390 u90 90),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u56 Z2897 56),(R Z6939 u80 80),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4079,(R Z7845 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R (R Z4912 u84 84) u107 107),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5709 u106 106),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3211,Z7090,Z3211,Z3211⟩⟩,⟨⟨Z387,(R (R Z4275 u90 90) u106 106),Z387,Z387⟩,⟨(R Z1232 u120 120),(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 Z2382 126),Z6213,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3446,Z7262,Z3446,Z3446⟩⟩,⟨⟨Z596,(R (R Z4554 u106 106) u107 107),Z596,Z596⟩,⟨(R u91 Z1597 91),(R Z5228 u93 93),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2613,(R Z6808 u28 28),Z2613,Z2613⟩,⟨Z3647,(R Z7438 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3885,(R Z7714 u44 44),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),(R Z4792 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1897 u53 53),(R (R Z5533 u93 93) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),Z6989,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z296,(R (R Z4128 u84 84) u90 90),Z296,Z296⟩,⟨Z1105,(R (R Z4942 u90 90) u106 106),Z1105,Z1105⟩,⟨(R u100 Z2069 100),Z5752,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u126 Z3293 126),Z7149,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z443,(R Z4312 u90 90),Z443,Z443⟩,⟨(R u91 Z1373 91),(R (R Z5113 u84 84) u93 93),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2413,Z6641,Z2413,Z2413⟩,⟨Z3498,(R Z7298 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z647,(R Z4614 u107 107),Z647,Z647⟩,⟨Z1654,(R Z5275 u106 106),Z1654,Z1654⟩,⟨(R Z2660 u113 113),Z6866,(R Z2660 u113 113),(R Z2660 u113 113)⟩,⟨Z3696,(R (R Z7475 u44 44) u80 80),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R Z7743 u28 28),(R u65 Z65 65)⟩,⟨Z924,Z4830,Z924,Z924⟩,⟨Z1940,(R Z5561 u93 93),Z1940,Z1940⟩,⟨(R u121 Z3045 121),Z7025,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4182 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z4982 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2200,(R Z5791 u107 107),Z2200,Z2200⟩,⟨Z3337,(R Z7178 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4415 u93 93),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u91 Z1392 91),(R (R Z5150 u84 84) u106 106),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2451,(R Z6738 u28 28),Z2451,Z2451⟩,⟨Z3550,Z7348,Z3550,Z3550⟩⟩,⟨⟨Z685,Z4668,Z685,Z685⟩,⟨Z1712,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1712,Z1712⟩,⟨(R u117 Z2761 117),Z6895,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3741,(R Z7526 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z141,Z4022,(R Z7792 u44 44),Z141⟩,⟨Z982,(R Z4871 u107 107),Z982,Z982⟩,⟨Z1977,(R Z5612 u106 106),Z1977,Z1977⟩,⟨Z3116,Z7055,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z336 7),Z4227,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5029,Z1182,Z1182⟩,⟨(R Z2319 u46 46),(R Z5971 u80 80),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,(R Z7217 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z551,Z4443,Z551,Z551⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5185 u84 84),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2491,(R Z6779 u80 80),Z2491,Z2491⟩,⟨Z3610,Z7391,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z716 7),(R Z4742 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1792 100),(R Z5365 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u117 Z2863 117),Z6918,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3823,(R Z7595 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R Z7690 u28 28),(R u65 Z19 65)⟩,⟨Z779,Z4771,Z779,Z779⟩,⟨(R u100 Z1862 100),(R Z5398 u90 90),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R u56 Z2903 56) u64 64),(R Z6961 u28 28),(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z268,(R Z4087 u107 107),(R Z7851 u44 44),Z268⟩,⟨Z1083,(R Z4919 u84 84),Z1083,Z1083⟩,⟨(R u71 Z2023 71),(R Z5716 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3234 u64 64),Z7104,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4284 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1242 57),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2394 126),(R Z6307 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3452,Z7281,Z3452,Z3452⟩⟩,⟨⟨Z609,(R Z4570 u106 106),Z609,Z609⟩,⟨Z1614,(R Z5238 u107 107),Z1614,Z1614⟩,⟨Z2623,Z6818,Z2623,Z2623⟩,⟨Z3663,(R Z7442 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3911 u90 90),(R Z7719 u44 44),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),(R Z4813 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1903 117),(R Z5541 u93 93),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2963 121),Z7002,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4138 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1114,(R Z4947 u90 90),Z1114,Z1114⟩,⟨Z2083,(R (R Z5759 u106 106) u107 107),Z2083,Z2083⟩,⟨(R u126 Z3306 126),Z7156,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z453,(R (R Z4382 u93 93) u106 106),Z453,Z453⟩,⟨(R u91 Z1377 91),(R Z5119 u84 84),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2425,Z6677,Z2425,Z2425⟩,⟨Z3505,Z7314,Z3505,Z3505⟩⟩,⟨⟨Z652,Z4630,Z652,Z652⟩,⟨(R Z1658 u80 80),(R Z5283 u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2664,Z6882,Z2664,Z2664⟩,⟨Z3712,(R Z7482 u80 80),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3993 u93 93),(R Z7754 u28 28),(R u65 Z69 65)⟩,⟨(R Z942 u27 27),(R Z4849 u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1952,(R Z5570 u93 93),Z1952,Z1952⟩,⟨(R u121 (R u91 Z3057 91) 121),Z7030,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4190 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R Z5002 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2210 u44 44),(R Z5800 u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3353,(R Z7189 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z497,(R Z4419 u93 93),Z497,Z497⟩,⟨(R u91 Z1430 91),(R (R Z5157 u84 84) u107 107),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2463,Z6746,Z2463,Z2463⟩,⟨Z3568,(R (R Z7358 u28 28) u44 44),Z3568,Z3568⟩⟩,⟨⟨Z696,Z4703,Z696,Z696⟩,⟨(R u114 Z1744 114),(R (R Z5338 u90 90) u93 93),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z6899,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,⟨Z3756,(R Z7568 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4046,Z7826,(R Z164 u36 36)⟩,⟨(R Z992 u28 28),Z4881,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1987 7),(R Z5620 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3120 u122 122),(R Z7064 u44 44),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4247,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1191 56),Z5041,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2325,Z6057,Z2325,Z2325⟩,⟨Z3413,Z7236,Z3413,Z3413⟩⟩,⟨⟨Z575,Z4466,Z575,Z575⟩,⟨Z1557,(R Z5195 u90 90),Z1557,Z1557⟩,⟨(R Z2503 u80 80),(R Z6786 u80 80),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3615,(R Z7398 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u7 Z723 7),Z4749,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1845 100),(R Z5372 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2868,(R Z6922 u28 28),Z2868,Z2868⟩,⟨Z3829,Z7626,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,Z7631,(R u1 Z5 1)⟩,⟨(R u71 Z748 71),(R Z4755 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1850 100),(R (R Z5380 u90 90) u106 106),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u56 Z2882 56),(R Z6928 u44 44),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z194,Z4054,Z7831,Z194⟩,⟨Z1044,Z4897,Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5630,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7075 u80 80),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4260 u90 90) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u56 Z1201 56),(R Z5060 u84 84),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2336,Z6099,Z2336,Z2336⟩,⟨Z3428,Z7246,Z3428,Z3428⟩⟩,⟨⟨Z586,Z4526,Z586,Z586⟩,⟨(R Z1578 u27 27),(R Z5201 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u57 Z2522 57),Z6793,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3620,(R Z7418 u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R Z7695 u28 28),(R u65 Z25 65)⟩,⟨Z784,Z4783,Z784,Z784⟩,⟨(R u100 Z1867 100),(R Z5417 u90 90),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2939 57),Z6975,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z288,Z4113,Z288,Z288⟩,⟨(R Z1098 u30 30),Z4926,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2046 56),(R Z5724 u107 107),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3257,(R Z7124 u44 44),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z424 65),(R Z4296 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5087 u84 84) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2405,(R Z6411 u28 28),Z2405,Z2405⟩,⟨Z3469,(R Z7289 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z623,(R Z4587 u106 106),Z623,Z623⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5259 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2645,Z6838,Z2645,Z2645⟩,⟨Z3674,(R (R Z7450 u28 28) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3967,(R Z7728 u44 44),(R u1 Z42 1)⟩,⟨Z875,(R Z4819 u93 93),Z875,Z875⟩,⟨Z1924,(R (R Z5549 u93 93) u106 106),Z1924,Z1924⟩,⟨Z3018,Z7013,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4154 u84 84) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u118 118),(R (R Z4969 u93 93) u106 106),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2126 121),(R Z5769 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7166,Z3321,Z3321⟩⟩,⟨⟨Z461,(R Z4391 u93 93),Z461,Z461⟩,⟨(R u91 Z1385 91),(R (R Z5138 u84 84) u106 106),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,Z6725,Z2435,Z2435⟩,⟨Z3521,(R Z7333 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z673 u30 30),Z4646,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1689 65),Z5291,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,Z6888,Z2675,Z2675⟩,⟨Z3719,Z7490,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4000,(R (R Z7763 u28 28) u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u84 84),(R Z4860 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1963,(R Z5599 u107 107),Z1963,Z1963⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7042,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5016 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2287,Z5821,Z2287,Z2287⟩,⟨Z3373,(R Z7197 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u91 Z522 91),(R Z4431 u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1469 u30 30),(R Z5165 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6754 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3593,Z7381,Z3593,Z3593⟩⟩,⟨⟨Z703,(R Z4733 u84 84),Z703,Z703⟩,⟨Z1779,(R Z5344 u90 90),Z1779,Z1779⟩,⟨(R u56 Z2830 56),Z6906,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3762,(R Z7588 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R (R Z7648 u28 28) u44 44),(R u1 Z12 1)⟩,⟨Z762,(R Z4760 u84 84),Z762,Z762⟩,⟨(R u100 Z1855 100),(R (R Z5385 u90 90) u107 107),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2890 56),(R Z6932 u80 80),(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4066 u93 93),(R Z7838 u44 44),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1056 117),(R Z4908 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u71 Z2012 71),Z5645,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3203 126),(R Z7080 u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4270 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1229 u84 84),(R Z5065 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2345 u125 125),(R Z6155 u44 44),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3441,(R (R Z7253 u28 28) u44 44),Z3441,Z3441⟩⟩,⟨⟨(R Z593 u80 80),Z4547,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R u91 Z1586 91),(R (R Z5225 u93 93) u106 106),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),(R Z6802 u44 44),(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩,⟨Z3642,(R Z7431 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z7705,(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R (R Z4789 u90 90) u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R Z5514 u93 93),Z1871,Z1871⟩,⟨(R u57 Z2944 57),(R Z6982 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z293,Z4118,Z293,Z293⟩,⟨(R Z1102 u30 30),(R (R Z4938 u90 90) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2058,Z5736,Z2058,Z2058⟩,⟨(R Z3261 u125 125),(R Z7135 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4309 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1368 91),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2409,Z6527,Z2409,Z2409⟩,⟨Z3475,(R Z7294 u80 80),Z3475,Z3475⟩⟩,⟨⟨Z632,(R Z4595 u107 107),Z632,Z632⟩,⟨Z1643,(R Z5269 u106 106),Z1643,Z1643⟩,⟨Z2656,(R Z6845 u28 28),Z2656,Z2656⟩,⟨Z3690,(R (R Z7457 u44 44) u80 80),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3978 u84 84),(R Z7736 u28 28),(R u65 Z62 65)⟩,⟨(R u114 Z909 114),Z4827,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1931,(R (R Z5554 u93 93) u107 107),Z1931,Z1931⟩,⟨(R u57 Z3029 57),Z7021,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4170 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z4977 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5782 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3328,Z7175,Z3328,Z3328⟩⟩,⟨⟨(R Z487 u90 90),(R Z4402 u93 93),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u91 Z1389 91),(R Z5147 u84 84),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2448 u107 107),Z6734,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3531,Z7340,Z3531,Z3531⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4665,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R (R Z5327 u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 (R u100 Z2695 100) 114),Z6892,(R u114 (R u100 Z2695 100) 114),(R u114 (R u100 Z2695 100) 114)⟩,⟨Z3737,(R Z7512 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4011 u106 106),Z7780,(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z4867 u106 106),Z976,Z976⟩,⟨(R Z1974 u118 118),(R (R Z5608 u106 106) u107 107),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z3107,Z7050,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z333 71),Z4221,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R Z5024 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,Z5845,Z2310,Z2310⟩,⟨Z3380,(R Z7201 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z546,Z4438,Z546,Z546⟩,⟨(R u126 Z1541 126),(R Z5173 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2485,Z6761,Z2485,Z2485⟩,⟨Z3606,(R Z7388 u44 44),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z710 7),Z4738,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1789 u36 36),(R Z5351 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u56 Z2834 56),Z6914,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3789,(R Z7592 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R Z7683 u44 44),(R u1 Z16 1)⟩,⟨Z774,(R Z4767 u84 84),Z774,Z774⟩,⟨(R u100 Z1859 100),(R Z5392 u90 90),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6941 u80 80),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4082 u106 106),Z7847,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z4913 u84 84),Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5710 u106 106),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,Z7096,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4278 u90 90) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5075 u84 84) u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2384 126),Z6245,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3447,Z7263,Z3447,Z3447⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z4555 u106 106) u107 107),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u91 Z1598 91),(R Z5230 u93 93),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2616,(R Z6814 u44 44),Z2616,Z2616⟩,⟨Z3649,(R Z7439 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3886,Z7715,(R u65 Z34 65)⟩,⟨(R u65 Z843 65),(R Z4794 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,(R Z5534 u93 93),Z1899,Z1899⟩,⟨(R u57 Z2948 57),(R Z6995 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z297,(R (R Z4134 u84 84) u93 93),Z297,Z297⟩,⟨Z1107,(R (R Z4943 u90 90) u107 107),Z1107,Z1107⟩,⟨Z2071,(R (R Z5753 u106 106) u107 107),Z2071,Z2071⟩,⟨(R u126 Z3294 126),Z7152,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z447,(R Z4370 u93 93),Z447,Z447⟩,⟨(R u91 Z1374 91),(R (R Z5114 u84 84) u93 93),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2415,Z6653,Z2415,Z2415⟩,⟨Z3500,(R Z7300 u80 80),Z3500,Z3500⟩⟩,⟨⟨(R Z649 u93 93),(R Z4618 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1655 u80 80),(R Z5276 u106 106),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2661 u113 113),Z6867,(R Z2661 u113 113),(R Z2661 u113 113)⟩,⟨Z3707,(R (R Z7479 u44 44) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3985 u90 90),(R Z7751 u28 28),(R u65 Z66 65)⟩,⟨(R Z938 u27 27),Z4831,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z1945 u46 46),(R Z5564 u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z3046 121),Z7026,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4183 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z4983,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,(R Z5794 u107 107),Z2204,Z2204⟩,⟨Z3341,Z7179,Z3341,Z3341⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4416 u93 93),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u91 Z1393 91),(R (R Z5152 u84 84) u106 106),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2452 u107 107),Z6743,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3563,Z7350,Z3563,Z3563⟩⟩,⟨⟨Z686,Z4670,Z686,Z686⟩,⟨(R Z1734 u36 36),(R (R Z5332 u90 90) u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z6896,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,⟨Z3750,(R (R Z7527 u28 28) u44 44),Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z155,Z4030,(R Z7808 u44 44),Z155⟩,⟨Z983,(R Z4874 u107 107),Z983,Z983⟩,⟨(R u7 Z1981 7),(R Z5615 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3117,(R Z7058 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z337 7),Z4234,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z5034,Z1184,Z1184⟩,⟨(R Z2320 u46 46),Z6017,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,(R Z7223 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z557,Z4450,Z557,Z557⟩,⟨Z1553,(R Z5186 u84 84),Z1553,Z1553⟩,⟨Z2497,(R Z6780 u80 80),Z2497,Z2497⟩,⟨Z3611,(R Z7392 u44 44),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z719 7),Z4743,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1794 100),(R Z5366 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u117 Z2864 117),Z6919,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3824,(R Z7596 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3873,(R Z7691 u28 28),(R u65 Z20 65)⟩,⟨Z780,Z4773,Z780,Z780⟩,⟨(R u100 Z1863 100),(R Z5401 u90 90),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6965,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z269,Z4091,Z7852,Z269⟩,⟨Z1088,(R Z4920 u84 84),Z1088,Z1088⟩,⟨Z2030,(R Z5717 u107 107),Z2030,Z2030⟩,⟨(R Z3235 u64 64),Z7105,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4286 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1244 57),(R (R Z5080 u84 84) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2396 u106 106),(R Z6329 u80 80),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3454,(R Z7283 u44 44),Z3454,Z3454⟩⟩,⟨⟨Z615,(R Z4571 u106 106),Z615,Z615⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5239,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2629,(R Z6829 u28 28),Z2629,Z2629⟩,⟨Z3665,(R Z7443 u80 80),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3919 u93 93),Z7721,(R u1 Z38 1)⟩,⟨(R u65 Z854 65),(R Z4815 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1905 117),(R (R (R Z5542 u93 93) u106 106) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7003,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4139 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,(R Z4950 u90 90),Z1119,Z1119⟩,⟨(R u57 Z2086 57),(R (R Z5760 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3315 u120 120),Z7158,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z454,(R (R Z4383 u93 93) u106 106),Z454,Z454⟩,⟨(R u91 Z1378 91),(R Z5120 u84 84),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2427,Z6713,Z2427,Z2427⟩,⟨Z3506,Z7320,Z3506,Z3506⟩⟩,⟨⟨Z653,Z4631,Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z5284 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u113 113),Z6884,(R Z2665 u113 113),(R Z2665 u113 113)⟩,⟨Z3713,(R (R Z7483 u44 44) u80 80),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3994 u93 93),(R Z7757 u28 28),(R u65 Z70 65)⟩,⟨(R Z943 u27 27),Z4851,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1954,(R Z5571 u93 93),Z1954,Z1954⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7031 u44 44),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4191 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R Z5003 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2212 u44 44),(R Z5801 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3355,(R Z7191 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z514 u27 27),Z4425,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1439,(R (R Z5158 u84 84) u107 107),Z1439,Z1439⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6749 u80 80),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3569,(R Z7360 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R Z699 u80 80),Z4704,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u114 (R u100 Z1750 100) 114),(R (R Z5339 u90 90) u93 93),(R u114 (R u100 Z1750 100) 114),(R u114 (R u100 Z1750 100) 114)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6900,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3757,(R Z7578 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4047,(R Z7827 u44 44),(R Z165 u36 36)⟩,⟨(R Z994 u28 28),Z4882,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u7 Z1990 7),(R Z5623 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3121 u122 122),(R Z7068 u80 80),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u7 Z341 7),Z4250,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1193,Z5049,Z1193,Z1193⟩,⟨Z2326,Z6059,Z2326,Z2326⟩,⟨Z3422,Z7241,Z3422,Z3422⟩⟩,⟨⟨Z576,Z4467,Z576,Z576⟩,⟨Z1562,(R Z5197 u90 90),Z1562,Z1562⟩,⟨(R Z2504 u80 80),(R Z6788 u80 80),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3616,(R Z7400 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u7 Z725 7),Z4750,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1846 100),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2869,Z6923,Z2869,Z2869⟩,⟨Z3830,(R Z7627 u44 44),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,(R Z7633 u28 28),(R u1 Z6 1)⟩,⟨(R u71 Z749 71),(R Z4757 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1852 100),(R (R Z5381 u90 90) u106 106),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u56 Z2884 56),Z6929,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,Z7832,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1046 u53 53),Z4903,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1997 7),Z5631,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z3181 62),(R Z7077 u80 80),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4262 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,(R Z5062 u84 84),Z1203,Z1203⟩,⟨Z2339,(R Z6111 u80 80),Z2339,Z2339⟩,⟨Z3430,Z7247,Z3430,Z3430⟩⟩,⟨⟨Z587,Z4527,Z587,Z587⟩,⟨(R Z1579 u27 27),(R Z5206 u90 90),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u114 Z2602 114),Z6794,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3632,(R (R Z7419 u44 44) u80 80),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,Z7700,(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R Z4785 u90 90) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1868 100),(R (R Z5511 u93 93) u106 106),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2940 57),Z6976,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z289,Z4114,Z289,Z289⟩,⟨Z1099,(R Z4927 u106 106),Z1099,Z1099⟩,⟨(R u56 Z2050 56),Z5725,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R Z3258 u125 125),Z7126,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4306 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5102 u84 84) u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2406,Z6513,Z2406,Z2406⟩,⟨Z3470,Z7290,Z3470,Z3470⟩⟩,⟨⟨Z625,(R Z4590 u107 107),Z625,Z625⟩,⟨Z1633,Z5260,Z1633,Z1633⟩,⟨Z2646,(R Z6841 u28 28),Z2646,Z2646⟩,⟨Z3675,(R (R Z7451 u28 28) u80 80),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3971,(R Z7729 u44 44),(R u1 Z43 1)⟩,⟨Z878,(R Z4821 u93 93),Z878,Z878⟩,⟨Z1925,(R (R Z5550 u93 93) u106 106),Z1925,Z1925⟩,⟨(R u57 Z3019 57),Z7016,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4155 u84 84) u107 107),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1128 u118 118),(R (R Z4970 u93 93) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u121 Z2128 121),(R Z5772 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R Z7167 u44 44),Z3322,Z3322⟩⟩,⟨⟨Z462,(R Z4393 u93 93),Z462,Z462⟩,⟨(R u91 Z1386 91),(R (R Z5139 u84 84) u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2437,Z6731,Z2437,Z2437⟩,⟨Z3524,Z7334,Z3524,Z3524⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4647,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5296,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2684 56),Z6889,(R u56 Z2684 56),(R u56 Z2684 56)⟩,⟨Z3722,(R Z7491 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R (R Z7764 u28 28) u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,(R Z4861 u106 106),Z971,Z971⟩,⟨Z1965,Z5603,Z1965,Z1965⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7043 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4211,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5019 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2288 100),Z5822,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3375,(R (R Z7198 u44 44) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z525 91),(R Z4432 u106 106),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1470 u30 30),(R Z5167 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6757,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3594,Z7383,Z3594,Z3594⟩⟩,⟨⟨(R Z704 u80 80),Z4734,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1782,(R Z5345 u90 90),Z1782,Z1782⟩,⟨(R u56 Z2831 56),(R Z6907 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3763,(R Z7589 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R Z7649 u28 28),(R u1 Z13 1)⟩,⟨Z770,(R Z4761 u84 84),Z770,Z770⟩,⟨(R u100 Z1856 100),(R (R Z5388 u90 90) u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u56 Z2891 56),(R Z6935 u80 80),(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4067 u93 93),(R Z7843 u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1062 117),(R Z4910 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u71 Z2013 71),Z5652,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3209 126),Z7082,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4271 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5071 u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2346 u125 125),(R Z6173 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3443,(R Z7254 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R Z594 u80 80),Z4548,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1588,(R (R Z5226 u93 93) u107 107),Z1588,Z1588⟩,⟨(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),Z6804,(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122)⟩,⟨Z3644,(R (R Z7434 u28 28) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7711,(R u65 Z31 65)⟩,⟨(R u1 Z827 1),(R (R Z4790 u90 90) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1893,(R Z5519 u93 93),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z6986,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z294,(R (R Z4126 u84 84) u90 90),Z294,Z294⟩,⟨Z1103,(R Z4939 u90 90),Z1103,Z1103⟩,⟨(R u100 Z2061 100),Z5737,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z3263 u125 125),(R Z7136 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z436,(R Z4310 u90 90),Z436,Z436⟩,⟨(R u91 Z1369 91),(R (R Z5107 u84 84) u93 93),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2411,(R (R Z6555 u28 28) u44 44),Z2411,Z2411⟩,⟨Z3491,(R Z7295 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z638,(R Z4602 u107 107),Z638,Z638⟩,⟨Z1650,(R Z5270 u106 106),Z1650,Z1650⟩,⟨Z2657,(R Z6846 u28 28),Z2657,Z2657⟩,⟨Z3691,(R (R Z7470 u44 44) u80 80),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3979 u84 84),(R (R Z7737 u28 28) u44 44),(R u65 Z63 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4828 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1936,(R (R Z5557 u93 93) u107 107),Z1936,Z1936⟩,⟨(R u57 Z3030 57),(R Z7023 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4171 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z4978 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2161 u46 46),(R Z5788 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3333,Z7176,Z3333,Z3333⟩⟩,⟨⟨(R Z488 u106 106),(R Z4403 u93 93),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u91 Z1390 91),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2449 u107 107),Z6735,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3545,(R Z7343 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z683,Z4666,Z683,Z683⟩,⟨(R u65 Z1703 65),(R (R Z5329 u90 90) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u100 Z2700 100),Z6893,(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3738,(R Z7518 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4014 u107 107),(R Z7787 u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,(R Z4868 u107 107),Z977,Z977⟩,⟨(R Z1975 u118 118),(R Z5609 u106 106),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3114,Z7051,Z3114,Z3114⟩⟩,⟨⟨Z334,Z4223,Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5027 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2316 u46 46),Z5852,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,Z7203,Z3382,Z3382⟩⟩,⟨⟨Z547,Z4439,Z547,Z547⟩,⟨(R u126 Z1542 126),(R Z5176 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2486,Z6762,Z2486,Z2486⟩,⟨Z3608,Z7389,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z713 7),Z4740,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1790 u36 36),(R (R Z5363 u90 90) u106 106),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2851 u53 53),Z6915,(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3793,(R (R Z7593 u28 28) u44 44),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R Z7688 u28 28),(R u1 Z17 1)⟩,⟨Z777,(R Z4768 u90 90),Z777,Z777⟩,⟨(R u100 Z1860 100),(R Z5395 u90 90),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u56 Z2900 56) u64 64),(R (R Z6942 u44 44) u80 80),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z247,(R Z4083 u106 106),Z7848,Z247⟩,⟨Z1079,(R Z4914 u84 84),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z5712 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3232 u64 64),(R Z7097 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4279 u90 90) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5077 u84 84) u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),Z6269,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3449,Z7275,Z3449,Z3449⟩⟩,⟨⟨(R Z598 u80 80),(R Z4559 u106 106),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R Z1603 u93 93),(R Z5233 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2619,Z6815,Z2619,Z2619⟩,⟨Z3651,(R (R Z7440 u44 44) u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3895,Z7716,Z35⟩,⟨(R u65 Z845 65),(R Z4797 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),(R Z5535 u93 93),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2956 121),(R Z6996 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z298,(R (R Z4135 u84 84) u93 93),Z298,Z298⟩,⟨Z1108,(R Z4944 u90 90),Z1108,Z1108⟩,⟨(R u100 Z2074 100),(R (R Z5754 u106 106) u107 107),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u126 Z3302 126),Z7153,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z450,(R Z4371 u93 93),Z450,Z450⟩,⟨(R u91 Z1375 91),(R Z5116 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2418,Z6661,Z2418,Z2418⟩,⟨Z3501,(R Z7301 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z650 u93 93),(R Z4619 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1656 u80 80),(R Z5277 u107 107),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2662 u113 113),(R Z6878 u44 44),(R Z2662 u113 113),(R Z2662 u113 113)⟩,⟨Z3708,(R Z7480 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3986 u90 90),(R Z7752 u28 28),(R u65 Z67 65)⟩,⟨Z940,Z4836,Z940,Z940⟩,⟨(R Z1948 u46 46),(R Z5565 u93 93),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7027 u44 44),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4186 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z4989,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2206,(R Z5795 u107 107),Z2206,Z2206⟩,⟨Z3351,Z7186,Z3351,Z3351⟩⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R Z4417 u93 93),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u91 Z1426 91),(R (R Z5155 u84 84) u106 106),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2453 u107 107),(R Z6744 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3564,(R Z7356 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z687,Z4671,Z687,Z687⟩,⟨(R (R Z1735 u36 36) u50 50),(R (R Z5333 u90 90) u93 93),(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z6897 u44 44),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,⟨Z3753,(R Z7529 u28 28),Z3753,Z3753⟩⟩⟩,⟨⟨⟨Z162,Z4031,Z7821,Z162⟩,⟨Z986,(R Z4875 u107 107),Z986,Z986⟩,⟨(R u7 Z1984 7),(R Z5616 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3118 u122 122),Z7061,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z338 7),Z4235,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,Z5035,Z1187,Z1187⟩,⟨Z2322,Z6029,Z2322,Z2322⟩,⟨Z3388,Z7224,Z3388,Z3388⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4451,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1555,(R Z5192 u84 84),Z1555,Z1555⟩,⟨Z2501,(R Z6782 u80 80),Z2501,Z2501⟩,⟨Z3613,(R Z7393 u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z720 7),Z4744,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1797 100),(R Z5368 u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2865 117),Z6920,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3826,Z7602,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,(R Z7692 u28 28),(R u65 Z21 65)⟩,⟨Z781,(R Z4774 u106 106),Z781,Z781⟩,⟨(R u100 Z1864 100),(R Z5402 u90 90),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2936 57),Z6968,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z270,Z4094,Z270,Z270⟩,⟨Z1092,(R Z4921 u90 90),Z1092,Z1092⟩,⟨(R u56 Z2033 56),(R Z5718 u107 107),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3245,Z7113,Z3245,Z3245⟩⟩,⟨⟨(R u65 Z418 65),(R Z4288 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5081 u84 84) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2401,(R (R Z6333 u44 44) u80 80),Z2401,Z2401⟩,⟨Z3455,Z7285,Z3455,Z3455⟩⟩,⟨⟨Z618,(R Z4582 u106 106),Z618,Z618⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5245,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,Z6832,Z2632,Z2632⟩,⟨Z3670,(R (R Z7447 u28 28) u80 80),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3939 u107 107),(R Z7723 u44 44),(R u1 Z39 1)⟩,⟨(R Z859 u113 113),(R (R Z4816 u93 93) u106 106),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u117 Z1911 117),(R (R Z5543 u93 93) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7004,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4146 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u118 118),(R Z4951 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u57 Z2089 57),(R Z5763 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R Z7163 u44 44),Z3317,Z3317⟩⟩,⟨⟨Z456,(R (R Z4386 u93 93) u107 107),Z456,Z456⟩,⟨(R u91 Z1379 91),(R Z5122 u84 84),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2429,Z6717,Z2429,Z2429⟩,⟨Z3512,(R Z7322 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z654,Z4643,Z654,Z654⟩,⟨(R u1 Z1666 1),Z5285,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2666,Z6885,Z2666,Z2666⟩,⟨Z3715,(R (R Z7484 u44 44) u80 80),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3995 u93 93),(R (R Z7759 u28 28) u44 44),(R u65 Z71 65)⟩,⟨(R u91 Z954 91),Z4857,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1955,(R Z5579 u93 93),Z1955,Z1955⟩,⟨Z3071,Z7034,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z4198 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),Z5010,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2213 u44 44),(R Z5809 u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3357,(R (R Z7192 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z515,Z4426,Z515,Z515⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6750,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3570,Z7364,Z3570,Z3570⟩⟩,⟨⟨(R Z700 u80 80),Z4706,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u114 (R u100 Z1754 100) 114),(R Z5341 u90 90),(R u114 (R u100 Z1754 100) 114),(R u114 (R u100 Z1754 100) 114)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6902 u80 80),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3758,(R Z7584 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4048,(R Z7828 u44 44),(R Z166 u36 36)⟩,⟨(R Z995 u28 28),Z4887,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1992 7),(R Z5624 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3123 u122 122),(R Z7069 u80 80),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z4251,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u56 Z1195 56),Z5056,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2330,(R Z6063 u28 28),Z2330,Z2330⟩,⟨Z3424,Z7242,Z3424,Z3424⟩⟩,⟨⟨Z580,(R Z4515 u106 106),Z580,Z580⟩,⟨Z1563,(R (R Z5198 u90 90) u106 106),Z1563,Z1563⟩,⟨(R Z2505 u80 80),(R (R Z6789 u44 44) u80 80),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3617,(R Z7412 u80 80),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z742 71),(R Z4751 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1847 100),(R (R Z5374 u90 90) u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2876 u120 120),Z6925,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3831,(R Z7628 u44 44),Z3831,Z3831⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38603 ok38603)
