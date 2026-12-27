import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35143 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 57349) (lf 57349)) (node (lf 1035923583015338118) (lf 116554004594728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495239061920104516) (lf 136347495727176) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203907735727) (lf 5903651739295679725588) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 774704907278172292) (lf 17046757502) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819226795) (lf 1053936877918928940) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530389) (lf 1053965465221365856) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 7969930273233320935450) (lf 7986667575) (lf 7986667575))) (node (node (lf 47832447000599) (lf 94562832187416) (lf 47832447000599) (lf 47832447000599)) (node (lf 136902151184567) (lf 14227898452) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364451415) (lf 91269531746326) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 7969930285327948841008) (lf 3195163) (lf 3195163))) (node (node (lf 12819095707) (lf 7822194192156302082076) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1080963973643943990) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 14497022040) (lf 131407277777063) (lf 131407277777063)) (lf 3424597))) (node (node (node (lf 1597575) (lf 123154362794008) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 1080992560946429992) (lf 129204227498147) (lf 129204227498147)) (node (lf 14027448519) (lf 119853479051340) (lf 14027448519) (lf 14027448519)) (node (lf 202317723713584) (lf 7969732111551181389844) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695919) (lf 1035933476472012864) (lf 1695919) (lf 1695919)) (node (lf 91882494649641645491159056) (lf 12214403126) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511405016791359471638) (lf 16443375696) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1121531563521933528) (lf 828753601907441700) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269787) (lf 15435874328) (lf 1269787) (lf 1269787)) (node (lf 532509) (lf 126458467762266) (lf 532509) (lf 532509)) (node (lf 1144036915530023070) (lf 118757591285786) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408169) (lf 936859785516154954) (lf 3408169) (lf 3408169))) (node (node (lf 106113677910173) (lf 139648446742556) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042086981) (lf 1008911876090331200) (lf 55531042086981) (lf 55531042086981)) (node (lf 16108036326) (lf 130855037943876) (lf 16108036326) (lf 16108036326)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 954857684640038923) (lf 11074117765) (lf 11074117765)) (node (lf 3288702989) (lf 819749695282135084) (lf 3288702989) (lf 3288702989)) (node (lf 53331750363153) (lf 1053958868151484500) (lf 53331750363153) (lf 53331750363153)) (node (lf 1085498367650955440) (lf 7010483406417541988374) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 126452897726550) (lf 1543675923) (lf 1543675923)) (node (lf 1378131176212152338) (lf 119859653066816) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 48933972287513) (lf 82472767504396) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204243271902) (lf 7674701308757696561188) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1946378261) (lf 131948912115736) (lf 1946378261) (lf 1946378261)) (node (lf 140200686117047) (lf 128658296356966) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709958062240) (lf 12349374500) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277119) (lf 8781623064364780814404) (lf 3277119) (lf 3277119))) (node (node (lf 3422871587) (lf 1008900880973791272) (lf 3422871587) (lf 3422871587)) (node (lf 113263053914246) (lf 8634058116775067467840) (lf 113263053914246) (lf 113263053914246)) (node (lf 130307900334251) (lf 130856380121176) (lf 130307900334251) (lf 130307900334251)) (lf 3391851))) (node (node (node (lf 614411) (lf 14630469643) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 1008900880974020652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107619411) (lf 128649974808662) (lf 6107619411) (lf 6107619411)) (node (lf 1859795) (lf 7969876227838769135638) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 85767007469592) (lf 1220629) (lf 1220629)) (node (lf 105015777091763) (lf 16107044936) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224209946) (lf 87970862596116) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326221) (lf 8191327237512327004198) (lf 3326221) (lf 3326221))) (node (node (lf 1302559) (lf 128649974693912) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 1035927976699035702) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1603336999258325028) (lf 12349423658) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3490121)) (node (node (lf 10773348923200854310916) (lf 16643981352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 116554004594760) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 828752500785184780) (lf 62129856929895) (lf 62129856929895)) (lf 3359091)))) (node (node (node (node (lf 155659) (lf 9059893259) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 1080980466318344232) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495239061920055308) (lf 1008922871206674508) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 140203773485263) (lf 7969687075554907602964) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187975) (lf 100064618414134) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 8634058105779951190060) (lf 16040583343) (lf 16040583343)) (node (lf 1098997070630109332) (lf 8855491120846208843872) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114783975) (lf 1044925284241145888) (lf 17114783975) (lf 17114783975))) (node (node (lf 84023517546408279781031942) (lf 1008900880973791256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644513974) (lf 136353669906516) (lf 16644513974) (lf 16644513974)) (node (lf 123710025195727) (lf 107762206408726) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 882809992917844030) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 105563585773596) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 8486511180285328752694) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 107764890763326) (lf 131407143526567) (lf 131407143526567)) (lf 3408215))) (node (node (node (lf 1335443) (lf 139647037456408) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 11543347244) (lf 15772016811) (lf 15772016811)) (node (lf 14966972619) (lf 1144037459110920268) (lf 14966972619) (lf 14966972619)) (node (lf 132507192107217) (lf 828759098391920660) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3288473613) (lf 128649974579211) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 119858981978166) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882133) (lf 1103472078591655956) (lf 66526426882133) (lf 66526426882133)) (node (lf 2007277) (lf 1044928583044513828) (lf 2007277) (lf 2007277))) (node (node (lf 10671595675) (lf 17046683672) (lf 10671595675) (lf 10671595675)) (node (lf 69823216672815) (lf 139652607492186) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 96767761055776) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 127557308973136) (lf 3195179) (lf 3195179))) (node (node (lf 123705863938193) (lf 8855301932278463594524) (lf 123705863938193) (lf 123705863938193)) (node (lf 116561454579844) (lf 954868679890862144) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925227) (lf 122059079008326) (lf 1925227) (lf 1925227)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 12885426183) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 9371765739143089799212) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298487312) (lf 1008922871475208276) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974899) (lf 8191093041535610290198) (lf 974899) (lf 974899))) (node (node (lf 3422740499) (lf 119855827943514) (lf 3422740499) (lf 3422740499)) (node (lf 1466531) (lf 128655746220096) (lf 1466531) (lf 1466531)) (node (lf 66526963769369) (lf 93467883945996) (lf 66526963769369) (lf 66526963769369)) (node (lf 1148553160883421374) (lf 1044942876695887908) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 2214830093) (lf 5771984920) (lf 2214830093) (lf 2214830093)) (node (lf 12819292319) (lf 131957099724906) (lf 12819292319) (lf 12819292319)) (node (lf 1859683) (lf 114360215797796) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 8191291226307494019142) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 12214255656) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 9371954901322555981888) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411765419) (lf 828743704692031500) (lf 131407411765419) (lf 131407411765419)) (lf 3211631))) (node (node (node (lf 1663115) (lf 1138788) (lf 1663115) (lf 1663115)) (node (lf 4228259887) (lf 1008900880974053420) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1080992560946430038) (lf 14295916739) (lf 14295916739)) (node (lf 2040053) (lf 8191264178321450680342) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670547) (lf 85768618082328) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 704588) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 12349243412) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 127555698245674) (lf 3260687) (lf 3260687))) (node (node (lf 6375612447) (lf 1035951066443415576) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 954863182198439990) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808365607) (lf 15570649130) (lf 61029808365607) (lf 61029808365607)) (lf 3342667)) (node (node (lf 11074289796) (lf 105558888153128) (lf 11074289796) (lf 11074289796)) (node (lf 129206509461699) (lf 1144030862041055304) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574767) (lf 7453250294686092181516) (lf 69826572574767) (lf 69826572574767)) (lf 3252619)))) (node (node (node (node (lf 1106053) (lf 196615) (lf 1106053) (lf 1106053)) (node (lf 162730942472228) (lf 1035947767908483112) (lf 162730942472228) (lf 162730942472228)) (node (lf 6376005711) (lf 1117009263874179148) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762366017742) (lf 6493974571253223391252) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302667) (lf 981884783385329718) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 8486511174787770613804) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775721031) (lf 9372063010803357253738) (lf 52232775721031) (lf 52232775721031)) (node (lf 206716307161176) (lf 7969876233336327274528) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 100066162565254) (lf 12885426200) (lf 100066162565254) (lf 100066162565254)) (node (lf 12819259547) (lf 819286) (lf 12819259547) (lf 12819259547)) (node (lf 140202833862815) (lf 122055857782806) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277089) (lf 936856486981271620) (lf 3277089) (lf 3277089))) (node (node (lf 53328528777241) (lf 10469687324) (lf 53328528777241) (lf 53328528777241)) (node (lf 8338874188302428700867) (lf 9371999931821271629878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 122058542137406) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391835))) (node (node (node (lf 1089541) (lf 94567328481320) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 123156845821996) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 139646433263692) (lf 16040845519) (lf 16040845519)) (node (lf 132507191877809) (lf 999900282278887444) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5436219409) (lf 128649974611979) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 128655075131446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332287348761) (lf 1103512760522489876) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640414) (lf 1044931881579446308) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14698143899) (lf 1144019866924613656) (lf 14698143899) (lf 14698143899)) (node (lf 96114251527134608588390430) (lf 131956428636256) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457250336) (lf 114359947362336) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326251) (lf 1044942878440718398) (lf 3326251) (lf 3326251))) (node (node (lf 1008894837821505680) (lf 8265123215508996046876) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14228693124) (lf 8855392024062220468288) (lf 14228693124) (lf 14228693124)) (node (lf 1630363545429098570) (lf 118760812511306) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457381))) (node (node (node (lf 319495) (lf 1138760) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 864785692227010604) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329751184) (lf 9371999948313946046548) (lf 123159329751184) (lf 123159329751184)) (node (lf 1666396739890462770) (lf 891813891356016662) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403094675) (lf 1080987064931844192) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 622664) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354476007636) (lf 108861046964236) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 1044949473765752868) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397517) (lf 116554004594712) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551833775) (lf 139654083887216) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772475619) (lf 12349390886) (lf 15772475619) (lf 15772475619)) (node (lf 3342661) (lf 8191291228506517274698) (lf 3342661) (lf 3342661))) (node (node (lf 15235080355) (lf 14227767336) (lf 15235080355) (lf 15235080355)) (node (lf 12101460473106039095364) (lf 116553870311496) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1071986469458493610) (lf 7969669056758351577100) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3342703))) (node (node (node (lf 81000833945388945089052676) (lf 15704342539) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243495) (lf 1116987273641558060) (lf 4228243495) (lf 4228243495)) (node (lf 981901281160872082) (lf 1008926170010091610) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8121147495) (lf 8191327228716233981974) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558232961156) (lf 1144000075715018776) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015642841255) (lf 15435874380) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 111060607123476) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195157) (lf 936849889374634032) (lf 3195157) (lf 3195157))) (node (node (lf 4228112407) (lf 1117021358502264856) (lf 4228112407) (lf 4228112407)) (node (lf 106115221553312) (lf 1080963973643862070) (lf 106115221553312) (lf 106115221553312)) (node (lf 13208400242012121219142) (lf 114361021104176) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457357)) (node (node (lf 56628540153895) (lf 1053947873035026472) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053955576127045770) (lf 128649974693960) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110621361578709332299202606) (lf 882806691430170636) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 9060286488) (lf 1597573) (lf 1597573)) (node (lf 10994736874783047434250) (lf 128649974808616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989319) (lf 128649974693964) (lf 6375989319) (lf 6375989319)) (node (lf 9372026984762097385646) (lf 6125057704176870785044) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1433735) (lf 1116992772206690358) (lf 1433735) (lf 1433735)) (node (lf 62125695672337) (lf 1116987273641754668) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 16443031590) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775456473) (lf 7969930276531855818784) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 48930482233367) (lf 704536) (lf 48930482233367) (lf 48930482233367)) (node (lf 12752142490) (lf 16643981398) (lf 12752142490) (lf 12752142490)) (node (lf 1008928926708908190) (lf 12349292570) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 1071964475802632260) (lf 3227943) (lf 3227943))) (node (node (lf 87045020344130017658339344) (lf 126454307012636) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734412161093) (lf 1008911876090298432) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 114362363281476) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277151))) (node (node (node (lf 2483200005) (lf 105562176487464) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 131952938975276) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1117024657037197388) (lf 53331750395977) (lf 53331750395977)) (node (lf 132506789224625) (lf 8191291198819703324692) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879587985) (lf 1144030862041055239) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564880016) (lf 12885491776) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 53332287332425) (lf 1103500669249847366) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310388959) (lf 972878685588357156) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 18143888236565) (lf 123151745351704) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575583) (lf 15704342628) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179297) (lf 130852622024736) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309875) (lf 7969930296323065118788) (lf 3309875) (lf 3309875))) (node (node (lf 1335331) (lf 9371954881531346681884) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1053947873035206720) (lf 56630151028807) (lf 56630151028807)) (node (lf 13355938164155175485482) (lf 15570960464) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3408231))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (node (lf 792728653582860428) (lf 8486367059599694495788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131956429430928) (lf 1117012562409111638) (lf 131956429430928) (lf 131956429430928)) (node (lf 2007219) (lf 999900282413105174) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 85764591550488) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 15033172040) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1794139) (lf 122055186694156) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 999900283486847014) (lf 3514795) (lf 3514795))) (node (node (lf 87971467575444) (lf 1117009263874179096) (lf 87971467575444) (lf 87971467575444)) (node (lf 4362592305) (lf 864791189785149494) (lf 4362592305) (lf 4362592305)) (node (lf 15772442787) (lf 118758396592166) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 1044957173300052048) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 819240) (lf 1351717) (lf 1351717)) (node (lf 50033081294923) (lf 128649974612040) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726061) (lf 6051252709085342334988) (lf 15906726061) (lf 15906726061)) (lf 3457393))) (node (node (node (lf 95118293049477) (lf 16643981319) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 8634031084182186917932) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522515988) (lf 8855491117547673960538) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8523800663) (lf 7969714100451206758426) (lf 8523800663) (lf 8523800663))) (node (node (lf 30238247673875) (lf 123151745089560) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 17046683724) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701915) (lf 15570468884) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 7969876242132420296752) (lf 3211543) (lf 3211543))) (node (node (lf 10805829783) (lf 1116978477548240924) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 981884780365398070) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643271) (lf 13154844740) (lf 128108608643271) (lf 128108608643271)) (lf 3244369)) (node (node (lf 100617059360931) (lf 126450682921000) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535388921925) (lf 1080983764853276744) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 1044943974596919308) (lf 132507192090831) (lf 132507192090831)) (lf 3219847))))) (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 981901273039798312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12248998395249496195084) (lf 139646433263688) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485287) (lf 6051225691885624573972) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 647179) (lf 17046683659) (lf 647179) (lf 647179)) (node (lf 16040452267) (lf 1080958476085805100) (lf 16040452267) (lf 16040452267)) (node (lf 117112149942421) (lf 1080987063388242016) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 828752502127362080) (lf 17114800375) (lf 17114800375))) (node (node (lf 47832446984211) (lf 94563100622872) (lf 47832446984211) (lf 47832446984211)) (node (lf 12886417590) (lf 126458065109076) (lf 12886417590) (lf 12886417590)) (node (lf 69825364451359) (lf 96767089967126) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244315) (lf 1044949474571059248) (lf 3244315) (lf 3244315))) (node (node (lf 14966579355) (lf 8264916049926136627228) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 1116992771199778870) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 14899675230) (lf 135805324288199) (lf 135805324288199)) (lf 3473749))) (node (node (node (lf 1204363) (lf 126452897726488) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 100067101294636) (lf 15772000427) (lf 15772000427)) (node (lf 14966989007) (lf 123152013983820) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792661942320) (lf 7969741118750436147220) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7600842271574581133446) (lf 5100863495) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 12214435894) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 16443441240) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933496) (lf 8191102056431446442020) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404098780955983101962) (lf 15704342552) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 368669) (lf 128657491050586) (lf 368669) (lf 368669)) (node (lf 1843297) (lf 15570518042) (lf 1843297) (lf 1843297)) (node (lf 3424553) (lf 972888582535184458) (lf 3424553) (lf 3424553))) (node (node (lf 123705863954589) (lf 9150404801462079504412) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042021381) (lf 105559827775552) (lf 55531042021381) (lf 55531042021381)) (node (lf 16644907238) (lf 111063962566726) (lf 16644907238) (lf 16644907238)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 94563771711499) (lf 13221601413) (lf 13221601413)) (node (lf 3020201997) (lf 7822239236948668891180) (lf 3020201997) (lf 3020201997)) (node (lf 62127843385361) (lf 1080980466318360660) (lf 62127843385361) (lf 62127843385361)) (node (lf 1085497268139327664) (lf 828752501456273430) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1812111379) (lf 131950455947350) (lf 1812111379) (lf 1812111379)) (node (lf 1499315) (lf 123158187999296) (lf 1499315) (lf 1499315)) (node (lf 66526426865689) (lf 84671790792716) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204243271870) (lf 8191210142822503530532) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1946378253) (lf 136347495497752) (lf 1946378253) (lf 1946378253)) (node (lf 140200686117039) (lf 131956831289446) (lf 140200686117039) (lf 140200686117039)) (node (lf 123709957996704) (lf 104464611000356) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309887) (lf 1071984267817238596) (lf 3309887) (lf 3309887))) (node (node (lf 6644097059) (lf 94564711235624) (lf 6644097059) (lf 6644097059)) (node (lf 126457193447558) (lf 8486511185782886891584) (lf 126457193447558) (lf 126457193447558)) (node (lf 130307900137643) (lf 15571075166) (lf 130307900137643) (lf 130307900137643)) (lf 3441003))) (node (node (node (lf 1155211) (lf 14630871130) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 94564711465004) (lf 1433647) (lf 1433647)) (node (lf 5839151123) (lf 131948912345174) (lf 5839151123) (lf 5839151123)) (node (lf 1859763) (lf 1044942875756363798) (lf 1859763) (lf 1859763))) (node (node (lf 46731190542357) (lf 954848888546885656) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 16643981384) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558295504352788506) (lf 90169885884436) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162383) (lf 828759099868315690) (lf 3162383) (lf 3162383))) (node (node (lf 2214846491) (lf 136347495612440) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 1053942375476953142) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603336999258325028) (lf 107763548586026) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3195211)) (node (node (lf 94569074278532) (lf 17046683688) (lf 94569074278532) (lf 94569074278532)) (node (lf 99740291179273090748661770) (lf 1008922871206674504) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826572574827) (lf 7231862344203410636812) (lf 69826572574827) (lf 69826572574827)) (lf 3391859)))) (node (node (node (node (lf 286739) (lf 85770966892555) (lf 286739) (lf 286739)) (node (lf 1333091880732508196) (lf 128649974693928) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 1035944469373550668) (lf 1695823) (lf 1695823)) (node (lf 140203773485231) (lf 6051252713483388846100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1302673) (lf 100060390408203) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 8855419034664868462636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9002984002601856041108) (lf 9150666047623862812768) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 8781388857392947822624) (lf 17114783927) (lf 17114783927))) (node (node (lf 819742003734659206) (lf 1080958476085461016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 139652204838996) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862875) (lf 108861718052886) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178785) (lf 999903583229689918) (lf 3178785) (lf 3178785))) (node (node (lf 1318945) (lf 10469572636) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 8855446061760190873654) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 108864402407486) (lf 135805726941351) (lf 135805726941351)) (lf 3424599))) (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (node (lf 15771984035) (lf 116559775957036) (lf 15771984035) (lf 15771984035)) (node (lf 16040714443) (lf 126450683117644) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107185) (lf 882806691967041556) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5435957261) (lf 136348502523976) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 123157516910646) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106603545) (lf 1103486372243030036) (lf 48934106603545) (lf 48934106603545)) (node (lf 1999084) (lf 828759099465662500) (lf 1999084) (lf 1999084))) (node (node (lf 120407194837147) (lf 105558888153112) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216672799) (lf 15033204832) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332287299617) (lf 12349341728) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 999917876880851032) (lf 3244331) (lf 3244331))) (node (node (lf 123708011454621) (lf 9371810766343270563868) (lf 123708011454621) (lf 123708011454621)) (node (lf 13222035588) (lf 8265096213702441074752) (lf 13222035588) (lf 13222035588)) (node (lf 61030076801099) (lf 15570878534) (lf 61030076801099) (lf 61030076801099)) (lf 3375461))) (node (node (node (lf 882795696851353733) (lf 12885426187) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 130304007577771) (lf 864785691287486508) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353743) (lf 9150593983432754987092) (lf 132506252353743) (lf 132506252353743)) (node (lf 811091) (lf 7231889371298733047830) (lf 811091) (lf 811091))) (node (node (lf 5570224147) (lf 123152013983751) (lf 5570224147) (lf 5570224147)) (node (lf 1466515) (lf 131954281152576) (lf 1466515) (lf 1466515)) (node (lf 66526426767385) (lf 96766418878476) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195139) (lf 8191246171619522560036) (lf 3195139) (lf 3195139))) (node (node (lf 1946329101) (lf 123151745384472) (lf 1946329101) (lf 1946329101)) (node (lf 17114325175) (lf 136355146301546) (lf 17114325175) (lf 17114325175)) (node (lf 6913040483) (lf 118758262374436) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 1044949476047454278) (lf 3547567) (lf 3547567))) (node (node (lf 15235063971) (lf 12885426216) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1053947873035321408) (lf 48933166964805) (lf 48933166964805)) (node (lf 129207851638955) (lf 7231790286609372577804) (lf 129207851638955) (lf 129207851638955)) (lf 3260783))) (node (node (node (lf 1155085) (lf 15436177510) (lf 1155085) (lf 1155085)) (node (lf 7449485359) (lf 94564711497772) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 1117021358502264918) (lf 14295916691) (lf 14295916691)) (node (lf 2007253) (lf 7969930271034297679894) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670533) (lf 1035913683047514136) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505339063) (lf 14630469708) (lf 135802505339063) (lf 135802505339063)) (node (lf 122060489244874) (lf 104463537258516) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293455) (lf 7453367404769078444074) (lf 3293455) (lf 3293455))) (node (node (lf 2080595991) (lf 1080987063388209176) (lf 2080595991) (lf 2080595991)) (node (lf 106115624272048) (lf 100061330112566) (lf 106115624272048) (lf 106115624272048)) (node (lf 56631493189671) (lf 12349472816) (lf 56631493189671) (lf 56631493189671)) (lf 3375437)) (node (node (lf 94569074278532) (lf 1008911876090232872) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314800843) (lf 119852807929928) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324327) (lf 1044928581433901068) (lf 69826438324327) (lf 69826438324327)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 1105944) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 1080983764853276712) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 1144030862041055308) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762366017710) (lf 828750302298767380) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1433739) (lf 1008906381149601846) (lf 1433739) (lf 1433739)) (node (lf 26941055115281) (lf 8855446056262632734764) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232775720983) (lf 16442884116) (lf 52232775720983) (lf 52232775720983)) (node (lf 25233924214) (lf 1044942876427452448) (lf 25233924214) (lf 25233924214))) (node (node (lf 819742003734659206) (lf 589848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819194011) (lf 15435874390) (lf 12819194011) (lf 12819194011)) (node (lf 140202699612367) (lf 15570485270) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195173) (lf 972885284000301124) (lf 3195173) (lf 3195173))) (node (node (lf 53330676293661) (lf 119857237147676) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 9150666024534118629430) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 15570812990) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3440987))) (node (node (node (lf 1409392645) (lf 327687) (lf 1409392645) (lf 1409392645)) (node (lf 3288703019) (lf 11543543852) (lf 3288703019) (lf 3288703019)) (node (lf 1712209) (lf 1080990361923141708) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 1071957876316946452) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10805715085) (lf 136348502523980) (lf 10805715085) (lf 10805715085)) (node (lf 1080969475564880044) (lf 131953610063926) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 66526426882121) (lf 1103489671583268896) (lf 66526426882121) (lf 66526426882121)) (node (lf 1720444884563640382) (lf 855785095276511268) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14698111123) (lf 5100863512) (lf 14698111123) (lf 14698111123)) (node (lf 11732696719070564040734) (lf 136354475212896) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12986944728738332016672) (lf 118757993938976) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440941) (lf 8191246189211708604484) (lf 3440941) (lf 3440941))) (node (node (lf 1008911880453079196) (lf 9371927859933582409756) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 15570911306) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506533))) (node (node (node (lf 581639) (lf 622599) (lf 581639) (lf 581639)) (node (lf 130304007577765) (lf 8043645201829859950636) (lf 130304007577765) (lf 130304007577765)) (node (lf 131955422773392) (lf 119853479051350) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023669) (lf 909828289865531414) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 1117015861950873696) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 14227767368) (lf 34638307581975) (lf 34638307581975)) (node (lf 16644776148) (lf 111060070252556) (lf 16644776148) (lf 16644776148)) (node (lf 3326211) (lf 8781587017975575740452) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 1008922871206674456) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551833759) (lf 139654620758136) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007363) (lf 107763280150566) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 8191327257303536304202) (lf 3211591) (lf 3211591))) (node (node (lf 12013887651) (lf 704552) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061188665412) (lf 5771984968) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1062978719843958954) (lf 6051225687487578062860) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3375473))) (node (node (node (lf 81000834017446539126980612) (lf 15704612970) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 1144008871808434220) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 9150593986731289870426) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 6051252716781923729434) (lf 8121147479) (lf 8121147479))) (node (node (lf 954848892909928580) (lf 94560953106456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 15704342604) (lf 135802505322663) (lf 135802505322663)) (node (lf 999919527894007962) (lf 114359142055956) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227925) (lf 127555698294832) (lf 3227925) (lf 3227925))) (node (node (lf 6375596055) (lf 10469310492) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 1116992771199696950) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 118759067680816) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490125)) (node (node (lf 88858040197222780681601030) (lf 5100863528) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173398212746) (lf 136347495612488) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 110621361574202983892762670) (lf 909828289194442764) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 9060319256) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 131948912345128) (lf 11745468587) (lf 11745468587)) (node (lf 7449731143) (lf 131948912230476) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 7231862348601457147924) (lf 1974385) (lf 1974385))) (node (node (lf 1695879) (lf 105562176553024) (lf 1695879) (lf 1695879)) (node (lf 62126769446953) (lf 8855473077860397006892) (lf 62126769446953) (lf 62126769446953)) (node (lf 65426780905495) (lf 2007224) (lf 65426780905495) (lf 65426780905495)) (node (lf 136905775456441) (lf 1044949473497317408) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 48930482233365) (lf 14630469656) (lf 48930482233365) (lf 48930482233365)) (node (lf 12752076954) (lf 17046683734) (lf 12752076954) (lf 12752076954)) (node (lf 1144037465621479582) (lf 107762474844186) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260711) (lf 972886383511928902) (lf 3260711) (lf 3260711))) (node (node (lf 87046200935750735069642768) (lf 128653330300956) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55530505183301) (lf 1116998268757803072) (lf 55530505183301) (lf 55530505183301)) (node (lf 136905372803303) (lf 118760409858116) (lf 136905372803303) (lf 136905372803303)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 9060401192) (lf 4630683653) (lf 4630683653)) (node (lf 3020251149) (lf 136350985551916) (lf 3020251149) (lf 3020251149)) (node (lf 62127843418185) (lf 981901273039814740) (lf 62127843418185) (lf 62127843418185)) (node (lf 1085498367919587536) (lf 5903651740395191353366) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14027071633) (lf 119855827861590) (lf 14027071633) (lf 14027071633)) (node (lf 1080969475564863632) (lf 12885524544) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769429) (lf 1103503968455868496) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204310388927) (lf 127555698196516) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 18143888236557) (lf 6711476248) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341567) (lf 16107044964) (lf 17114341567) (lf 17114341567)) (node (lf 123710025113761) (lf 91270471270436) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359031) (lf 8191291225207982391364) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 11543085096) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 1080969471202082880) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407546245347) (lf 130855843250256) (lf 131407546245347) (lf 131407546245347)) (lf 3424615))) (node (node (node (lf 106507) (lf 14227767307) (lf 106507) (lf 106507)) (node (lf 1062946280693907620) (lf 94563100852268) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1728595) (lf 123152013983830) (lf 1728595) (lf 1728595)) (node (lf 2023651) (lf 127555698081814) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 774704900767711256) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 819272) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 15570403340) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 127555698212902) (lf 3383707) (lf 3383707))) (node (node (lf 87971467575436) (lf 119852807929880) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362592289) (lf 8043645207327418089526) (lf 4362592289) (lf 4362592289)) (node (lf 1053968771877191842) (lf 122056931524646) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3408201) (lf 8781650092559614853200) (lf 3408201) (lf 3408201))) (node (node (lf 55528088969251) (lf 15435874344) (lf 55528088969251) (lf 55528088969251)) (node (lf 50032947060803) (lf 131948912148552) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175177901) (lf 828750301761896460) (lf 16175177901) (lf 16175177901)) (lf 3482023))) (node (node (node (lf 702640716170477700) (lf 16644104312) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819243183) (lf 8855392013067104190508) (lf 12819243183) (lf 12819243183)) (node (lf 1531270608053633044) (lf 9150639022727563657306) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800631) (lf 972878684917268506) (lf 8523800631) (lf 8523800631))) (node (node (lf 47830433718291) (lf 131948911853592) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076626847213796245654) (lf 14227783764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701911) (lf 130851816718356) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 1044942877501194288) (lf 3227927) (lf 3227927))) (node (node (lf 12819112095) (lf 94568469331996) (lf 12819112095) (lf 12819112095)) (node (lf 5570617411) (lf 1008906378532274230) (lf 5570617411) (lf 5570617411)) (node (lf 128108608643239) (lf 13289062470) (lf 128108608643239) (lf 128108608643239)) (lf 3342673)) (node (node (lf 127005875298467) (lf 128649974612008) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 1144034160575987784) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192090799) (lf 5903633724897170210836) (lf 132507192090799) (lf 132507192090799)) (lf 3416479))))) (node (node (node (node (node (lf 286727) (lf 3473791) (lf 286727) (lf 286727)) (node (lf 1035927981531652230) (lf 116554944118824) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1495239061920104460) (lf 1117021358502264904) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 131407411994831) (lf 6125012668180596998164) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 81605370723245044590002182) (lf 864791193073483830) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 1144008871808516140) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 8855473106447699329120) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 7010501426313609642016) (lf 16712130791) (lf 16712130791))) (node (node (lf 84022336846697872777953286) (lf 94563771711512) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 128657088397396) (lf 136352328261814) (lf 136352328261814)) (node (lf 105784551419033653416149022) (lf 12349259798) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 8191327243009885143088) (lf 3277083) (lf 3277083))) (node (node (lf 12819095703) (lf 774704904525938716) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 981884781036519478) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288167) (lf 1900728) (lf 135805324288167) (lf 135805324288167)) (lf 3490133))) (node (node (node (lf 1335435) (lf 131950455947288) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 105564659515436) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 1035951066443415628) (lf 16040730831) (lf 16040730831)) (node (lf 202317723467824) (lf 1044926382947483668) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1187857) (lf 9060401224) (lf 1187857) (lf 1187857)) (node (lf 132503030849709) (lf 116560447045686) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287348821) (lf 16443490398) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521802424) (lf 1044926384021225508) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590831888008332066826) (lf 16107044888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 131956025983066) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 90170691190816) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457321) (lf 127556906319946) (lf 3457321) (lf 3457321))) (node (node (lf 123708011454623) (lf 864776896133988380) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 1053947873035124800) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136355549880550) (lf 114362497499206) (lf 136355549880550) (lf 136355549880550)) (lf 3473761))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 11074183301) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 819749695953223724) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 101553310987325458780586000) (lf 1117009263874195540) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 974947) (lf 7231862349700968775702) (lf 974947) (lf 974947))) (node (node (lf 3422724115) (lf 136348502523990) (lf 3422724115) (lf 3422724115)) (node (lf 12282388643) (lf 12885721152) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 87970325725196) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204243140798) (lf 1044939578160955428) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 18143888187405) (lf 139646433034264) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117023) (lf 136354877866086) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976446263456) (lf 107763145932836) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3350935) (lf 7674755370644922777670) (lf 3350935) (lf 3350935))) (node (node (lf 11208532131) (lf 1035922479140667432) (lf 11208532131) (lf 11208532131)) (node (lf 126457663250566) (lf 8855446067257749012544) (lf 126457663250566) (lf 126457663250566)) (node (lf 131407411962059) (lf 15973810286) (lf 131407411962059) (lf 131407411962059)) (lf 3457387))) (node (node (node (lf 1269899) (lf 15033524320) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 1080958476085690412) (lf 3288719403) (lf 3288719403)) (node (lf 6107586579) (lf 139646433263702) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 7969885235038023893014) (lf 1728691) (lf 1728691))) (node (node (lf 10182728842672787832836) (lf 85767678558232) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 101717107957911) (lf 17046683720) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 91269397528596) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 1044931881982099498) (lf 3211535) (lf 3211535))) (node (node (lf 2214846487) (lf 139646433148952) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 1080963973643829302) (lf 106115691389089) (lf 106115691389089)) (node (lf 195719848296484) (lf 108863060230186) (lf 195719848296484) (lf 195719848296484)) (lf 3244363)) (node (node (lf 11544076450) (lf 100061329932328) (lf 11544076450) (lf 11544076450)) (node (lf 99740291233317385788735498) (lf 1080980466318344264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826572574823) (lf 1044925282898968588) (lf 69826572574823) (lf 69826572574823)) (lf 3424627)))) (node (node (node (node (lf 548883) (lf 9060401163) (lf 548883) (lf 548883)) (node (lf 162730472685604) (lf 131948912230440) (lf 162730472685604) (lf 162730472685604)) (node (lf 5436465227) (lf 1053958868151468108) (lf 5436465227) (lf 5436465227)) (node (lf 140203773452495) (lf 6125039689778361270292) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433745) (lf 100064618446902) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 9371927868729675431980) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 9372063005305799114848) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 936849888300892192) (lf 16577781943) (lf 16577781943))) (node (node (lf 86871553228934) (lf 1144008871808172056) (lf 86871553228934) (lf 86871553228934)) (node (lf 16644571321) (lf 14630469718) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195679) (lf 114359276273686) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211553) (lf 127556101013566) (lf 3211553) (lf 3211553))) (node (node (lf 53328528793625) (lf 10469605404) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161633475) (lf 1080963973644058678) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 114361960628286) (lf 131407143297191) (lf 131407143297191)) (lf 3490135))) (node (node (node (lf 1597603) (lf 85770967285788) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 11543429164) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 131948912345164) (lf 14966972615) (lf 14966972615)) (node (lf 132507192074449) (lf 891813891221798932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3288604689) (lf 9060401228) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 12214632502) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348809) (lf 1103503964429336596) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 7231916400593078714404) (lf 2089087) (lf 2089087))) (node (node (lf 10537361555) (lf 1035933474257109016) (lf 10537361555) (lf 10537361555)) (node (lf 11732417495893667069982) (lf 126458870415456) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1585320401457315920) (lf 107762877497376) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3260715) (lf 1071975470918910040) (lf 3260715) (lf 3260715))) (node (node (lf 123708011454609) (lf 1144000075715411996) (lf 123708011454609) (lf 123708011454609)) (node (lf 116561454579844) (lf 8486457142587358347328) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076604459) (lf 130855172161606) (lf 61030076604459) (lf 61030076604459)) (lf 3391845))) (node (node (node (lf 1105927) (lf 1105992) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 864785691555921964) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353681) (lf 1080980466318475348) (lf 132506252353681) (lf 132506252353681)) (node (lf 811059) (lf 7231916392896497319958) (lf 811059) (lf 811059))) (node (node (lf 3422773267) (lf 123154362826848) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 136352327729216) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 12349177868) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227907) (lf 1044943976207532068) (lf 3227907) (lf 3227907))) (node (node (lf 10477894764999764770828) (lf 6711509016) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 17114325167) (lf 139653681234026) (lf 17114325167) (lf 17114325167)) (node (lf 7181475939) (lf 122056797306916) (lf 7181475939) (lf 7181475939)) (node (lf 3195205) (lf 1044953874094030918) (lf 3195205) (lf 3195205))) (node (node (lf 11476983971) (lf 589864) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 1080969471202197568) (lf 48933703852103) (lf 48933703852103)) (node (lf 1071986469458690250) (lf 7969660049559096819724) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3285391))) (node (node (node (lf 42334217805837) (lf 15704342535) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 1053936877918847020) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 1144046255204073558) (lf 14698569923) (lf 14698569923)) (node (lf 2023543) (lf 8191291199919214952470) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 1053928081825431576) (lf 85771907383428) (lf 85771907383428)) (node (lf 101717107859607) (lf 15033172044) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244826) (lf 107762072190996) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326223) (lf 1044942877098541098) (lf 3326223) (lf 3326223))) (node (node (lf 4228112411) (lf 1144037459110920216) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272032) (lf 1008906378532192310) (lf 106115624272032) (lf 106115624272032)) (node (lf 61029808136231) (lf 107763951239216) (lf 61029808136231) (lf 61029808136231)) (lf 3391821)) (node (node (lf 11544076420) (lf 105559827677224) (lf 11544076420) (lf 11544076420)) (node (lf 129207314768067) (lf 123151745466440) (lf 129207314768067) (lf 129207314768067)) (node (lf 110620845065368920025317422) (lf 828759097855049740) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 1138712) (lf 1204357) (lf 1204357)) (node (lf 10994466657705893576714) (lf 1053965465221333032) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5302214727) (lf 123151745466444) (lf 5302214727) (lf 5302214727)) (node (lf 8855513644349823500462) (lf 7674566191972782178324) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695883) (lf 1035927978913873974) (lf 1695883) (lf 1695883)) (node (lf 62125695672361) (lf 9150593961442522431532) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 16442900502) (lf 48934106488855) (lf 48934106488855)) (node (lf 206716307161176) (lf 7969903254934091546656) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768341) (lf 622616) (lf 18143619768341) (lf 18143619768341)) (node (lf 12013887643) (lf 15704342614) (lf 12013887643) (lf 12013887643)) (node (lf 140202699612319) (lf 130851950936086) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227941) (lf 999906881764573252) (lf 3227941) (lf 3227941))) (node (node (lf 53328528744465) (lf 123155772080156) (lf 53328528744465) (lf 53328528744465)) (node (lf 55530505150531) (lf 105558217130048) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076843046387410583718) (lf 108864805060676) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473755))) (node (node (node (lf 2483134469) (lf 327691) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 126455380754476) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 1117021358502264908) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057856689) (lf 1044942875622146068) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456909) (lf 139647037456460) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 136351656640566) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48934106505241) (lf 134702523777060) (lf 48934106505241) (lf 48934106505241)) (node (lf 1720444884563509310) (lf 882806693040783396) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 8043492070650799079562) (lf 116553870278680) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575607) (lf 139653010145376) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401054597152) (lf 122056528871456) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178801) (lf 1044943978355015748) (lf 3178801) (lf 3178801))) (node (node (lf 1008911880453079184) (lf 8486511165991677591580) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 47833655337027) (lf 9371900858127027437632) (lf 47833655337027) (lf 47833655337027)) (node (lf 1630363545428901930) (lf 118761215164496) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3539301))) (node (node (node (lf 1237127) (lf 1105996) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 8265006130714777223212) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898670224) (lf 1053962166686400598) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007267) (lf 936849887629803542) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 136348502524004) (lf 14161191059) (lf 14161191059)) (node (lf 65425170161687) (lf 704584) (lf 65425170161687) (lf 65425170161687)) (node (lf 16644833497) (lf 114358605185036) (lf 16644833497) (lf 16644833497)) (node (lf 3350935) (lf 1044957170347261988) (lf 3350935) (lf 3350935))) (node (node (lf 88521223348365) (lf 116554944118808) (lf 88521223348365) (lf 88521223348365)) (node (lf 9371810785588483047582) (lf 864791188845625398) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007331) (lf 108862791794726) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 8191327260602071187536) (lf 3227975) (lf 3227975))) (node (node (lf 15235113123) (lf 14630469672) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061658452036) (lf 119852807848008) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1071985919098699946) (lf 828747003226963980) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408241))) (node (node (node (lf 86321394720901) (lf 16107044875) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449600047) (lf 954857684774584364) (lf 7449600047) (lf 7449600047)) (node (lf 48933972254741) (lf 1053962166686482522) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 828750302701420570) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558702747780) (lf 327704) (lf 116558702747780) (lf 116558702747780)) (node (lf 7010591510958326464662) (lf 16107044940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 118757188632596) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 1071957878195994672) (lf 3277077) (lf 3277077))) (node (node (lf 6375858207) (lf 864776894657396764) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 8043735279319965663286) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 15570698288) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3178833)) (node (node (lf 88859811084653856798556166) (lf 116553870311464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 139646433149000) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192090855) (lf 936849886958714892) (lf 132507192090855) (lf 132507192090855)) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 9060401176) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 136347495727144) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449862223) (lf 139646433149004) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 7305649324896429572116) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433759) (lf 105562176667712) (lf 1433759) (lf 1433759)) (node (lf 62125695639569) (lf 9150666019036560490540) (lf 62125695639569) (lf 62125695639569)) (node (lf 103367511432038939215151174) (lf 16443277380) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905775325369) (lf 8191327234213792120864) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10330573015638421454868) (lf 15033171992) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 11946770586) (lf 123159932829786) (lf 11946770586) (lf 11946770586)) (node (lf 9371954918371161129118) (lf 108861986488346) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309863) (lf 999907981276201030) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919820304) (lf 131951865233436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 42336097181701) (lf 954868679756578880) (lf 42336097181701) (lf 42336097181701)) (node (lf 136355549880550) (lf 122058944790596) (lf 136355549880550) (lf 136355549880550)) (lf 3342687))) (node (node (node (lf 4630814725) (lf 123154362794024) (lf 4630814725) (lf 4630814725)) (node (lf 3288703013) (lf 139649520484396) (lf 3288703013) (lf 3288703013)) (node (lf 62128917192781) (lf 1008922871206690900) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919587504) (lf 7010456384819777716246) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14027202705) (lf 123154362794070) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 116561118134336) (lf 1466419) (lf 1466419)) (node (lf 53332287332377) (lf 134705745428568) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310257855) (lf 1071957877390688292) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214830107) (lf 126450682888216) (lf 2214830107) (lf 2214830107)) (node (lf 106115691372719) (lf 16643981412) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709622460577) (lf 93469494558756) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162431) (lf 1044949475913236548) (lf 3162431) (lf 3162431))) (node (node (lf 2885984291) (lf 954857684640038952) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 981890278594658368) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245323) (lf 122060286967896) (lf 131407546245323) (lf 131407546245323)) (lf 3457383))) (node (node (node (lf 221195) (lf 1106006) (lf 221195) (lf 221195)) (node (lf 1062946280693907596) (lf 94563771940908) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5839167571) (lf 1080987063388209238) (lf 5839167571) (lf 5839167571)) (node (lf 2023635) (lf 1071957876451164182) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 10469212184) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 15435874376) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 82473304375316) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178765) (lf 7969876236634862157862) (lf 3178765) (lf 3178765))) (node (node (lf 86321998758028) (lf 123151745466392) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356162593) (lf 100060658991158) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848542276) (lf 15570616358) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424585) (lf 1071984268622544976) (lf 3424585) (lf 3424585))) (node (node (lf 55528357437477) (lf 15704342568) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 136347495530568) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957302050988) (lf 7674566187574735667212) (lf 131957302050988) (lf 131957302050988)) (lf 3506545))) (node (node (node (lf 774698310208405636) (lf 16643981323) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 9371900847131911159852) (lf 16040468655) (lf 16040468655)) (node (lf 1531272257522401300) (lf 9372063002007264231514) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 127555698114586) (lf 7986798679) (lf 7986798679))) (node (node (lf 30238650343447) (lf 11543085080) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651826838) (lf 119860995244116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701903) (lf 87970996813846) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277079) (lf 1044943977012838448) (lf 3277079) (lf 3277079))) (node (node (lf 14966595743) (lf 7084324429206577840156) (lf 14966595743) (lf 14966595743)) (node (lf 6644359235) (lf 100062269718582) (lf 6644359235) (lf 6644359235)) (node (lf 135805726957799) (lf 13557497930) (lf 135805726957799) (lf 135805726957799)) (lf 3375445)) (node (node (lf 127005875364007) (lf 131948912148520) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 1117015860944044104) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203907735783) (lf 828744804740546580) (lf 140203907735783) (lf 140203907735783)) (lf 3359103))))) (node (node (node (node (node (lf 548871) (lf 3506559) (lf 548871) (lf 548871)) (node (lf 8486322024707295297670) (lf 1053958868151468072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 1117024657037197384) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131407411994799) (lf 828747003763834900) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187979) (lf 100060390408199) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 981879283478380588) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109380) (lf 9371981940512506298464) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130743) (lf 8191093047033168429088) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517438318590189256710) (lf 981879282806915096) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 136352328261814) (lf 131955623329876) (lf 136352328261814) (lf 136352328261814)) (node (lf 105785658228184424395685918) (lf 104463671476246) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293467) (lf 1044953872617635888) (lf 3293467) (lf 3293467))) (node (node (lf 14966579351) (lf 100066027552796) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 8634058111277509328950) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 15973417070) (lf 128108608413863) (lf 128108608413863)) (lf 3359063))) (node (node (node (lf 1597579) (lf 136348502523928) (lf 1597579) (lf 1597579)) (node (lf 129204361715875) (lf 11543314476) (lf 129204361715875) (lf 129204361715875)) (node (lf 13893198023) (lf 1117015860944044108) (lf 13893198023) (lf 13893198023)) (node (lf 132507192107241) (lf 828755799856988180) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214731789) (lf 123154362794056) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 12214517814) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603593) (lf 2007272) (lf 48934106603593) (lf 48934106603593)) (node (lf 1121530463204868280) (lf 828755800930730020) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10404368998033136959498) (lf 16643981336) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956087) (lf 136354072559706) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 91270202834976) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522857) (lf 999913478834339920) (lf 3522857) (lf 3522857))) (node (node (lf 106113677893777) (lf 8486367050803601473564) (lf 106113677893777) (lf 106113677893777)) (node (lf 14228693186) (lf 1144019866924712000) (lf 14228693186) (lf 14228693186)) (node (lf 16644964585) (lf 118760544075846) (lf 16644964585) (lf 16644964585)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 12214255627) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 8264961094718503436332) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901283135817486237712) (lf 9150566961834990714964) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 974931) (lf 7969732112650693017622) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 139647037456470) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 126456722931776) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 90169349013516) (lf 53332287234073) (lf 53332287234073)) (node (lf 140203706269886) (lf 8191237164420267802660) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214830101) (lf 116553870311448) (lf 2214830101) (lf 2214830101)) (node (lf 12819292335) (lf 139653412798566) (lf 12819292335) (lf 12819292335)) (node (lf 123709555343520) (lf 108862657576996) (lf 123709555343520) (lf 123709555343520)) (node (lf 3506497) (lf 8191264204709729747014) (lf 3506497) (lf 3506497))) (node (node (lf 11476967587) (lf 1116987273641295912) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177349128326) (lf 9150593972437638709312) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 6051198665889813790732) (lf 131407411962027) (lf 131407411962027)) (lf 3506539))) (node (node (node (lf 1400971) (lf 819211) (lf 1400971) (lf 1400971)) (node (lf 3288719399) (lf 1144008871808401452) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1080990361923141718) (lf 14698586323) (lf 14698586323)) (node (lf 1108019663920054450) (lf 7969903249436533407766) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 83418980732527781374738436) (lf 1008892084880637976) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091751) (lf 14227767372) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 96766955749396) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 972878685991010346) (lf 3244303) (lf 3244303))) (node (node (lf 4228128799) (lf 123152013983768) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 1144014369366540342) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 118758665027626) (lf 1892455) (lf 1892455)) (lf 3293515)) (node (node (lf 94569074278532) (lf 1116992771199516712) (lf 94569074278532) (lf 94569074278532)) (node (lf 120410416439491) (lf 1117009263874179144) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574799) (lf 828755799320117260) (lf 69826572574799) (lf 69826572574799)) (lf 3506547)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060024344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 162730942472230) (lf 119853479051304) (lf 162730942472230) (lf 162730942472230)) (node (lf 5436465223) (lf 1080980466318344268) (lf 5436465223) (lf 5436465223)) (node (lf 140203773452463) (lf 6272613642368306118676) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695889) (lf 100064618528822) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 1008900881242652716) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098997070629994644) (lf 1080990361923141732) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2039929) (lf 7674728328156437577760) (lf 2039929) (lf 2039929))) (node (node (lf 100065692762246) (lf 12214255640) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819259563) (lf 15033172054) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862863) (lf 118757322850326) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244321) (lf 909834889216999492) (lf 3244321) (lf 3244321))) (node (node (lf 35736342732825) (lf 116558702215196) (lf 35736342732825) (lf 35736342732825)) (node (lf 15235375299) (lf 9150639002936354357302) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 118760007204926) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 954848888546885643) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 136347495727180) (lf 16040714439) (lf 16040714439)) (node (lf 132507192074417) (lf 936849887495585812) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5436088337) (lf 123154362794060) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607889) (lf 126456051843126) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769431) (lf 134705744871444) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 7305703376888051138596) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14698127515) (lf 1080969471201902616) (lf 14698127515) (lf 14698127515)) (node (lf 11732696719620923834398) (lf 128657893703776) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1585320401457315872) (lf 108862389141536) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3309867) (lf 130857454469230) (lf 3309867) (lf 3309867))) (node (node (lf 864779649745649808) (lf 1008892084881113116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 116561454579844) (lf 8634031095177303195712) (lf 116561454579844) (lf 116561454579844)) (node (lf 58830516477995) (lf 114362765934666) (lf 58830516477995) (lf 58830516477995)) (lf 3424613))) (node (node (node (lf 188423) (lf 589835) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 7822284272944942678060) (lf 130303739125901) (lf 130303739125901)) (node (lf 131956429430990) (lf 1117009263874310228) (lf 131956429430990) (lf 131956429430990)) (node (lf 679987) (lf 882806692101259286) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 1035951068658057312) (lf 10134659219) (lf 10134659219)) (node (lf 34638307680279) (lf 139650862661696) (lf 34638307680279) (lf 34638307680279)) (node (lf 15034163412) (lf 107761535320076) (lf 15034163412) (lf 15034163412)) (node (lf 3260675) (lf 8191264186018032074788) (lf 3260675) (lf 3260675))) (node (node (lf 88521223397525) (lf 131948912148504) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325151) (lf 136355548954736) (lf 17114325151) (lf 17114325151)) (node (lf 7181492323) (lf 15570599972) (lf 7181492323) (lf 7181492323)) (node (lf 3227973) (lf 1071984267951456326) (lf 3227973) (lf 3227973))) (node (node (lf 12013854883) (lf 622632) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 8855473088855513284672) (lf 48933703852101) (lf 48933703852101)) (node (lf 1071986469458690218) (lf 5903633720499123699724) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3309935))) (node (node (node (lf 80999653353768227677749252) (lf 15704580202) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 1080958476085723180) (lf 7449468971) (lf 7449468971)) (node (lf 14698569875) (lf 1144050653250650198) (lf 14698569875) (lf 14698569875)) (node (lf 8523817079) (lf 1044949472826228758) (lf 8523817079) (lf 8523817079))) (node (node (lf 116558702747794) (lf 1080949679992307736) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802102669479) (lf 819276) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489179290) (lf 108861583835156) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178773) (lf 882806693846089776) (lf 3178773) (lf 3178773))) (node (node (lf 6375596059) (lf 131948912345112) (lf 6375596059) (lf 6375596059)) (node (lf 106115624206496) (lf 100062269636662) (lf 106115624206496) (lf 106115624206496)) (node (lf 65427854647335) (lf 108863462883376) (lf 65427854647335) (lf 65427854647335)) (lf 3440973)) (node (node (lf 1368103) (lf 1035933474257109032) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 6711590984) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110621361578709332567638062) (lf 1044931879968833548) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 100064618266648) (lf 1335429) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 1080987063388209192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 6711590988) (lf 7449731147) (lf 7449731147)) (node (lf 9372026984762365821102) (lf 7969714097152671875092) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1302663) (lf 1080963975187660854) (lf 1302663) (lf 1302663)) (node (lf 62126769446957) (lf 1080958476085919788) (lf 62126769446957) (lf 62126769446957)) (node (lf 47834326425623) (lf 16442982432) (lf 47834326425623) (lf 47834326425623)) (node (lf 25233924184) (lf 8191264183819008819232) (lf 25233924184) (lf 25233924184))) (node (node (lf 48929945346069) (lf 14227767320) (lf 48929945346069) (lf 48929945346069)) (node (lf 12752142506) (lf 16107044950) (lf 12752142506) (lf 12752142506)) (node (lf 1144037465621479630) (lf 87971265249306) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211559) (lf 127556503666756) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293657) (lf 10469802012) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042021443) (lf 954868679756546112) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266164902) (lf 111063828348996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3490139))) (node (node (node (lf 4630618117) (lf 100064618266664) (lf 4630618117) (lf 4630618117)) (node (lf 3020251173) (lf 128654404042796) (lf 3020251173) (lf 3020251173)) (node (lf 62127843434569) (lf 1144042956669141068) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057660081) (lf 7969885233938512265236) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940557) (lf 116557292945492) (lf 14026940557) (lf 14026940557)) (node (lf 8855301943827497320592) (lf 139650191573046) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426882073) (lf 16443572408) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884026638398) (lf 891813892295540772) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1286173) (lf 5771952152) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 15435874404) (lf 12953575599) (lf 12953575599)) (node (lf 123710025179345) (lf 15570567200) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260721) (lf 1044946177378304068) (lf 3260721) (lf 3260721))) (node (node (lf 1008911880453062800) (lf 8855446047466539712540) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 47834058006599) (lf 981890277923536960) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630361895557480490) (lf 122059750096976) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359079))) (node (node (node (lf 1368199) (lf 622603) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 864785693166534700) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670224) (lf 1080983764853276758) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007251) (lf 972878684648833046) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1144046255808168048) (lf 10403111059) (lf 10403111059)) (node (lf 65424633159703) (lf 14630469704) (lf 65424633159703) (lf 65424633159703)) (node (lf 136354476007636) (lf 118756651761676) (lf 136354476007636) (lf 136354476007636)) (node (lf 3482023) (lf 8781650068370359042084) (lf 3482023) (lf 3482023))) (node (node (lf 720662262378037388) (lf 1053958868151468056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 15772442819) (lf 114360350015526) (lf 15772442819) (lf 15772442819)) (node (lf 3260743) (lf 8781623070961850581072) (lf 3260743) (lf 3260743))) (node (node (lf 8338730055520019054755) (lf 15033172008) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 123151745384520) (lf 1663051) (lf 1663051)) (node (lf 16175177963) (lf 7969687071156861091852) (lf 16175177963) (lf 16175177963)) (lf 3441009))) (node (node (node (lf 95118293082253) (lf 16107266160) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 954857685714108460) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522516036) (lf 1080983764853358682) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8523800679) (lf 7010483408616565243930) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 105557411561496) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 16643981388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034775) (lf 122055723565076) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 7305766433879904206896) (lf 3162391) (lf 3162391))) (node (node (lf 10805829787) (lf 1008892084880736284) (lf 10805829787) (lf 10805829787)) (node (lf 5033730115) (lf 8634031089679745056822) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777123) (lf 12752191550) (lf 131407277777123) (lf 131407277777123)) (lf 3211601)) (node (node (lf 88859811120685952352403462) (lf 123151745384488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634058124478159274122) (lf 1008926169741606984) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735787) (lf 1071957875780075532) (lf 140203907735787) (lf 140203907735787)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 119855827861528) (lf 1335431) (lf 1335431)) (node (lf 11611234467) (lf 1053968763756265512) (lf 11611234467) (lf 11611234467)) (node (lf 14027448523) (lf 1008926169741606988) (lf 14027448523) (lf 14027448523)) (node (lf 202317723713616) (lf 7674584206371291693076) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695903) (lf 105559827677191) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 105565330604086) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 16443293766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136904835801273) (lf 1044953871543894048) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1261056276323049492) (lf 819224) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 532525) (lf 14630551642) (lf 532525) (lf 532525)) (node (lf 1144037465621381278) (lf 114359544709146) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3326247) (lf 127556637884486) (lf 3326247) (lf 3326247))) (node (node (lf 87046201075363972919787536) (lf 136349911810076) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 55531042054213) (lf 105558888251456) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355549880550) (lf 15570862148) (lf 136355549880550) (lf 136355549880550)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 11543085067) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 819749695013699628) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 116554944135252) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919390896) (lf 8191048005539336503318) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 936845490254913676) (lf 6711590923) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 3691405347) (lf 12885606464) (lf 3691405347) (lf 3691405347)) (node (lf 66526426865737) (lf 81373255860236) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203773386943) (lf 7231979450987862016036) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15944730714125) (lf 128649974579224) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691372703) (lf 17046683748) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958062288) (lf 96768029491236) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244351) (lf 1044953873959813188) (lf 3244351) (lf 3244351))) (node (node (lf 2886000675) (lf 94563771711528) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8486484164185122619456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407546245291) (lf 15571026008) (lf 131407546245291) (lf 131407546245291)) (lf 3359083))) (node (node (node (lf 352267) (lf 14630469639) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 981879282807144492) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6107603027) (lf 1117015860944044118) (lf 6107603027) (lf 6107603027)) (node (lf 2023603) (lf 8191210135125922136086) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 819740897712504856) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 15704342600) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275482) (lf 84672327663636) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195149) (lf 8191264187117543702566) (lf 3195149) (lf 3195149))) (node (node (lf 87971467526284) (lf 6711590936) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362477601) (lf 1008906378532159542) (lf 4362477601) (lf 4362477601)) (node (lf 195719848542244) (lf 96768432144426) (lf 195719848542244) (lf 195719848542244)) (lf 3457353)) (node (node (lf 10773096719422698307588) (lf 16107044904) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979639883) (lf 139646433067080) (lf 58829979639883) (lf 58829979639883)) (node (lf 1957999) (lf 7969714092754625363980) (lf 1957999) (lf 1957999)) (lf 3539313))) (node (node (node (lf 774704907479523466) (lf 16644137080) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745452199) (lf 94564711579692) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 1035951066443448416) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 8191210137324945391642) (lf 7986798647) (lf 7986798647))) (node (node (lf 47830836387863) (lf 864785690750451736) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701855) (lf 90170020102166) (lf 69825498701855) (lf 69825498701855)) (node (lf 3424537) (lf 8191264192615101841456) (lf 3424537) (lf 3424537))) (node (node (lf 10671579287) (lf 774704902915325980) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 1035927976699150390) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 13960151120) (lf 131407277777095) (lf 131407277777095)) (lf 3391829)) (node (node (lf 819750800901554310) (lf 136347495530536) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 1144037459110920264) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735759) (lf 7969669061156398088212) (lf 140203907735759) (lf 140203907735759)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p35143 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6c3de47718fb61dc23afc7db0ebd1ec63ed87b08da71ffc36947b78ffe1efa3cec7ff0f6d1d163a287d08f371d143ce47518e8a1d42160c79b05811e663cd87ce8e9b1f343cc47118f9a1c42365c7f90d951ce63fc874c8e271fe438946518fce1942369c7e10ca10b0639c82c0801f1b4c00746cf8d9e003a366c6cd001d1b2e365800ea01f031c027900ea07b015c81e4fbb80ce3eea7dac0671f693e0e02c8f829f1f02ec7c743ef80d20fba040c063010101f6031807c83ff015c0ff43f180d20fc21fac06907e9081e02b82068407015c101420180ae0802102c057040908b6033822c8d4319a435044898cd61222088c0550221044e02a811280ff018c03f410f80aa043a086c0550219123e335848e891719ac24544878cd6121a246c66b09191a8e33486a28d4b19a43524f6f80ca3dba09ac06502690f0e02c83c2878b01641e24fd38d0a3f4a7cdc3871f353d9e02b8f6683331c3c0cc410b80aa042a83bc557005d4166059807b80c601ea7cac53b1f29086602e821886674164199470582fa14e40d843c780b20f1a10cc1270e0a086283ac5d904b91cb62fb86c68e0b1cb438250738176114a3a1c79b0e851da63a28768a0e3016c054823f006a01ba837c0c1022a0412836c065030641aa1d7c02d075d1ba62168598810b1ba4042506b817a108c0515021a04201ca37ac7cd0de91ee63f187b88ec71d4c3fc8762a0d3019c13b80a287e701a41f942ad855a028a833c0b9036140660429019020d0fde03483f6a0c705b402e9062a0cb108c2905063818e0b4c8164775811e0ae2223c775088d1bb63768084a0c31abc199505f890a135a371c6e3010907b60f681f4a0b3416404247e38ff61f8c328505d8c720ae282dc04501d90a861ae82a086631abc19850598dd21d063e68740a0af1bec381500d801e021480686ca8e5f1e6c397505586c60c32829c055030e04323a7c7e90e9d41460e3825ca09f18bc7c4504d819e401a3acc7450eb1412e1b1862f057140868108084a093071c0f146e58dca0212823c2e706dd404e0e29012a08b118427b84dea087117c23b421580be0852105d03b04161c943f9472d8f9a1cb2820c2ab03c51dee3bd87450dc11b5636a877aa07f248c58280e3133540f613c81fe8e4b1f6c39246d98db21e1281dc66f0d2540e640087918ff61e4281bc5df0b2140d629784590d291fbe3f887ee8dd71bac042478d8f1a1ea4403477f8ff61dfa819c1ab06dd40c633c84fb0d691ff63ff87fd1fe140be21280a2a00f01540c290068e53085c042900d0e511c663f48718a05b013c0429019021140ae05d853d03691b7e3fc86dea0533dcc3d5471d8ca21c743d5501d80be01440df901d042e409e38b90258ff21ca2811c1ab06e1408637187f70db91b5604286d50dd91b9e37380848eab1fa43aa501f8852148280ec1bf03e9406e034841f0145405e80b80848df71fa437d50198df61fa437350178dd21bf408250158bd628d237bc7f70ded404e142805705ce07fa808c7cd0e09403e0b581048e030214380900d8ff21b92801c0ad03320214801870a8217033c08546f18ff21bc238ec7ff0fc11b46368871ca01716c4804c8010f831fec3e0500785d2042a0f6c71d010a1b4437541e583ca005c0f65005853e021439a90038fee1b8a3ecc8050c421b5e36b87d8a00319bc36d86b29eef19bc7bb4fff8bfa1b0a7d8c4c5087e3ec27fec1cf03a2199a7fdc5490b313fe623c8ff78f0a1a5436cc6d90fe91b6e36d87fc9feb06442974ff38ce21a427f8c66f0d691b6e36d87eb0d293fbe33e83bb09393fb6050851e9fd71a1c33483010d493f4e3348fd29fd319bc34a4fe78536188254bc29b152d079e02081e69fcb19ec35a473b8ffe1cea7f1c52d0efe1fec3d04fe188be11e216ec10105b91f963f286508f031fc43c04fdf8d061b0a7eec50f1f7d3f6e25a8d0e9fb30d8c1b286410d3e151a7ebc77d0f1f1ffc3c74fd58f1e1ffc3f54fd38b361a827e8c1ad01453f3e0808e649f9b06ac2a34fcb89be19443c987f10fc93f2624e8fc78efa1e1e3ff87869f8b0c6418d82c904593f0e2ad86669f830dbc7dfc2af054e028a7dec6270d55156e014802b0ab53eee0ea828304593ee634084b11f6f040424f4fb584fe08b27d9c6b10c3e1ff43ff87d29f631a4429684598fde1fc43d1444f889e023c22c4faf894e3eb622e84769f57005401583a89f530c6418e8067038e0a041164fa786760c627c2c3871f093e960348427070e0fda7d1c0ed005207a239ec7f70e793e86047809f03613e7e1e68daa878301641e046fd8f9a1bf22c1c5790b06199a7cec095013600ba0e4c1c90396199a7cdc059084e0f027ccc43101453e5e06a84709f2b108c7c9c17d0a3106de27c8530836706dc04581b28d4f19a43534f918cd21a0c3524f8f8a763e3621184569f1702e415b4f8981720da415c4f8784fa18627c2c069084e0fba28dc06907023e1228bc51b013e145a7c2c41f07dd3e0e21083c09f0319d426486949eff0f742da4f7d8d26157c7bdc7ed0f5b1fec3d64f7987ba138a7bbc6930d663dd63f58f738ffe1ff27b8c673096e1a527b7c0df02693db626286969ed719d434a4f6988d211ac0174f67839a09fc1034f6589ee118426e4f63895a10e47af4f6183e2082a613c43b087e309a7afc3bb07a1) (ReplayFast.packedGroup 6 0x3ffe3448ffe9bcf08fc6f351d783ba15928eac0e108f11ee60f887b8a3a710ec30f51d18d0a1a8a8e7c62d08ad47367b986b2a12f175c84b51cb8742194632891c98f0a11da8e3c0630046004c03291c581e20572709c3a108ed381e2ef86b29b93384c703813b1b9146ae031801300ce00948d551a980c6019c15591a8a377018c03291baa38717c46e3c7990dd50f6e705813b1b8d0f661ec83db201947060ee91bf8a9a157a8dec06900ca142c27751bb8356056a8dcc3dd0b6146de1ee84dca36b01a403291ae85bb1a0416e4fc78d02040425580e3093e3f1c23c51b387ba16da8d8c06300ca056a8d7c46709e146b62bb8666a35707a412f51a98bb609728d3c093010e0ae28d2c013004a07a284bc06900ce425a8d1c4f909bd468604980870569377e09f8ddea33f09fc0e6820083ab010c03e41d383a60754333519d8cce075418e519b9eca12bc27b87910f4214ba3b1c05f04ca1baa1f2c1c504010de620a8379077e1d8c1f25199817a11528cbc0b906d20ac28cac27102ea1b9a8c9c0a9015a3312295c5270a5636da74bc03f23213a5674b8f530a523a5274bc5250a563a5a8c8c0b5049201f28c7c6770d65463605c918b82f6028a8c4c0b9230f05f40515185885e0f128c1c42108a53bde1b483651ded1ff63fe87eaa30315347be517f88be137a8becf7b0d2545ee2a68562a2f345a40518065063945de86e85b2a2eb18848b9c6d70fe545c681c84de8c930c0c35242df885e1b0216cc2d90c920b7a8b7c3fb00e145b602280f0a2d705ac0638122a2d3019c14080a2a2cf0a140ff5019809e40628b2c04903d1458e024802ea2c3154c3468666a2bf05fc06b8112a257109c895515d8b66456e1928213062d45663cb88070f2a1efc2f185b122af191435851558622423a8a9c255016a01f215dc1590a7213b2159c2bb011a0aca8a8c335229f0b0c18b5147a28e0dc28a6c5e50c41452e8a184fb0efa45267b986b0a28f421c2a351458a96157a8a1c45d094a11e28a0c79d0f5503d622e80f4a27f129489ec4fb206244ee29787a7100d03d6252903108f21e0440140ef81ea005407751398bc61aca89bc30106d944d61408354a26714241f8513188ce121a897c4cd223944b62eb86aaa2570e1c1e351298bb61682893c55d224b1db43e151238bb21aaa882c04707550ec68828406874f0e9c00c83b0a2431b5c312511f80920ec288ec4670911446e3bf87ad0aba192c23b51198742101a88bc45d0efe11da88ac4670919444e3a587a0a2231e0423b510f8f7e16da886c2230639442e251853e8b6b178c2da51098cb21aaa883c1ab06d944163db876aa2071dfc27d91018f4214b287fc4f909c11dde39c8776a1fb1fb434a50fb825e13b287cc1970a6943de23384eaa1eb197427542ad854a0ab2879c6530d5543c630085ff014643ac877c44d0a8543b630080a2a1d706a40d180a2a1d343242a150e785560dba872c2230b9d438e1118316a1c30aac31f50df80c2017c86650dd8fde1f0a202c43d0809436e0c5836ea1b31af418c50d7a08a43563c990d38fde1a52868c33b0d85433e211844d014543362a685b6a197117c27150c980c602cc05150c786fe0f023dcc7b90ae539fe021807a9cbf01140f44e3f9c7e05ac72f4e3f9c7e38f40b98e7e9c7f05c40b681751c7d397e0b7816d1cbd43162a885cca1871bac860c743065942fe05483fd006e1f6a85ec27b06c6417285dc27d0c6242e62128614a16f0194287850b0146007409a50b589ce3dba859c5510c2d1c36037870d033542c61bf907880e702ac01b83ff00e541de15a8f518142114a7a3c55920ed3d167a3841108323d127a3cf51081e3d1a857c631057142b631582b6a15719ac35550a980c60572853c17b035d42961c583890ccd428e29e844ea14310841e3509f8bfe1b0284dc0b52135417605e905ca13b10b41e3509b84a2010403e50998bae425e2fb85d0a12b028422850938172114c848c6370d55423e1aa908d85860c72845c5db04bd422619c80a2a10f09ec0c4906a9f3306247cc50858c32185c2a885d2a10717e40515081821a00ac1e0470d8dbe1c3283fc7e707593e661448f98a0fb10b41e2507b8bae174a83cc42d078141be30d85a0a0c70ffc0385059805a07a2810c6330d55407601683aa8def19a435546ef8dee1bba223c6e3088d1bd637a86ce9f47095c35547ff839207aa3fdc6bf05120d523fcc78f09b91fde1bf83aa8fe302dc03e47e9817606c23f3c3850706199a3f2c7a70a591f8605d845085fb00fc0aa905885eb0bd432f82fc8fb7016c81041ed80a207b2150c26905411f4613890628f9f01147d147cd82ca41ba3e2c26d2039078e02281e28247017409141f380a207ca039c05b00e5085e02f8216824b0174092412780ba049a037c05b00dd0f8e03083e2877b014c1de43bf80a60efa0fbc05103ed07d602881f48213013c0844107809e041a082c04f02090f8603083e080e3016c03847bb887a10021f2c06107c91ebe3f887e48f531fc43dd478b8fe21e2a3aec7f10eb91c8e3f887228dff1fc437f476d8fe21eba3a5c7fb0ed91c263fd87088d9b1fa436647158fd21c52379c7e90de51b8e3fb86e28e931d2c3a447278e961c9a3d3c7a90f4d1e5e3d487968f0b1ea43c247738f521dca3b0c7a90ec11efe3ed87c48f7b)) (q (ReplayFast.packedGroup 6 0x20a0f6c7610fe9020e66280fd010648746da4083998a36dc65080fd0946417c6cc8375007a36e40f680831ae21aac07cc6350b4d020e02a8d0d02ca015c6ab81bb041202b404180f883db016c02e880919aa347c0c88153101503e6133804d0dca1bac0f686cb0da215bc2b580c9019607cc36980f90fd61a44413408380ae355c13380551a1a059404d8097009a020c20d83b9082a36ec0fa8daf0e2e1c6c3658741018e347c27482990a39164e2cb865b0b25491604b9243811206d2920c02100220eb2914c6970db23eba913c66f0d61331607e8cc5243b13142638826998b01646628cc31b4d42ce1b281b49a2f1a249134cc587920f344428d9b198703f426a48c18d56206604d8021103120e602b8d59009a370441c82732385228602b8d5900aa343c34586b90d121af441c92411b1d227644e8ce1197e04ec66f489d913a331409f8d16913b051409c8cc2910b008400883aa908b1e9c29748198bae0fc2409c27304ce361c3178d6a81fb025c0448813108a03f440c869f110a22740da88a1079235e4242923b2166166c41148a18d3e487244ec0591af6008400883c9075a35e244dc2c305f5221604b80fd011206d442288190d3e226c6954819909a025c07e8089103206d404d805900ae01546e188c10a3e34dc91488a10202221444e85950b2e198c35f82fe91430154689489d913a025c04481b51a6e065c91488cf11130164444489d80b222744508889877636aa40cc81311122062407c6830d4503f607e881901fa20844078812914b152c2ae489788ba3fba44ac2ab06e12226410880f8872206a07ec84500ae0154407869f01fa0cd417a483b80b233bc1e48cec81fb2114407869f00ae354440780fd1112490c45240fd908a203c34f881300b203f421f883b2486225c2cd8895077635ea921c101248520ee461859b1075490e422869f1127015468240fd912622f402a81011a0903e607e80f92019203e910880ea4830b4c44a52218d0e0c04351480f908a204c02a884d2442344c4078055247e344c1e48d9f00ae35740108011003e07a41d68d4f090a082467c8d75022a0da469b523f80b236aa910c6a31182370a422d2211ab6025c0448dbd248221140da889b1a65211602a8d0f1fd6203c7f580571ab201546878011003e07a46a582091ae60d8c6c782d3108948866ad881300b200840088da723330f241d58d9aa167208421f8824914f0f346aa483d841235ca41cc0591b8215b46d34813902620f404b8089036a488404c8011003e07a44538d5b1a9636d46998839041236fc82e8d729db3340c08b8ce6914f229c02b8d58907b488402b883d1ab6356241ec83d1ab7356c453c8a7117a131c45248a7896212d44534d5b90422064256881c9183026c04b923e907b2304180883d2442026c04b80550022007c6878db50a3e203c8cc8d73041207a46a5483da44220f4688c05900aa36f468884951b5120f691088c1117a356c6de883d113a207404b8089032e06d469a483d80aa3444180881d111e046441e83651a6939662ca90b30b2d356e02b8d5a91834884920805500b2015c7958f1d1cb23b6424a86a50d0a1a1c41dc8c1111e07c441d52418136025c352923f8d06147a91ecd810232341291dcd2b19d2015491cc1151a0948de686811519e5364600e801101e120f602a8d1105a6364241cc83d032e20e291ac6870d4548ce91786b4a4631ac4917c7e5100d48b61048d74a45704bc0ac48859126065c442521ba4363ee244dc8a71032065c44d5229917a065c44e522780b2015c2fe8596a443488434f809b011211446dc50af81320224857522586760dba415c82b1025488e02b8055069620de16182fe9047208c40c83bb1039203e407883b020220da910cd7f243f026c0448450a43b01646bd51f7a3ee440290dc7870f3d473e04d8089239d466604d91990c6218e47ef868306c61a8a0f6c26703d94866330866503ad485e1618318a42b05fc08643bd86ea0f2c1de476580320084013802d1ed2122a3a7c40d07f20f841d2874f0ec9418621783c6a04b027c04781b49b8f0e041f74d8d8d161b0a633cffd03fd049e26d812698af05d413a90608f8b013c0b986ea8e8b0d9418b47318112021c1c08047005d1c7e13681f685331ab435f8d8d06ba0cba149c0530ada01842d681bf052607b40fa87c50e3e0a643a285ec85270a4c10b8731204a1d14372829d0bd90a4e14a82931b8e17b22e2c42b0b8a0e3c1f84b818ce619d43368b8118ce315c285834b0d89319e339867517020d2c6335213a1d6150a633c6730c8e19b433a867118ce2e0436185df0c060b0c63483170632084c0908c1b1ef23dfc908c7bf0f29483e08682fe90b3247c4cb80e3160120ae41580e310b1483602b8201004a028a733c7ed0f5a15726e8c4b70202374473583fb1ccd482e3418fdf0c4e1a82904c5fd240f1a2436052058912123c23483aaa4071a1c2d086a0a4030e7c8ffc54d0ab947f634583410d8947ee1cd855ca3f313e48fc864b0c8e16c480486b0a3f313e48ac91e8a3ef12e48fac39f223547ce3ea8624a3e3056c0ac803f00f947be2a5855d080247b63b987b2a3d71534893d1270b6147a627c84dca3cf17842a785b0a3cb010c04051e3851a18828f0c1d90abd477e3b687d6a3bb07c476d51db89ea14c28ecc787093d) (q (ReplayFast.packedGroup 6 0x1494249853f117903e665c90208017026c044800b19460b5c6df800b8ac2002c44285688017002c07c90208ac301642b0411f80b2047c2b0ccef19ea0f2c4428cec8a6701642cb8cee823f016408f8d7b1b020f2c295c8851af1047e08f8008838336fc1e68db8823f03e427a811f0a82487c0e08d5b07b301546998db51a1e14a424c88bc8383487c27a805900aa34bc6d3852b1a16124c45e411f8136025c0448369036a424c29f400b81360224229400980160164004811f1b4e36941e783d8823f0084008811f233236d208fc3cd079622146cc40c98ffa40ea041c0591af636041e68d7e8013047c0e0800b0192020c00443d9910a3652004c5330112026c2298059001222141ec849d19a20f2c66740098a66016402b8021002200246aa83cb0756354a004c5330112026c22988850a7601642b486390c5a00242b08d950ada36822b0c059079615846b7456980b200366d583cb1b3d002629d80590c7218b40048d6d079635ba004c06b00b6016402a804d04ce464c2b08d951a1234b46d084950232059420d9019001200341df456180d6464c02c8055003e0f2c01b8d0b1a5e04640b285610e1a08bc11f81e31a8d158604b8059003a004409b813b01e6347485a84868a67022404d8453194640846df449d80221fc424bc5db0d550f6602c8ca3193e0f2c64e43b98d061a820e1c6030d85032602c8da91b7a370c1e680c91b6d002e08f800b0a6e370c064cca506f5002e0e0800b019236dc1e481c31b390cce04c8089057103260e0811f001614e406483c907720ccc0e18d788773015c0e18d528667015419981c31b3e342469681650d3e0a4e20783b91ac609b42d38627103218d46d08d97052635b21dcc099003e0ee411685d70b4d0ee62ed85a681f3007400880f88667007400890ab01e103e633580f08193328435581c1023e35fc6dc8d91090a3664240869f0a72032428580551a1a007400880ed01f20ccc2748153073b36bc1fe8cd48667026c044802109e247c42ec83f081f3206c45988ad116a040481d888d0fd63dcc7f88325019704bc90b40c98382047c6c884851b3214e469880551a1a026c04b80210a420fbc6d780c901f2206c45680cb02021a2c44640f9813600841f78daf00c20154686816500ae355c044804d00220e6c1ce83fd19aa054c8a9807d1a3e35c412b80c704ce02b46a488c903760f62065c81b115a0404911888c8193026404b8089002242dc03d8d1f19aa04ec1fe882c801701646d280c9001601646bd8dab0d3e36a402a8d0b0946026c04b852101f2209c08080cb113103e633986910fd61e1c24e8461103e040406588908193002c02c8d7b1b561a7c6d480571aaa0154685809b012e032416682d31b16148419d83068193032444780cb8d16488a064c09b012e1482005c0591af636ac34f811f1b5214e469780af00aa342c0b280571aaa0134285853301f22314463866f20761fb43f58f730d6a1ac413882d3082640b4373800b0192032c38c87e30ad207da07cc4a300b2015468580571aaa07046bd811f1b5214e46978165015e36ac34f850b077204041998899061a016464f801d002203b435580f9066a40ca199c05900aa342c25180571aaa35ec08f8da90a7234bc0b280af1b561a7c28583b90ce61a443f58f7300b2015c6aa8d7b066609c41338d8b20aa35ba199c0591b52047c28583330d6a2202199c05900aa342c0808da90a66047c28580af02ca0704041804d092e0ccc02c8dab193e104c21b8dad1f7a235a24bc0591b5214cc05786b10826125a299c05900c201746d184e91a39125e02c80551a16059402686e30e16016402a8d0b02ca007400880ed026e0d6c0ce43b9809a2024413881d105219cc81d87eb1ee61e1c35a86b1093a09c4169841308c6405a1bec09b011218cc22941c3890a490208fccc306fa020c07e88d30136025c02a81c31b7a343c08f8533119e22f428f849b11421a441c9805900ae1fb43f987ad0ebe0ee41ea85990bfa125c4684533877622f208fc09b0112366c1e4811e86fb0df404180591b2a23341cd88ae892f10ec457437d810603f4469837d0381070e04180fd03850df61be84b311790df601080110752121402c8da68383070402c8cee86f7026c04482d7a042114a0e1c8210996234a0e0ccf70106070407e8d5b09aa33d20e0c05719ca015466e8ce90136013437e8ce102ca1d5c67a853719e620ec67c840f079202bc34f82d70776125c24d81c106f6070c030805d19e2337c2748dc686f7015c6728099011209cc138826719f633ac8258ce68387059404286eb0e221b441bd41c199ea33a434f805719ca06ec0e181c10f561fac2b0869111a90dee0b281f7059a04041858357033d07060e181c10da50b5e02b8ce500aa3374026880d118a0b4416b827105a61b9c8168755001a032406583bf0ade15ac7b642d78a6633ea168c56d04e61b9c3aa83bf001a0df41bd902d05ae0b447b6c69110171b4c3f5475782321c6e24a881c8dfb14e429d859799ea0f34679453399d63ddc35f88c687730e4c2a4855d1199020e2918cc50106487c67940098eae1d5437e86e70012041a041c523198a0164041921f1b49047e2288db4810733140418011003e487c0f48d488107331407e8083243a14cc3d187ef0dfe047c7b68826853348b46ae4083a43e) (ReplayFast.packedGroup 6 0xc4048d3300ae356402a800b01ce0b341698d8f020a02646df41059a6636d40fb8547104102660b280571ab2030404d80970112013485e8d7304ce02b404290190e221264688809908ae473c28f861b0d5a20e204cc099012e0224291819f03360d5c09b813906aa42dc69040e79012059402b8d5901820264044804d0f9a1be40739017015e029c0568db519ae35cc4428d9b06ea00ec2b08dbf1ace18e412482b481cf015c6ac826704e209cc6b98d8f1b820d8c85783330381000e1be80550016002429581c11b6a0f242078d9b0e8e1c34376800302e21d5c6c740038182013408290170df2016c00186f101ce335a376cca3013202c46b986ed0d551d5e02a875705d6488c005852b1b6a0f246cd800901c2026c04b81731b7a490488e85208eaf1c341be88168e1b025c1668055001203041be852b1b6a002c207870d0132015c6ac82d31b1e0d543ab83c91b3614fc45087fb01c201644118599248219842444757812e002402a80c106fa002c2958db5081e1c34921474780ae356404c826704e635cc8278dc08e1b015c6ac804d06d20d946b98d8f04ce02c416981711012405a295c37d001614ac90f46d58f4e1d1a295c53b086a36f21bec00b0012025c04481151a6622146cd83c91b6a0df40da853b1b7a126442e437d81c2487c247837c8923197433282fe80ab002402a84911126045c6c04491910a002407080552476002c6bc83c90ad235fa02ac0551afe002c1e4852a80ab002c04d808908a2015429e853b1b02360c248881c80ab0154682800b1a561d5c40e8d81093214dc6c1443589322072073c0890042004403d83a9026e039a1bec1ab1055039e23980e683ef148c36a400b80b2002402a8c9f1af6342c06081f7086a34bc08a8165020e1bec387800b0e1a36943ac80a706f91d66291805900aa342c0b28115193e066c0a2837c8e1b148c02c80551a1605940608115020e1bec3878089002202bc0cd8137028a01ec66846d58a5233122b0c05f037e1b2a21ac0590ac2369c02a8d0b0182026c044870d086a11446d24435a48a016402a8d0b06ca362c0b880571aaa0da46b7826705a61b540588435205a1f4402d8d1d02a2334221ac059193e10d420684371b462304468470d80b215846d3853d00aa342c38680c10daa06ac18646d580ae01646aa80551a16025c0448705035e06c46d4836906ca14f40b98d6f1b16369413380b105a61044406902c8ac3016402a8d0b022e20720fbc00900b21b546d281f71b4e0f3c2b08d948dcf00cc09f80e68ac303840089205248107de02c86d51b4a002c00480551a1603046bd8c9f004200443ac8101022a03fc69785391b521c3435581f70bb60eac2d3856083ef104402b80591aaa0264044879b03ee099c13882731ade3bdc8568dac83ef1f1402b80591aaa0264026801f010a1b9c80887410e3207dc6b2822d0b8616fc6d18dad024e315c68e83131b151f1604c8059003e017c0308d651b46170c116479b8112016400880ab00fa33420fbc1bf04da07dc2b385a311111c3634f84cd0e191d6602c86d51b4a327c355881b0876209444288191b2a0fe46d1470da482158236ad23f013602242298059193e4082005c059001635ea0f6c69103da0f4a005c0591ab6369c26a869f247d0026004921f110a016400585979af635e41e48d7e8017221400585608ad701646968d31079234ba2b0c0590a0f36ac24ecd9f079236e2005c00b00121582168c3c91aad0a4e66a83c9199d0026442800b0012026402c8055009a007c291856b05a2127438682931b2a34bc6858cef0a7a1aac0b98da505fa10446688dab00b600dc05583ff0dda35bc13384490fb6187411782351b5a35942df822c85271c3402a85071a1234b40b984990a7a1aac6cc86d50526367a283c5070a7a34dc386837a8a0f0dd41e484190e1a148c04d8099009a1f1440f8d311b7205cc24c86ab05fa33543768d710b2e1d643cd83bf0a0e159c2b686ad1b76189c30c46ed8c6a3e222cbc05b04ce02a4376449d85a2221400580591af635e469583c90a7a35fa168c56b0a462214004805902d20b4464d8d7b1af210646c283c906ea35fc2cb8813093a3332409c09b0112013402d80a70dda204c229459780b235ec02a8d050932106404d80990eb21e6c1df85070ace15b435685971b0d0b4600480590e1a0b446d5818b06f713d41bd854286fb127466842d18e1a002427a818b0a8612740b4805506fa344c66d80a705a1127604d8089093a114a1bec00909ea062c1be870d0d55207e02a8d09079234323e2c83b19e51c3600e80110cd603c4649437d86fa150a168c05b0016221400484990daa10642b584a3009a329c6cf83c91b721aac46282d11b8a18a446186970dfb45cc30f46d58d3e13346cf88b7073222b22cbc62d0c3115be02a8c951a120f24686837b1a2515ae442805900ae35546a983c91aae357402b8c9906f515a629e921e8ac31a7c26a45338fe61a5a224c6d5089107ce0dd81f28a4b054403d43338c5e0cca1ecc5e50ae10b5e2f28327231d047e0f683d0810719cc34a400b801213d402b8055003e047c00580830a660b5c20c85251ae636d46878d590162099c24c880d1cbe1f146a586d1037608240f982d31b1e14fc04b808921660f62292c4f50a7e356a16bc05909ea01546d28da71a16)))) (q (q (ReplayFast.packedGroup 6 0x3da42438489070203a401751f992523e0455b481380d200bc0768812a3df1314264893aa39f027c1aa4c5389f6314a8cac019070246528ccc7c30eda47fa8cac48d115703440764003800622aa880c7912201464e090815a8137008404d518d8f6e1f4a8a5c67b064e1aca892c6750d25331659e8b53198a2cca888c02b221f006407850dd8c8a1a4204dc09b07ed42ce1a590b2a17b02ec0ad50b78866187a859c68b0d9142be3c287b2a15b48442715093a1aa3642831c99906422b1a733ce671325417e7cf88d391a6200a0bfc17f01ae04d282ac3271561115e05d845691270cec449504f933e0c84566504b86aa0c6280cc121202f0cd490b47398e721f0a662ccc51b2140063f686969fef0c9409083189faf1f047e3c7d50c3d3eee34f8d2a9f6b10fc30f4f9f8cee17943584ef7a28a188410485729dd310fc56f4e79817a0ae2733c3211581377e342858e9baf38cc30e8e2e9b7704047ed4dad8bc617ac5a14d9188be47a26c5cac1157a2b0c5668acf19bf117c8f4866f19bd35962538b0e9ab71a0c84f4d35835e150a652c54d194a4802697c45f21963f5c23b4d2d8a9a32942ae4d1ba1e6427a688c31919f70c940644cf7873e33c688d87ec8f73276458f8b3f166e2ab422f854f0cee17ac3dc4ced803207a266fcfd50d2533162a6910f0f29330e0bb836e997310ac31f4cb19fee11f2656c2a904c132ae04e81b488b3116434b4ca5a24a16da3fec7fd0d2932861dd85708b73153c2f585b8993f178c0824c9d9fd232663488c958ce62c6a649c39f1f5d315e1e0859893e73dcc467498589da195c35549818bc6400246bc99d06422b2a46ac9a106422b3a469c7ef207523466568cab0d5e32c2467c5e5231d23360bb80a2919343cc36248c78fda3fa2462c0031099230e892855e918319bc7be48bd93160c8455c48bb84ee0ae245bd0fd0efe1f0423b864b0b6d22d656288b38642265a457c98f06422af2456c99b06422b22450c4b9094a2b5244cc19711b9224e36386c50d121272448c30906d9223e34186c4911b44443e148898506185a440c66f0cea2ada43ad0dd0b6d217625d84bd124d213e02483aa87b319dc1ec474f86ee1d3a41dc39b23dd20e60289194905b19e48a5404d8bb20132373c0c30dcd05be2f191f8824f05bc093482b8156418a414c27b231915ae22e8fc6854302b415041cf839e15aa0cdc1830335209e13e904e904b035c90a4823864e3f923fdc1890ff500762bd801c9043060c85a481f8b8e3eea3bcc07b00861de240ec5db0bae206c40e808f00fe01f43cd801907e920762ed85d710360fcc1f8879b0032020240dc777101201f240bc3f307e2119c409c381091920361f983f1071a43ea404c01700321f6e11680a107e11f4636086c70cba0c4c27647cd8c96138a3e2c12f09dd1e6e09784ed0cca0c723bcc019007e44541fa4777811a023c116802d07e11d8e21887598506028a3abc43d0a591d4e32f83168e8f0a341b747398fde1a4a399c1ab0a851c7e09782928e3707140ff470b85860bda1d8c4cd0d4909163858875048a1c6c427806100b61764433887110ae0e6c1d890de8e3720fc14a88348e1f43547b2470b80c2016c2eb887110ae219c86f87c70ee61c2c203470d8ee61f7237dc65d0d41091641a86fb10e21764122883f10ce215c39981dd0eda1c2c2b246fb8df61f0c3b6886710ae15342ae870b8736213a122c05b00be176441f886703ba091237dd0df10cd1be61a08d8c8de307748a246ed84f2081236dc1dd041a4514309c7ad0e411846014801503d115be00a802b075515ae17182028ad3071410145618c4a45cc34b452b816e01fa24ec42b0506172430a449b8862062435f851c886b06fc38f43bd9e4a3cbc2d68ee8876f0e848bd437d864628ea04cc0991bbe39e21bdcdb91f3e36fa1bac3a1073e27ca199c56523be1882168c97f130a0e844c0429388ce13b20fbc6670fce067e2aa802e820b19bc08240e78afe418204bc1cd1f69022606b900680b325cc4bd81dd132d015e05c82b1092e0ae202ac6110142184a026c22304b5007632d86550cc23ff413c820080230f3c1ff80370156103c1ba8011077a1d4c3aa87390ef20e9425e844480230f3c1ff8037015612ac25883a50eee1112005c4ab096212dc62540098ce2152c73386928007000c00588850add000e00480e1001601540018885009a045402c805709a619ac246846701ce15ac29c801d0792367424c88bb0792026c0448021002222b41f78d9707f6136c14985251a35007629c809b012e008400e8db71b32126445d88ad07de36bc26d83fd1a3e0a4c0a8813481cf10cc29e85371a6a0dec168405989aa015e34f81f709390136001800b009a067c26a404d910a000c02a800b009a209c34f849d103a14dc24c8dc2809b148c40488850006128c005800901c2016402b868f103a208c269849909361234348865d0cc21fcc3f585990dae3dcc2ef86b1105217f4412861f0c4210cc1e480e71b3a013429c8d2c85a336e40fbc5691a6d067e21a80fc820b1b6c358404d822a099c057816501820134082835f033d070626c8518833713a409a4107842a1cbc3b141058e1e1c2c37d86e3076e041a073c05705a2354a04cc1450272375a001c0090006002c08b871a8007002c1be8003076e2072001c37d0012) (ReplayFast.packedGroup 6 0x424c916d25d15d5412e25d866f21262c7a805c02107ae2cfc5948b53166a117c25d8af91b970e8423b87830f621dc43df83b7080e43340ec806b0426097a0a1cdcb0286495a733c02d0459372e0a1813700420fcc20f842b21c222b23edc65f20951ee610987da8edf038c494414380421dbc09b8fa500d20f5c1f983f50142027c20f842b005600641c7813501e6050c87090171f8a0c948054143826e0fcc04783f5003201ec1c0802b013e02841eb814311691dbe01087b90edd1f6e09082bd06391ee609b8fa507e60fd4050809f083e10ac65c802d00560e3c870822d026a454418e831b03fe0af432f83670b3249942a287b90946153482c83a10646496c51e476f80421f6c09b83d707e60fd4050808f013e00ac00c838100f603cc0a1c14304261dba0a1c137219a1f1c73383210f2e432c55d814102860e846e5476f826a1dba659d2691642364459647db826e22d23b7d22d0635008601085db0fb61dbc406ca2b0646263a3b7c0210bb60f5c65992090fa220343b7899a901b0084659929724dd1f463cd880d08561f42937d289253e0cec354929d2412176c1eb8d2d24de0c7c566526fa54249bc18f925f13124334109879aa4df2634937879b0fda084c93f52a1863e2b12696cd2d14754a7e40c85db00d21b1c3a9842b0c021ddc051529d8d06223c6ad86c107e217141c684ed0622199a94dc21321994a5e0108cb306464a5a94cc33b0ea54a5e2ed92971476223c19d8808a52f176c9048d2c996700842ed87db19664a3e4cd85db24ad4a361099150a4b30b0c8a883350d0e0c0404b82f6996700842ed87db07ae32cc948928b0742497c866823b046e496292fc3a124bd4a2e191898ca4cf0c7c55d4cb38042176c3ed923f07ae28cc5148a3d251e25ec2a683a1059a32cc946928b14763f4c25188fd01c611f43c187710f7e10042d884330bbe499c32085930aaa40f2945c0210bb628cc2a685db146628a41d0928aa52b13ec35847db8fb61e6a949c32313314a461918996a51f176c35483d7146628a451e8a230a9a0e841618cb30d1a4a34893842b0b8a0fc41c68666a24f48fc2ed8593224e025c8a8528d8742166c51d928b944e12fc92d51278d1a48fc2ed858f0b260e3c0fe83f1011e107c15886409967176c519854d1966449a944c131069e13b4943c65d0d894a163ce87eaa507152c3388f7ca50307744ee527f8f824332650c54f0bd6328293ec1dd13a149ee04e81aea4f30c7c5645275863e289a938c31f1465405614183169967405451e48c98d061b02010c021196649c493a88c924ef25ec18f8988a4eb346c4065271804249c465952738f6247fa938c8c910111dbe5798a3716722d041d0806d0a961dbc203526f95e249b633886929a5b28cc514924d146932ce696879b1966263c659802124c532ce696879b004232cc4bd83d7133649164c689970742153492291ed8aba08ec8f64cb3804232cc92b526b895212ec62d52698a9e17ac2d8500ba38a1534191837d147a288c33d900b24cf177c2f58ddf146932ce65980210dee0df2932d1c50a9a41641d08323147a28c425d925a996734b401083d710121aac32c8317238a1534192905907420c8c51e866f0ede101c2008149086632cc805d00b0d6532ce2ef863f06ce0e9c659476f8ede1db42ae51c5864628ca82cc3231451202619090588fb71f6c404881b238934b6696926500421f6c404881b131e471609791c4a4cb00846969263864628aa696c02104260f5c6968985133626144c6897b132e0e84866925f8f861f1c3b68773076e090c2034d2d8042084c1eb8d2d24af0c8c51b4d2d864628cc6968a28a1d30c7c51b5059864628923edc02900561f6a446c04100f5008637b8021130a223482c88ae804322344c2926324be1d4c1a7802124ca482492b899e804301a468d83f10042028c156844d21d20972932d25f119248241909261959a2b0c5628abb158e12ec1d08cf11fe5497e92f8985111a4164456525f930a49844cf925f09522642930c88d20b20c84566926109522afa931c08d01420a941f8825d003201ea82cc2ab1972096c12e83f10082416292fc9971342497c4c65261959e2b1455d925f8a9a49761d0925b8aba3dec7f45259876e47b68f68406a4af265c4c6924d1331231e88d88c6a48726341908aba9973107c65c413388de04cc27648b7887220ea446c88d116e232619d88c8994b197c7d348b7911a22dc65283d704262c1486687c30eda153457391fb15a532964c28ca513362d34579924324ab1bdc5a55253883e0fc2921c3a10cde490c928c4a91629490e1eb90fd0e961dfc9214ca58556084c1eb90cd0f861f1c3b68773194a0e841db840703b201ac1304ca584260f5c6528ad0916f2bbc58088b70dee2cf245bcb3f1672084c1eb866f15b612fc1cc88b6a49f47fc1d08abaa49b0e84004524b86961a2c3624ddf8b36377a446c6f71119492621c8400a48f0e847d6488d87ae261410988af209e22b4923832115762b144468abea48f26344cb8991111b0e84866845d09522232922c98d132e34b61d08d2ca48711f40a58406a4830b0c8b05055a0aa2d3291fc387084e0fc291dc665063126160978984a45b04d484747538ea61b127eacfd52195488e0bb817b0635487e18b81810269487631686c0a42b1a142cc520580d2)) (q (ReplayFast.packedGroup 6 0x107c04f80a1004219ac034925d19be0fd400c802d0136008433587392513135490247db832e40d239cc3f5071e0e34015802d07e610ac04f80a11f4a0f5c09a88d50e72418c92087db1bc549de04b8316a217198432e910aa4df49a432f85991bc6025c142831aa4d30c7418c82810459498e3998812a4bb150c69a848d029e1aac2ed822d2511471621c852ca21707ec2cc4d35813e34d2733c663062d337e010866b0e3e1aac2ed8cdf06fb0df44cf45718cf215342f5926907761f0c3d4857099bf008423384ed02623f5433586ab2216176c38f8cdf12f626844cb83d724ba472266fcfd50042119c27681310cd61aac8858cdf0646008433586ab0bb647142a68e66a4c30e4c7634e67945247247338a26a4bb128c95a4cdf8bb6337a922c1dd13c548b67bd8690a393119c243911d22fb0e04882510b86764a7a87fc1dd13ad3f567ea80210e3e16e269ac08f083e34d2870c2c3068e0c5a7fbc68d03ed3f560108f5b8cd6125a799c049008a123265dc4f90f26200c87f80c39fee3fc2010c0c300422c123aac5eb24d240248c7402180420fcc3aa8d5b07ea0e3c2158fa51bbe030c1eb8afd16162c0c57d85011011263e33482c30d0e199a3aaccbb0eaa030c01083d707e6107c215898e9c27118453a498f9e162bf45848b0b0cde498c4c787331c262bfa785c5db21c11ce6337873924d13b1e8be91fe8e1f12bc3874cbb81862c2465d8b0101864824581854f00422bf41eb926d0fda1f0486685b10426177c360865f15f61184573926d0fda1e447bc8121063932ee0618b010a9a030c58580211976048c5848ae70a7e2b4c733c4a30736496a65dc0c31612008457e83d715fe32ec9048b030ce2384e57d8ad309661c3a65dc0c315fe008457e8b0b09f20f5c4048b030042030c57e8b0b09f20fcc1fa8ae70142027c20f838d1c260b0c8b08cbb08722b4a709cb0b157a2a941aa8327060a3c2a404d2692012364211dd279146d030e0618755047600844044d8b873e48041dfd1c90f6508ee010823b0246030c1f983f5014200b46c5822d077d34b622e8c58877f427c32f920907ae34b429f831d0946048418f8ac515820efc55d4d8b818600841f9881da13e194c24b48099ab60fca3aac02106761b1c21583f28b73202493b43f786761b1c3a9842b0c02399c1fb423b8186482401083f30856427c6ad86c70ca60cec11d43bf874234ba11dd261092e0c7c69640c380423e941f983f508560e3c1c087551bbe030c5a68b2316722d0458a8adf17b214041dd8f3281870084061823b0eaa0fcc1fa841f1f4a0e3c2158ddf0bb60284016822d07ae176c29f84a3077e20742dc873325164a4492f832324d226623aac02104760fcc20f84d30a7d0efe57c8b3f147a2ca41d08d8a847700841f983f5071e10ac7d283d70476377c3aa802107ea0e3c1f9842b1f4a08ec6ef841f07ae0efa6e5caeb163a2c8445b8ad68b7328bc2dc8a34903b4a8c2dc8703958e0c7c51a423b80420f5c38183d70042030c2ed881d07ea0e0400c802d03d608ec6e54de383fe166211dce1304762ccc57b8a3b164e331427c83a1046e3b1a11dc54d1eb6497495b8aed0742497c86682370476378a7adca31256e28ba709d2af1679372e1eb8b5315f22cfc59a8a3d16520e8425d8d8b88be11dc92f8783219a1ec411b83b699bf0c8c51e40c38dee030a659cddf0ea92f661d0839f17b11ee621c8f3a8eab2ce45978af3168222dc56f40c38042030c3aa8b4d16462d2c01081230cde117c59c853f09461a543f6877f1c262bca3aac02101860f5c381cb4d16462d2c66f8b2e8b73117c2a785eb0cee49a42dc87c310021ebc93786b281871bdc06143bf86e60efc38187ab23fe48041d08ad08e071e3c3db8cb2877f2cac5778b1f15b62cdc27c84390bd63d6a1b9cb35167e2be45a388b715c9050e1b18eb48247107c1f940c38186362c0a1802107ae0fcc1fa808f083e00ac00c807d02460dcc1df899f1476150c18f81ab15990efe1df853f01e2128c0ae8fe902423f521dfd24512f50dce4c987332545048e4d0873324fd030e3dc8d8b028600847d283d707e60fd4205841f08560dcc870853f0946030c59e8b2715ee117c95440c39b96117c3378fe90fda1dfc3c885b908f2137486580c30a02140c09187030eaa0efc1868d7a9b972c7c2a6910b24591ee66c58021167e2ca422f83d707e62be420f910b1b9516e62a7845f0f221f043f190cb0f7216e2952c8071b21402e9528ac29b2317ac33b86b09b1700848058d911b154ab634a87ed0f5a480452f50938742446a6c8d2ad07ae4acc59e8b27166633142a6845f1b2213e410987930f2e45444038ab51fca19ec19290930f5d4ade22f854d0cde364427c87930f2a1e5c3d787bf100e0af4866915b1fe14ad62a68fe90fda1eb43e0855f046e4332959c66f07ae4abc2a6925d19be28c44eb92b183ba3df292ecb1d15d612ec92e52af963e337c59552ad967e2ca45a98b3508be12ec955caf925530e84939d2730f0611da6c5d00b00420f5c93f92a31b164a9466f92a7863e28ea952c31f14614a8e5609297863e28ba944d08f1f8949fe51e831f159d49be1929093857a0c5a805d00b00420f5c8498b3d15ee2c9c599845f10ba372a849d09316562bb458e845f1b964996261891ca12719bc25d904b0a9a) (q (ReplayFast.packedGroup 6 0x649a7c0f1266d4d361ee91e6a26b0c7489a8318a54b1e5c952534b8472101a994c66508de49a400b9328a6930a5c14a89eaa68f023c28f53458bc619ec35852c186764b029a1c42907e14d061cc8fae8e5713d43e246f589ea14b2366c2bf0dea03920b7d27f02de499a10ac1bd0d9a1cac10a52e9838e4b1a271c4dd25d2138a99fcf6b15494cf622f83dd09720e6421c933ca61b0f749868f78a67b11dc200933b8ee21e0a99cd0110d9d4cde0ac815d016601f299ac45f1ef14cce21e93318bc6187a1d7c017075d4cbe22f91a2a4cb12ec9325177a2ee1a4a996c295224d4cae16483169f4b3e945d5532981e24bc2993c671168d4c965159323863e2af2990cae3166612e4584531f90ba13145694fa5898a2e5a5c1d0311fca2e0a62fc0911f49006e032801b25d5312e96b83168017312c42e92e312b2002c6224c4b9896499462f4c4b987a312c2598be2a63b0194012926898bf2ff42538c5ea63710f421f8ad0a6332d3427c8b22a62f2c9c2578b0ca58b1a0c19d929f1fbe10c428c80912589440682284f722014c561f99313885210ac4645311863e288a981cb1512462ac4981930f88c23ee2933d26714514c3626e92e982424ba2985d2f516662c642588926a61319d43398aa6a60f289c18f8ab8a60b28b418f8abea6072c8c27b8b14a60310a428f52ffa5fe244c2588ad4a5ff131c2568918a5fb4bec59484f716354bee27d84f916194be621d86fc8ef30f743bc4dcf87ba373a97bc9cb063e26ea97ad2e325b54bce51c831f15954bc6964831902f60562977c31706de4bb613b80b505694bae18c831b00ce4b5a974c4f519494b9e032806706354b962188f92a5c7132425784c5126d4b860438091036a46c296fd2d7005e4b760969268a5b3314c09692d8a5b74b6c25b84cb17d94b6e49c84b312b94b6662992bb0252043296bc2c9059600ba854c06521512d6633a867316b1206e7e2831b011a206c0da815aa5830c6c18c80670cbe4b0296ac0a1011e0ad2652cca5253d4b4e18886c4a5a30404967c3dd1cd14b3619d836ca5970cec448496192c20f744a452c982b2057405981b4a58f09dc11652c583063e92961c683253d4b0619d8fc506364afe14186c2a57b19cc33a8b7aa5770b0c1a5868b24ee0bfa95cc519256710c436152af862e207c333529f86761b1294ec38107e14a662f1922682df0f740b7518f89ee44047b24bf9887a10e45fc4a65887229928aec54f0bd645748c7528f8802444c29652898992131449f5257834e0dba907c65d08fe1a828cdc3350586483a8cac1211ef1449e8ba903aa1a7179430f4ff78b2a16447eac42f07813e9604e81891f89373e230850122b213726e5c6870586356e18b8319012e04a4096920e9a37206c0ae4cdf81c2062c0ac4cb38242314e161834b06312e46161834b062d224e01782c903ed204e1dd83d88fb71e4c3c58fb88f730e041fa47398f161e4a1fbc8932531026e33786751721008603480210cd61ce404d88130e723e9409183d707e60fd4215838f0f72048c39c83f30856107c1fb8f0b0bb62cbc59183f5003200b404d80210fb6346c5a647db959219bc27c88ad240a128c3ed892287ef048c39c83f5071e0fcc2158fa507ae0fdc3dcccb316950fde091873907ea00b41f980a1045a28dc5978b2307020e3401080690d1e08ec1fb9151169a19bc27c848d090e128c7f483230fd6266c7b986b5064a466a3bcd0d319751ce6010871f024619ac94786aa8ae3495c4cd4373808e3fda091c0210e720dcc266853f083e048c1f884670702121a1b9c7790e720fcc1fa8381083e10ac1c78fa51bbe356c1eb8cdf06e615c46e584f910122bc456e839b0f7122de27c8c528ef31ce4010866b253a008438f873908ce13b48ca866b247e0fc4050842b0d561de42cd8ddf0b26449c2aa81fe8ef3008423384ed02621ce438f919507e2023c0d8866b0d56176c3bc83d71faa496423384ed026204cc086871f19be0dcc2b88dcf131a266445b898a9b9f4a2451a8af1155e2c4c490806d032204046e75289901213ec1918a2c8ae32b645968571161d337e59f8b2b166e337c5885263864e40c266fc4fb10111ce6010866b00d2337c04d87391027048c2a183f307ea028404f802d005600641c6838124c6204c246814f0d56176c11692691f8a423c32f909e8e731ce466f83d72512492c5938b33156a2c6427b84611eca1e4c3c592939f72249a944ccdf07ea0e3c1c6802d07e610ac05087391f4a008433583d7164e2ccc5a984f910122d149208de3167a2ad432f8b191eca1e543cb87bf100e43348ad8fe4a3373f140a788909a6b4a9c566481d8d1a155433347558a0213e462f473999be00841f983f5083e10ac016838d07021ce4904909f0d8e197c19d87550a8634d4246814f103a49a23aac3f5003200ac01683f3013619ac1eb87550a9a466c90286ab0946176c3818ff30fda402c3d687910f82157c8668237145e49767b28a2ca337027c1eb8135063a084c86690630f861fbc936475587ae247c5958b1f158a2c440cb919a8e73337c1fa838d003200ac01683f3083e026c010873924c64a241f980a107ea00b4215841f1e1608b48a8838f0056027c7d2806907ae04d47e2926f064a49743aa928ba52628d292eca3d0646268239cccdf07ea0e041c6802d07e6) (ReplayFast.packedGroup 6 0x4cfa9b9c16f161143a6874900a9017202c7b552a78d021942874d32526e64a9c9e084bb21d2314c09086970fda1e449829045254543a6874930927820c7c5178a2d27871c3c1ee9266a78312ec0978c53063e288c5168f6b08ba1fb43bf84770742499a953d37302de4a9a9dcca2515922afc4e58673271b07749945373a64a4d3c25d8ac9157e2aec22e92a8a69f05bc56653298d223dee7bd91bea61f3ee43c387eaa5bb1a0408092dca58b1a0496252dd89ee4732968c39b00114b3e342859b0d454b1608091cca4ef18047df925da4ae028a5edc3a1073e2f6a8f4c3b30b1d2f5e1d08bd6a39b497426f4bd7873e2f5a3fcc7f90f5539a6340938c82df05bc7348b2aa27747343e94e6982de39a45974ed5864a4a6a3a6c50109bd1416042874d0a093b3e16192770e1539a689d816f1d9e4b1428b8b35163a3b54010925915da0f749c98e689dab496458e8a31161e2cc496785010bc608dc76a91e8a59f2c3c59893b70a024f0a94dc67908c214048b886b4985300a496e4c15982a140461451f7911e4d9428c51e995562cd49a28b30a27704bc76792c126514026181880e9dab40249da4ecf82de402a724d1d713b9346e25c91f68487090c56b4b79a536475a1dbc7610f6505be0b783b716f22cfc68d88b7163e49645888b39155a247c2308fb90f121e448f483dd15dd346e0b7925927720edc9d9865d0cca119c237812f24d2005c18c8325063a4e5c76a80f103161a9468d84a30f8a13d489d4b7982de49641db934f0a2e2de49b98ecf24b24e4c27c8b15146e2ac4491810103ca27740ee8e489d9f49649b99259272613e4767930f00424b3c0ee8a2d1452288c96888fca59f273c9e092ce9d9f49649c984f9278a00840f28ecf278e0f74574513ba2761ad29e3ce491d9e0f74551810112294e4e8af810f00520b2c9345373969a2c6c57c846107ba4dcc9c9530fa61e178c51c81dd13bd4c3e9db84f90d62200440187c10f164ed411b8a2d14464c3c47e53c589f249649db81e51c924f0c58b8ab3020224929e1c5e30d6240a48df53c191ea272408089d2a77f491451e4ed5863249a41b28029272d2de61db934f0a2e2ca497d8b2316f22c945178ed51642364440087ad27771bc44ea4ed5945e166c0f289d503ba3b525bccb2925f6178c5bc88050dae3ed456b4b79a68a2de29a7c3b7265304bc9d9866508ce455e9a79268970f2c5458280f5a27e337c07a46b7a76a402435b4809a2ae16ca0b7d38f076e05bc4048b8698ab0e7c609480998aa499c9dd84f9063e08ec98292f307ba20247b28a350f2e1e447e988070f42128c818835b0a5d31565678abb04764c142a683dd0cf211847b287930f2a1e5c3d787bf100e0af42db915b20612e1e99492a282df0edc9948b8702de31529dec64709bd05be18f816f146d31561db9329252e2e1e560816f1591230e3ea88010c420d6435b42338a9a1884119823d11864ed25bccb8718aa2de42f18dcb064a1ada5c3c67920621ac419285e31b962e1a9ddc31f14794ee633c867b16f94ede33c867b154d4ed62a685b2a6530edc994519da33a49a2994d329276704bc87d84f118be4c029d8ca3d01ea28b2994c46726514ebe0ee88f4a75b0e7c82153aba3be18928fbc43f23ed4e6e164830f27354ea61418fdea74f153c33f85e1274b07c42b953659fbe10c4447525d8e72127a5d7c4290a3112b690885b0876f12b4960812f2589090e1cf84b9145e2bac21c852d0f421eb43a583b70486102237ad36522fd12b69c7823b175e1bd4983925d24ce0e6c21c831f254628ac09784670e3e12b498251af825e46ba256c4f109ea12b2947d1130801497655e8ac11576119c38f812f08720e6c27884f5157e12b61eb84ad251d1bd637a93a524ce10e41cd83dd08021dac3c7831f24b94e9693a86f58dea2ae241dc3dd08011bd63348abb08720e6c1ee86ab107610042ee8ac70ee23f4c90487a50de94e3e9388ac4a67b11749394baf88e62ebc951938f24ce08ec99e9274a7470e7c568538fa71e2b2294dc7b30ec20f52887c3dd0742410c697878302421efc94d831c97831a0c3244baf825e4ca49a790fb09e249a4289851505960fc488792c895132f0418f8a8894f32ebc18f8a788fb7118427b87db20894e861d09043273f42bc2b2539d950e0c7c5de539b9fbe0a0c1164e69966a2aac587891d02021404734534f802e00a49a74623852a188a9ccc43b08014e5e0ac815b272b00fc0785393963624a455b92fd1f714e461438c66a71f2ae499e8abaa71b11743285103a2062f8425889349acb35945f684ab12714e2e7dc88fca71310f457453878ce6435a9c2c09f08a14e0e2608ad88deb128c37a53818bbe13d4464537f8f261e543f787bf0d2619142d9537d81420a0c9bc537b825210c428c53798a321b1a9b1c0db021d2e969b1852c94db29b418f8ba4a437486c29653778d121b0a9bac0bb036a115604f8454a6e71ce47b25371852a18829b7c43d26db0a542b0536b8bc6449a9b4c3d7219532ee3f78cbaa20712b426389509f5f12e48818faea6cf005c01480f094cb10f45324fe3873210e425c8fe320854d963c9878120854d8e3d387dca6c3133c1dc5329825e4ca29afc43d08722f929aed33726b7010c0ae535988c213dc7dc53578bc6452a9aac09726a70b9c18b535187e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c579839b249121d611b8243146e197c43a831f21ae2b2243aca37025e4b0493c485f95ca47ec57c480b9f7e0dc211bc243046e199465d8ff10a9a0b0c15e930910be28bc5168a2325c61184405485f8486199411b8cbb0cbe435c97e82c31fe24c240b78cdf25c621d442f8ab699bf4c2498b8b87a71a275240dc45f1ed908de11b8ff104860b0c40d8a2f145a12bc66f481b846e3fc412182c3170e43a211bc243058619949d98ff126124bd412190390cca04bc87d84f107ae145427a91b51fe20b0c1648663103648fc35f926f0e063fcc99487ed0fea1f043d390cd0a5e08dc512819711f943562d8921109c13fc60b78243057a0b0c2a690d50cca32ec7f850d786764b0494f937b0d853fc655a8b190d022c9c27b84610fc61e249494cbb825e4b049d9419f8aa6067a1cbc12f06310afe3378396818714040614243848605bc985424384860afc5974c9f89ea1b1a15fc2bf048628c45878673072d0afe12182be8f1b1e3424f477991a64a6237ac4c9095e2412194c0c30d29090e37a92e3048508ce2f182328583117c061c7ed0fd61e447b980c309bd090e37a824305820ca458a86730d2a2c5426c87ed0fd61e443c3904520324c0a194c3290582090c37a8a2d0ce60f7c51e8691193e28a21efc67307bd0ca612186f5065219bc9c68779139d327e1ee8cba94fb19bc43ad1ed0d290ca616082430dea0ca480b812125b22ed458d43298582090c37a930906522a9c55b83dfa3b23e9a194c6f526121534160824307be217c7d3833b0652048418b8fff21ae084c5748b1307ba21d47f9485f963624a48fc8461261d0ca619488358cd620ce2ee86aa87bf136427a84f725fa246419d8f810d8e0c5c3f685df04261f049da43298582090c37a8a7d0cde13e49c683df065227221efd01710be2742194c4f9193e19bc22389d1106a20cc95b910f07be0ca434a44478a9a4ac2194c7ed0fd61fd43d687911ee61e9c900932f1fe214bc2968163065202bc22351ed8fd61fd47b987a71fe214bc192818b1121476609090d685831bd416084c911fa1bd416084c9063e2442160c2c10475217e090885ea39b19bc3fe4707957a1eb492742c184861bd48ec82c118a647b40908bb514590b06166854d09b24bf493f866f260a47342308137253640c40908801100649a43f1878b0372033424f82c10e0e45aa8f6c31f2771476612186f5170e337a8e6c325063204845da4cdf945a288c27b84611ed61fac3c3938a970f4c2418f93c3157d2e0e299855e8fcb2bac8fd8ad684872e0c37a816f0486331498b8b8725fa2ca4591854d145e2bac95a8fe924b61fd41fc87e4970f2c8c517833b25b20c5c55482131ed61fb43d687c1276a177c361868927762c82121c00f170e4bf4591824315f92e1e37a8a7d025e0c6418e812f042605bc98f83250cde2e1c34a87ed0fd61f047b990cd1fe20f5c27a84ee97072e0c66f5199a2c2207496f4f7ba3b21faa66fcf7b25461ab437a812f06320c948cc8a2d145612bc89e8cdf276146660978319064a0c7c98280f515793dee53e8b83998a4a8a37ac6f502de30a486a8b8325b2454480b8097024204a48cd868d16a613e45a58b19168a4a948224b838dea05bc8cc8b8302422c6494d9045064a1e5418b87bf04263dea5c1c4f906320c741928213170620043e08f7b969615347bd85b6a333435437a816f2332048455a8b190fb6249a8cccfa716a51bd637a816f198a2c9a767c34b0d163b3a662c12f063219ac233871f27661af48ce4bb5895e4e1a5bed17b07ba1eac3c784e08fff01243ff4a7d8dea003c53e8b4d147a12ec92283a294fb003c585485d976a0c7c53e46f58ef605bc599816f0dea28ea3d7c06b080d1bd69b9800f10ba0b0c15e866502de2d4c0b78b4b156a153433d86f5164e117c27c87af0f263dec26e46f582de2d2c2a6812f09e20f5c37a8af690bb43549b9816f001e43fc5a5816f10ba45441098cc5164d21760b78b5302de2ad4593885d02422df41928317042633167bd8cc490bb13e418c83251fca20043bf885d275a2b8a87fc12f22ad43560b790d5147540e6007866527652df627c932f20723f92007c00f165643fc00791992582048409791cd25b22df25c2c5ff24ed2df625d91ed170a4e1c5be51ed8cea2c7c86b8b10a39b003c5805199801e28cc00792a0a1ff003c3bdc16f167911163bd8444a1d30c7c56050d5863e4d3a7bdc3dd15ed21e62fe92090c7a421c31d45338f6214ca42fd0d522fd1da611893b48deb0e8492f91ed0b6d08ce11987d50f5a1f048df86cd846e4ed21f0d19927690e8e7bd8696820f13d42ef86c882070994083400f801e2c3c08192d9001e0afc25492bd165e28c41cbd0ff26510afe0b78b3282072bfc007d0e92576040c25d92d9258204bc090833b2612003c58a8b0d0a9a117c87e87910f821f8c26f82bd09ea0c5c36380c58426177c2d9400f8976435c5918aa90a9a117425d833b10be21847b587ed0efe1f043f1914308ee0af415f80c507420e5c1d18317001e084c3b485b30b6e105c1f04103a57643a496c92c1025e04840b7813716322c9c43e887916962ad442e845d09ee41142a6868125ba1bd48e68793072e0e8c08187810f5e1b348a152bba1d24b04097812126e62bf457d846109ee19cc2579045239a1e4c07b87ef2576) (ReplayFast.packedGroup 6 0x31c01e933894eb14fc31486c0906b20d404d4a43829e151a4c0c53f0a8e143c875439187224b5a49fca4314e120ce1bf83c28e0f112c22691788ca315342d84477801e026c2668d34857f0f741cd8d9681370afc23b809b0586260223bc2bf0e0e026e328847710662c1404d86910fda2f6488d483388ee0afc3478329001d16ae28085aa8487003c0d582430cb2197c40dca810d551c1e1618a8c8ca3153400782bf035611dc32882bd0cb2197c16582c30d5620cc5408ba9127e1c1c51e866f10364ab2383ca7508be1534383845f0a9a2adc66f8af8927f1964355865f03562a0449f8a2a906720cc32847078cde3db2328c2bf08ee43fc328824314f228f43378a2b0e0e4ab253cc24321fe24fc53a8a790cde4e3488789ce94f343fc121893f186a29d6594866f170d2606614800f0356454419a836f054e0abc116801701e201f40af493f961619bc9c689d08487003c8dd81ab0676260418b836f0ca60a9c121801f0459194615f90ff001e06ac23b8a791516194449f845f14e9194687f8a8d1516003c0d586511ab62adc1198ab29ab719d461a82330d2a1fb43d6920115c130d622f92aa8ca32c943288b2895172a2c5154a8d9852003c0d59151066a0dbc13b822d25de1dee00b877a951730d45834a79801e0afc0d584770d1e0cec96c88909303003c8dd81ab14fa0cec18b836f054e42441168733003e3f7249fca8b151a19464c0893f064a1d1a15fc23b264a0afc16182bd08ee29e42a68d5b24ce0e8418f8a2f1446117c33a86509ab72b0454f8abb08be337e33a91ca998b040472b42bf84764c9487f82bf145e1c1e8878a28857f0c7c23b82bf24fe19bc34a87070fd932ee345834b1ab532461a58ffe98f7456c9da4c3584662c2a5dcc68d0b2124fe2f191751fd116ae2308fb688ef003c23b82bd0cb2197c16582c30b5624fc3558d3503562a045848ba9177127c61d089f097732bdc5a58ab5164e2d4c1d0854d08be19ec3284ba9835604bc9cb4a8186760dbc31586c2927f11dc419c65910652176046807c8f2f0c0c35145ab801e1bdc2ee83a705860b2c32c82bd0b562ea40d5939702420c44097879706de2174848893f08be1ccc2a68a8109ea4edc7e54ba984761bdc2ee83a70b5629e416182bd0a9a4c94951845f15024edc3288b7987424e8a540caf916362adc1d092a694f30b2c332800f025e43ec278850926a116ae16182cb0cbe0af4332800f273629b498a85ab15e62c544398b0510de2ac41d0845d0d0219442a58b411fa63ffc53c876b86224e5a2d5c66514da0b0c15e854d0ed616ac22f92a9274649ca53cc1a30a720f7a45bc01301e242a22d5cb0d155216ac734476b8a9a2b9c57d8aa514562bf4569868107ba11841cd86d31dd61eac3b588b6927f2c545a68ab1124624fc5914a759b16289a536c50b21f5290e0ee89fe916f4d2c8bd47d18f5a3f1a3c0c5e31fcd11de3e88781116e43fc5218c6b186a324463d845d0742140423b877d0f1e137c090915694872bdc8878b26927f14045bb48b78fa22c243c0c00f0f0249648ab8121025e1e5c42e845f116e2f645a6893f20861df43c784df09ea14043998a8116f2282a45bd10f15f22ba422f8501116d217642e8afb161614042308a4309be1e4c3b6917b24fa28aa521cae707362b4a3cbcafd0f2e2c8a4abc69f1d911e5e58685ab26791e068ab8121025e1e5c5918a79169a1e045dc831f15011e0622f850109be1e4c3c09043074229b242ec95718a11e5e8ab812f25461e5c5218ba9063e29d23cbd157024221743cb8a43a21e499a3cbc7971daa372a3cbc50108c22af426f8797100e208c18f8a4290bb21748878ba7063e29ca5bcc43316f1317e0948c5e97e319e43c686b096ef11743408101258a127c090878902b21dfc8ea493f97e22d8c662893e92af31045bb8cbb12ad331628092c49977140423092c4987f19e4280846122e21ac2602c08f0a412e1638e914494fb0d3c094831893e30e7c5ee48b789be1e4c3c09043073e2d74962893290eb0e6c8eb45ab874216aa404ce4f0d3e398a3f1c34d0c021b0a3e8c00f18520afc0d5833b06de0c5c13b822d002e46443bdc0f102bd16be28786c6857f16bc3bd8a37057e28ac8878d8b14b51dee3bd87d108be118462047d1960a2f6423b831f0f0627c43d891d68ef71dec22f8461063e2ea23bdd323221e0c7c6c58b948b5f03d495145ab873e2f521efd0f10d810ca60d592ca857f117c709423788be1184622416f869a4afc18b40f5801e142c3e887c4801f05bc595816f16720afc007865f057a199411b816f1976435c8f78b1f167e2c4433788b70d2a11843f687eb0f221f043f18f731eca16bc2d58808801f003c15f8cc5046e05bc8f78b1f162219cc1ef84f708c20ca459f400f82de03d411b800f0ef62cfc45b8b1f0cde2c04588845d065103d60b7800f025e0c641928b3f160203d4588477ba4d612bc61f42bf82de4e3a11bc77b02df08dc0b78b2e84870cec96086c302522e120b7c24302de08dc96d4243848605bc11b8a31057e2cd2121c243046e21d432f90d7201521d611b812f2582402a0b7c16f166608de0b7823710ea4a244b884c7180921d611b8243058605bc5a58a3710ea2d3466f9319063e29f45644cdf848608dc43a8b4d02de2d2c332812f09e20f5c7f487ed0e96)) (q (ReplayFast.packedGroup 6 0x466687282231ccd43962ec90e4a32302c40814ea78bae3a9a8c4c2a90546028a8bdc33b06de0aa496051798aa60f028bac6830d820a2444751719f5629b28add3410f061b5c30f51578f5a1592899c61f22e63dc2887c6890c1e1b0a881c1d90426096285dd0bb0d8d43fe43c8ffea1db177c30f50e9808e0ea286bc5110a85423e05d902ea1131b0c141816f063640e606e81349fe306b47db4fdd8bfe43b27e5cfb70d861b141b68fc786d63f1613e91889f6f0d141a180a29f530d0c361827d20653e960d6836e9edb142c2a14f65832614ba796c4f91fc932b603b8cac9e47023404786169e33027404f86169e2b019403484f09e2742441bd401b80ca019c0488093211e006a784c4c3097e24da2c5c58b0ccd32ae0d5815e988b4b5c622802e98e702346554b8f82be056c068916c8eab1d545c78c729dd7023405084510c813b9e017812d25d530262648c089dc717ec2e74ed59a5648e46744ec98306055a75cc9d1139a0e644e74ea78bea173a73dc06500ce0c726f3cee31bce3a9a734cf091e2a1abc78c4d5b80d2356a731c1890631393e211851e9c9b3e6c2c942b181420ac2725c27704fa173a722c08b2709384e1928f769b970a4410842b1811e0ac2415c03710552e1e04680a1170d356e1c0802e99bf337c67a4d2d8556098266fcd0f197704546994c7b86122252635c5ad042d0e361c683ee98b30bec17b818502190e463328663072130160458c04988f0a141004237846e34b4623412b825613b2622c0e9025a4bc25d4cba90c8530d63468bd90ccd2df65be8d4098530bec5fcc0db0ccd2f661628bd897e7010c3f84b7d96fa35aa5ecc2c7005d2f562118450978f0a1c1004bb3976624d42648be29767130c25d893897531144212863c9737065c5cc493f927e4b225ccc4390a692e3e27d8c58970f114431f4b7d84123542546c43907a92a2e7b4802f01d21222540ca8117362ecc25c8bc695033e9425f84bb173129e6450910294eb13dc4b24a6d808e03c252ec68712e1034e06980d50ccd290e2ec86f692e30b1c17b495982fa147a49fc17d02b12416068815a92031a4c81d932691a72bd421c8ae0910b10fc5fc8bd490f7234c9134337866e422242fc0770552097242ed0fb0f8a215623683f09033178c7d947fd8a021de23fdcc7b2271026e1ac8f76803f026c00f84c109562fca3f2c3271eed1dde2658ad28e7312fc265895088ef11dc52e84cb120911de25984b71201090e25384c11231079e0948520813731144ac84b517cd007e4a184a712c5000e001809b0cd6003c0f386ab0bba11dc8a881ab066a0dbc153822d002e090c161802d075630a480b8129012e466c336865d0c6a1a543f687eb0f5a1f047b9801f15e62b7c35ec39b1b3d11de35e824326121ddc34a87ed0fd61eb43c384770a9a2ac439c8b2288ef4c243f28477154647ec550447788ee47ec57485ab12291dde5a6854d245a217a35ec243001e19ac35581ab08ce04bc38f87fb0d6e05648f884f518be0b2416588190e6203ac08692050d7a0c9498487fd16362adc4948ae515f204041cd8d088e73248c2d58b1488ef244c2d58ad483cf003c04d866b00061aac2ee824308ee13340f38b4b14762c645718af716a60b0c80b839b0ff60484593850113c207745be4477801e46ec0d585470a82112c226909118be0dbc19b82bb918a028a0f3c003001e026c33586ab0bba090c8dd81ab099a4e4c5a58a3b10f62c644938ab515c62bdc5a98101073611dc5938467025e1c7c15d87fb0a121adc8f8815b18be12141648fbf0eee079c7228e4d0462392a23bc68108c20f7428085ab0e721372001c855058611dc001485580062154983823b193a1fb43d6854d10be47ec3378a29271a273a42accbb08ed213655c88358a9a47ea23bc23b26121a443f687ad0a9a499c8fd9306803f153442f915d08ee007c42a91fb109911de57891fb15b9000e04d84770006199432f82c905861224075864903d60c1c75c887b127e481479186b716960f7459346b7825e13c2001cd35000611dc41a809b0cd61fec35586b70912123c53c865d08d2483c32483f50c4e372c189823b1b6237042d68d668d6f3f4c335800f0ff6221442e814f0d0e372c7d4831d0d420c9410990210a7e13d46a586b713ba077451b46b7a4fe1c0c2f586b6910b003c2a0854718be112c2904835906a34d23fdc00f08ce04bc934802d0ff521760d1814f2269112630e8448906b177437b47fb8e3e44cc27842bb825e0aea35ec00f025e46d438f853902b621747e240f5811a022c1aa401fa63a4662001c09b0cd6003c3558477106a000c00f86650cbe0b2424487e30d8608b43148a430635007e33586ab0006482c65d83071b01000e335800f0d560d2c1a78bc10006199432f82cb061e29b453a81130a1e1fec1f9897080070d3c1a6800f0cd64c7400180f50912007c0a785410a8e2214867401f869e0d340079269233a007c35e87070a7d03d6001800f06960d3c614811301ea19ac5e086ab0cba11a42418a7507ea1fec53c831312e30c1c72b8f2d1e463b9c2d68b8f18d604044b84a79a4d2005c99b4003801e0d2c1a78c29022603d498e834d0cd61aac243848f0cba11a41fa8a750c920c1c72b8f231e2601841bb8a79029e151c00190ce94f3013c09b8fa924d239ec75c81b922d6) (q (ReplayFast.packedGroup 6 0x174a8c5c28923153b960778ed49d533aa477282391d613aa611f82351d510ade13e8631056d4f9e7fe8200871744ac850838b0b4218cc2e653e586fe039a9f1c62d084a4c629f0c5d904c140be05e902ea35b108c29b8518a0231afc6024127a022049a2c5c0d9063116262c4858aa2d71b0432d85cc903b0b14885881ca05f09f48174c6b84de31aa1f1c40d06ee0f8a5fcc0d917f1458e8528f82893b1f9c8b14283811e00b41e0422d850610ac2e4849d07e200b424b822c833b0d740b3819ca0af415c8b5457d8afa46b2956c07702bd427e0518fdd213e108c31f52659b360f246da4bb39766499426584c512a5312626184c9189137263898dc8a357005c03d8258a11b23f44bd80e31455422e23084aca10b0d747554c978a1e427a4f5c2ab0cd2325a4bbc305196d23e618e8181062d1dbe3b789a091b323e446c497583b2013247cc8f9032e06444ba48f993d6063c4bb48d991f223dc0c988d89e1b080417f40fd8bae0ee484b85f71e1a232431d84f50a6e03f2739c5db2355382e330865d255911e621e85348277117425484788133026409d4e0380c6019c84548b7804646d445b44ad87ba12b426e4dd98cbe198c2c74d5f83b20962665d0850ba10f6e1ed8e0299933764739813f1c15331e6648d5f198e08c46654d5f846a08e469f4d3d80ce01948464cc9999234f411f8d5ea7bf176c37b53dd8ce648b48ff53db844601349ecc25f27af02d403d53d5862a199a293c68309ea1b14192852706c100768cf801d0b9d4f4e1d091fea7a327c45845389a7122c5a9e1c6690cd6134a9dec9d716560774518470d8e1a102264dc1dd1455258e097901692a325444b184c3099619ac5694963823619a43358c9b12c64c8264dd3c32779258e3348963192f0c3464d49638356325a4a8c66912a2258a9e7cf0b001d4f3648b84bf122525463358f0912a149768c4925c928f0e6c4a353cb816e4f2620f8452a78f06ac2a053c58446454238ec71d0ab94f0e33484c301c6267a0fac26703e93b8e32a86a91dc54f060c48540a77b19a43358b08a77702dc2a350ad8d1a0bfa7bfd0d507ba3dfc32590aca1ab0f7486a53b98bb215442e753a5a3fa3f1437c467f8cfe4e92786c5d70bee18ec9b9863c9cb73b6c72d82d31e1945de2a785e122ed4a260be817719493f1e19d9365111e3f1c7ef51e7862a20849574fc79f8e4b32614c5e12512479a17dc07704c10bde17b82fb030a30a408653b786760daa9d9d11b21f94ec633385991ffa4ec280ec01720394ec614282f103fd4eb601f8080a7570a141738c66a06f07bc81b539b8c061be29c9c43b0c493f162188fc4a71b4eac2b248c78732231a731c4310852431253dc1831cc50a6614c8d4e937b26f414d8a7aa717013c0298d0a838b071472f53739192421c7ef522789f2489a3c6c45d0cf240c427d84a50f191fe622f854d074215741ee87f8a36f480425f922c9f93011c2434ea79f5a11747e44e7588c246da6eac5e30b65066e2ec822306360c5c33180dd0336174a38bc5511d4d1c4e9b98e751ba9077e38b871303bd4e1e06880d509d93ece2f286771f654e162fa90c4a6f7019c141908ea6e705146ea535180aa185421886c49c2f10841e246b189f23dcc3c793bd0d6138367db86c49c1314fc05d85409c0b13343504dcd830e1d44290833d1b1904ee6e68e090276385a6edce05027638326eacddb0272375273ac13f1ce94d3e0ee8b3ca69745cc3124737955a077451147118512185a0cec19d0e221cda99fcd03023235ca99dcd4b023233fa177c20504020bbc7fe5339805203b2997c0270755089e30382270b9d4c9e067810ca64714dc0c3848908d6043298fc4d902694c7634785a69c7b059c71e5319817a114a98bc08b013e114a987c0db02254c0e20f929c936b41a48a883088ea3061c08846e18ea21b824d3c9b511d6065c4d352ef923a246427d8928a5bf0e4418b427f839a09fc0ff52c98d0a081404e811097934b24467c17902b11f662f288cf05361f624d5c4fb134b26940cb819311c926964958191134923c64788bc9126206444d548f191e226e40c7896c91e3065c0c988f0a5bb09f43ba8f86a5b31074209852c8be710742f952cb8bb6096a962c50b09d94afe2f384fd0d614af6067810ea5770a1c10252b7830a044295ac28d0c494ac627b852e8db31b6404152ad8bfa163a0f5c04903d54aae071847ca54f13d427552a588520fba950c43b07364a6e30f91df0ab9466e7bb919b224d4a4e2f18ec70ca24a261fc861ea3370c948cd50c382ea1044861527d9ed2121a65cccb90bf2173293cc7bd1009047e08f8690a4df0c6c1b78177211d472e2a687b10f7e472c2af4e138bc6384c1b7828d224d3f5e7eb85b0a4d701246ad525f894a1eec99d8faca22f12a488b4f1f8ada3c7a3b3c2290436003a397c72f0ecd1b3e1bb803d0d9d496e7fe82029063019c0318259106149662e48888a49f17dc31e52498bee173a922c55121c9436632f865d025e436487d44638182118c24f523987ae1732902c497001d3dee7bd8082a3f31a2c1845035897640d2160c4f9058147be3109173a2e61a4a8f6c1151a6d47666a8856d1af5475616190e2a3974ed40ec821304b546762ed82ab0c79445e7f491170fd9466e146836a9def152c4008803100a1eb43d486d71ded) (ReplayFast.packedGroup 6 0x1bf47b541ed8dfa1a4207cc07109461b1c9038b411fe61fac39d878712462c541928675059a1a3c08092b705b20b7432784a10ada0cec1838e5c80e302b429f843300e22b244918b1506762d2444786c71696177c89940718a7e10cc05680710a7e1504704886f10e607ac07c88c9169503e6439886f1c12150429f80f903d710948c540f98d1e15040bd83570d821a2c58a8ab112460c1c08884b7198901c65a4888f0d8a1b1c5a5866d0bbe01c2056c0ad03d607b407c8b4b11920ee4316853e81f307b405681eb24122d0456f853f162a385c25983bb01f23d320f6caf315be397c79a8b05099a2d2c0f58b15015a48245a08adf077619cc25181ec9e6b128c05681eb24122d045798adf07322c549a083bb07a71e0c3af83d283d707ac4914efd8c720dc20f5c1eb1fe243fc5a68af315be130477e8fef16953bf60f58df99fe21bda0f5cdf903d53926321869f112907ae4cd81eb169619a479a4df983d62d2c5798adf015a06ac39985410866128c2668b15160a0e649a087830ebe0f520f5c1eb118f3bf456f41eb918e37e44cd832303d628da463cdf9169a02b40d585410946231a6fcce49015a21bc4398df90e661aac225844d0ca638326fcc0ad1c922b7c9048b4123fa2ac46fc81a51ebe248c29f84cb162a385c08883bb1f9d37e64cd8af3015a48245a08adf10de21cc2a1844b089a3edc36390e7162a385c3168a3700fe0eec0368df89ebf4f0c35548c79c922b7c59c8af3118e43fa724cadf0bb62ce45798a3707363d7c88b87ed0f5a39227afcadf16722bcc1cd80ad24122d042a591fb0f661d84940853f08662c542598f5ea5032ce45798adf015a48245a0854b23f61ec43f984a31fe548b61d09247215f42bc2ae51498536277289dc4cb15bd445e5a6866f1dfa1a420f5c5db03d643fe8558b049e6b0c8c24b8a369cbf0e6c59c41eb95be2d347f78af2815b2bcc0568b0515be0e640f58b4b1cbe2c8c2858b4d222e2c5272fc0ad160a2bcc56f83991e6a410c3c287f503d6397c5a54fef918e2ce279acadf03d62d2c77ec4cb124502b633580ad0d5507ae05684f510de21cc58a81eb0a6e13345828adf1e6a166c87f863b169a177c7f7877d1df93fbe33c91489e6b2c540f584cd160a117456f84a309ea2d047f787891e0f1dfc77ed34115e53a7e8fd8af283d72b7c59c8b1503d62bca6e6c321133507ae7e98b410776152c1cd91fb0f661d84491819d896a0f4a056c4f50bb62ce45798a371b9a44ec58a80ad16962b7c1cd819d0a8e3f4c31b844d0c662d0483e83bb1e6a3bf40ea901d1bf207ac11f8ecc833b13345828c930f061ec443a89dc815b2c545a685db146e2bcc59c80ad15be128c5a68b150cf20e6c940922c815b19e459c85db146e2bcc291861b0a8e18dc3198adf073612cc191922d239a3c1c74f81dd015a0672a1ec4bf118d44ee2ed823b0bb628dc0d5832313353736285913b1f2a373289dc50f0a2221bc4398ff11f7e48927f8c5db047537362ed823b0a722c54287850b07e6144457985db10de21cc7f881ad0356482c4918fdd014601fc5a586f91b9a37445584e5f81062c526b2ca370646003c4cd4c3d8a1623225f0ce0908a614fa0efc1cb1cbd00d610481bb047e00d40ef47d18bc61f448ff4937a276187a39cc93709661ce249bc937096e130c5f04937926a12a449b495394f235945f18953096a30f2394c05f0e5106d605c81b4a8770814142831683af08ac0eb54318676180c7ef43ad808e12141d653f386020b0c19a93f3202d27ce4f987aaa3b7133435351738a96500a370c33b0d9350c494f43a58bbe18748ed86c880e345cc30f4037806e0e9437080709c0f15243228e070b9d390e0f281e90bb641425f2cf4720f50a867508eb305a6390a0cec19d05412f6e5ed8be50736303aa1cc12f0a4150de88883ee8c5718ac35554358b024aeaa19c6890a1e1834360543186da0dac7e286c2a85f36641fd8d96875b44441d6423580d608d46f3542da14a0f0293dc08d24f550ae56d942995a2509e1d08ad2a84b266458180e312414d16059807ea0534d1481491fea847178c9da54218bee1be2a0fc6890d8950760ad803f02b1506e022804102b9506609084f509b613cc48d541781a204d2a0ac0d102ee04d29c4d0a5078522163ed9389187e2c944428b1ca7134e2458747db92522adc59a8b1b0fb62ca2646c7551919158621d8560a51f10e49478b9882571434095522da45a159287fc59b21fd21166928d290412349a416c679252a2fc44168807022a2112a09c1891ffd50462ec822304bd503e21e861ea81b34dc2948dc2a8172c7c4ea8a2f0de22c82a04c33b26c9501e2fb86c281af405c8a8833501ae467c17f54058bea4912321c5db0556190a841c5fb2105500e1d0855ca30f025c8564ea9805600640764a9d960e038c4ce4a9595fa038c4c94a71953a2a5421e8a709bdf01a421491869bd73aa46f78de5046237aaa00c1b101720daa9ffc4f918b92ebe0c18baea7fb3604682811719d14fee7d0851ea7f3197433282f8a7ef0aac1b553f5a4ca369a9f9c68727e3209417c51598bb6114a270c3dd22b2138294dc54b253548f691e8d2aa7df0b0c98040c388c2030a726c27f1c994fb62549246a3c717649dc825b0bbe478a980d0fb0d6e29ec98053eb8312147a9f4c5d90446)))) (q (q (ReplayFast.packedGroup 6 0x4dc0388b2f007643fa0b0cb1508c201c459784f7064a1e8c3cf878b1ee640c45a6834115623ee4491413d8bb60aac7218d2c81ff01c459784c7124503968578fac815f411409e92b08077117433984bb0d2a40d43f687eb0fea1dfc3c387a702763eb424f84630a5a00ec0b2811501ca02bc379819881f701c459780ad8962248a051cb1512462b7c07d8b4901fe2d2c6fc8071165e12c45a68af3238a1e9c05680a281ff01c459784b11ee21fd43d391c515e503ee56f8b1500e22cbc07d8fb1169503ee56f8071165e10fc49180fb01fe147c2118d7f0d3e36e207fcadf00e22cbc21f861b011605f40c381891f1a049407f84431561049674d869f1d1903fe0388b2f032e44dc56440fb95be01c4597843f0c36248c258851709b22d34436887101fe147c045816102fa061c0c18f191f1a3a647358e811eae06540c880fb024a179c2f4870081ff2b7c0388b2f087e248c25884231b6903de0be93fa815b1ecc3fa8c9d1696166c59c8b410a963a7a051cd65233a190c2ef8433246101c656f80a3015a2ac445681ef1696248c051807106023fac29c84cd01ee3b92056cb1501ee028c4cd81ef169601c427a89230ad6040458284cd1fb5028e13189dd015a2d240518ac9053601c458a850b1646118407f84f516722bcc56f843b073618943ea874b0f22102426f806b2325028e03882630a162c8c58a81ef16961a0c287851101fe13d4437887312463ea40518fc706760c041b78ab1017a151c25184cd16ed098e0568b49169a01c427a8263156219ec4ee80ff15be0b642198373159212843a383250d6a20043d68295146e0a3459c842310de21cc19b807715e6056c1cd83131abe1592250c9dd03de2d2c0568b4900e213d45a682d90866098c558837315922ce421180ff0cd218943eb87d30e463dcc1088fe503ba0c9451b836f0d5602f48ac437390460a6c890880484c702b41318b4103de2d2c03882d90a6e2ce421184331692277456f80ff0cd221bc4398feb15920a6c31287d70e4608440ee8a3705861aac8ac8af300ee4ab405e839b02b635b409683a709060dca16cc0ad169227740f78b4b15be03fc2a384cd12462c1458a80f705b23c1c2218ab109422b2414d862489430c0425044438202395434f8e6e886f0c048834263969a03fc0f78b4b00e213d40568b491f3e200c3c582630866151c25184cd160a2c5444b8ade84c702b45a4807109ea3ecc5a640ff83562b2449180710a7214ec0f78b4b0cd202b45a4886d13ba0a6c58a80f715be12d47ed8d731b6a03fc159805704ee09e421b8443045e098c6b38cc51ab137462f28ef71f3d33160df872896ef2ddc5824789899a122207bc071030e043406c80db03de2d2c03881870ac22c1458a80f70c8a2b7c59c839f215e324a07bc071030e044459c8b1503de2d2c03881870ac22c1422e80f70cd213d434389230cce12ac2a4849f198a1e222b0c4cd021a033c06d848882174c3c085848887e7209480b42dda28e441a0f7c07109ea21bc43981ef169a142c288850f162a2c8c33984610ac21a4c3f6879109be048416e88ad23120cec18d836f04363f4216ec07109ea07bc5a6850b16462c5423086730ac21a4c3f6879109be048416e8b050cd61aac28783f315e61444437887318a62ac472e815b02ba14ec29c810b1ba2248a72ec077049e028c6e6c34d063515860f78b4d00e2142c5918b1508c213d411d92c10242137c3c987ef1ee2248a16ecaf3162a19cc25486950fda1dfc9f68b3883df01c427a80c9064a40ec35681ef159241546e682c3063204bc72f8b2283df02b45a4807109ea40ec3f986d701920c9416e81ab0e8e189421981ee85bb01c427a80c9064a40ec437887313360c8c51b8e5d0a7205f42b0836b2312142459182dd1e6a2c1272ec0ad169240ec03884f50fe61b5c06483250e8e18942198e5c9e6b1fb43c8877f08be137c0a092511fc1397605681ef8a8e2bcc25181ee8ac3266c1918a370d1e01c443788730a7205f40d6830922a2086c59c80a31cba142416ec86f16463cd424484871d52505402392ea83df2d242b08ade80e32ce416c8071169a07bc25182dd16963fa43f9875f15e6128c56f839b07a93c1e78387d485bb07bc56f8b15099a2c1425182d905ba3c1c3ad42dd87aa0e7c59c41ef83de2b249e3899b12460b7458280ef01c633d42608ade9fdf04042558dfe85bb07bc5648541034a14fc0388b4d1fde2d2c7f58ab112460b745918b15022204042808e71096a2b7a7f7c92303de2b249e38071169a14fc59c8e5d05ba44ec5918b391cba3fa479a8fcf890e12247afc0471e9b3aa41d54f358cca397e0618b149cbb19bc4cd8923160a130c0718fe91ff21fb43258cc595e61eb4a01420f81c63fe20f7c0ad169201c45a681ef169619bc34987f30dae0b6431280ad22922d220f7ccc505b202b45a4868515be277459c829b0c4a1f543eb87ad0e46083c29f8e0915e6114c0f791fb084a10847fd4cc585b201c45a680ad16922d0433b85e5198a2d2c49b920320a933160568b490cee1a4c3f986d721a51bf636b91490c49128695a837085bb44c498190f681f3152c33f407180e202b45a480f9169613344648adf160a177c58a82d922b62bca07cc0f905b302b45a48adf08762bca07cc0f924962ac207cc0ad169201c425180f90bbe) (q (ReplayFast.packedGroup 6 0x2fe40864ccfa85e333a7bac4f5278d3d8e896800e9ebb17642e74f578cea4d2a7a1c28d26953cde680820919fd3cd6422933f02324cec1048d009e5f01f40ab46d58ce217848f743618daa0d82793c53924553ade34286a49d433adc750856d1d793c7e115831c9e33011c9ad4f078bb244248864ef7a52228ca778c4671edd1b8619d92e70dc13bb628982929bb3198c32f86650b2a4e446ec470ba33e1c2a774c751256e223a72ecf5d230a3d2a6e9c5e1199337e430f49b98d16003c1edc34b280d04e609c83da936326c44d785011371233603288cc828b50ac580839915dd04e666481450272374a6f0d2fd1cba2c72054c0a91bea02c46f640a9815202ac7784231846237821c6c4e508520e326f4c26b217d17c6209826b0c3a17c21f1c5ad07c5017e02f805b00c237a2770c6c30a413b6e019813f22dd3a7e2a3817d0a7d3a6e2418f969d031b142a081eb0a7d03161a58b91018a1b0a73bc67122ed397e9f4842b21c9390602081e89c7b4a0c4bac28d12e92d368728b4d27d138ee1cd939884db113431f4217837e09b410b416d9aea18746dc41658bb2156411085ce82c7058c0b5816502e239da0b1ce3b02c605b47204e3b9c7a38ea5c4c537089d2dee11190748ec7019c3b14b5f96be2e241dd8b7a88ab022c22a4e5d966a14045874e4989f213dc5fa4df987f216c26cac33b062d35967b58f752295357e82982fe9a5b008487b4d179e863bb42d68f3699e3077451e4cc59e5e3c7c76d4cbb8a16481a54eca9d124932e63618fc50d89327632f86630b2131f6754881698af152c8fd4c1f8d16142c3624c0986a2443a5fdd42d0b312fde5fb938315fd2fde26384bd15a52fae21e8624975f13d40f64b7780264cba5a6c42b07dd2d2e08c8cdc9693018c12c476f8ede2c2a3ecc9d1160e1f6458140f3805600640794b418a8205e45974b39854a18fa54aca9512352cbe70481af0a812c8e05981ae962b249c4cf80e316112c1615c825895e7130c6044adf8ade1232477c96b125e064c47745c58b8a13aa178c6630cbe164417886c295931d5463e4ab1887e10ec60f41eb817607aa198c1750661035e16380d6946f19e494a49dd8d0e4b224cdc5d719711d1e3a38ffe8e57027439543e387f20f8a250c6550941092612492ec856f02f415b42278aaa089a491c2ab259521e6215925890e7175c924401b804e006a437c5db1a5921b60a794148f77175c9c2479f869a42223acc68518ad16ae33c85aa8e8f345c43c472b86864df2380c1171975006e009801a803f1ce400f41238b52048a37ec37f07121232379cbeb17f613ec5fb46b58b9a174c21787588a4b02cc292468189d22eba2f4c0ed01de011c89845e780860e041d5433184ea0cc22bac1750d5e470a273c4e724ca0f341e58d9889cf4fd46ca83cf1b49137e266853e8943196c3319388893703ac074819e88b30a1410240e58a9612a40724443874212ec9d941ed899211647fa40ff898a47143d087a30f5a1fbc86e91fa810703fc5a58071165e2b7c26280830d2e1fd43d38b9915e5020e0418ac900e207b459743b799e21a5a0ccc92301fe2d2c0388b2f01062b240cb84c90d2e1fd43d3819886e70edc7b140ff80e2359407f93df169103fe0418ac9115a01c407f8b2f15e610f42218b0515be2ce41cd8b1509362c8c8d7837307ae18941af928e893701c4579839b165e10f407f84f70a5a118e3d1875d07a9110e0388b2f08862bcc21e80ff15be0e642318b231fc6410c27a878311921b5c876446380e2020c4568af307322cbc58a925f16720f5c3958d1a888701c45978b4d08862c1456f843f15e60e647d78b14888701c45978ee9169a118c07f8071165e020c56484430a59118e04188ad00e22cbc27a84f90e3e2c8a221c6fd0f4907b60cb892281f713ec91940ad8d020eec2a581f10ae9028e9898614810701c45978b15015a2b7c0418b4903da2d340518b4b00e22cbc58a84fb0cf23ec2051cb1503da2d3433c8071165e13ec051808316922bcc21e80fb15620c042278f2681f707b45a68b1501062d240388b2f09f62bcc21e852d0f461e2c3d087ad12463ee432580fa83db2bcc22184f503da4b0c5a5444380e22cbc0418b49087a03fc29687a50dae07b45a58683281e177c8684373873601c4597843d0faa1f743a591f50f4e1eec582852d05b30f5c23392a684c7199432e929f09ce3e9a0f6c1ed162a19cc0388b2f095e020c5a48af3087a1a443fa87a70a5a13d419d86c683db2c543398071165e12bc0418b490bbe2b7c21f81ec81ff03fc56f41999dd214d20b0c5fd0df103ee59c91fb15bd020e0388b2f1aca0aac2ed8b1501f60584873818b0332495c0d082630a5e1e8c3f7808324a9098e0388b2f10de21cc27a84fb169a3f74363419980e235940b093f7162a2cbc4cd819909ea13ec5a6888f03df47f4184419980e235940b093f721ce062c58a80fb165e14bc3d187ef01062d2c1808ab1124615ac7ad8b0482c32c5407d8071165e0c940b0899b06762d3427d9031100e1e9c7fa892282c301c46b285db02c22c8c0cc84f5130906660388d650bb61bdc5a58f5b160a04dc58a835700762cba0b0cb1501f601c46b285db06ae2cbc26c84f702c214b495884330316190c7858895093606645a5859b1c920c044ee943516823b840f88ab08333) (ReplayFast.packedGroup 6 0x2b6c5688ad515ae020c230854d095a177c5e08dd386963f7a600c12f235e3bb4783881680e32ae4038927497df244c25b8ad497a7300449d84b717dd01c655c807115c1214625b8bd280e3035c56d807115c6244c56c84c9032e1a5c3fa87a708f22b42038c66b0d561764571885112262b5456880710ce63dc42a68ec70fda1fcc3c887c10dae374c56e90b709ea142c73a8ad6814723248ba80a321ed2f8626688c917c2137a712c6831d022322711d1c921ed357e02183aa98bf096c12f8bfb816a0ae25e4c825179116be330866517f514c604e913681af2b4c298833b25ce035c7ef888f0b5e1a04a048683280e19f47e383011ffe4aec07789cd12a6262c4898aa115ba038c0f88e250d3e388a340c51125023e947ee467d86764b9c87881a121ce317a2d7cad301ae16bc56d8ad915c2254c8998ad08b5f14c419d80d7111e3f7ca0486830cd24b9c11685110b5e1e7c15d81ad06de45ac92c917b17ce1bda2d7c5310676035c4478511045a4b9c7e383011fbe5024341866903563ea4819924d05761f7c05a869f1956056c8888a2701a23f5423892af057a376456d89cd15aa2b740ee845d0cf9035e298925506763ffc2d7928901ae4b322d7c53124aa16bc340833b1ffe4b9c06b93b7259a3e8449e40d786760c2434582c322a247f406b919f1abd4a4628986c6a5030abc94045af8a6249542d7833b1ffe1a0473083088b5f0cec97393b7259a0abc15381a51fba16bc15d4e61845a1a2c80b91fd01ae144409a468186763ffc730928f0556003c2d19407210e1cb432f86811f4d4a3e19d92e706de495c94781a121b23f74361528f86764b9c1b7925703423f7493e93790d8e196c211899b279d398619d92e703560dbc1538e60a50324f47ee85aea4fb0cec95c929ea4ef098c1fb84eaa4ab007c92a526f8cbe3652935d3c70fbe151c287808d08a549964c5925d8646289a92cc821026a0b2c95752558b4e0e9c269942b1e7d494612480b51b2a0ad432f8ff09cc3134c3efd3c7130214444a1422d8a1608b2298cad30a622ae236cc00f0b7114c68b787df0cd214c436c86f70bae4812462c1011cc11f7e298800b0fbd1d8e4628762919b23144664fcb918a3f2a370c8c50dc13a064628e809973231465c46b5918a1ad27e3c8c51f8d126e462849a83d723140f542dd918a0b72364c8c50d912f964628be49bdf23146f7419f918a067a7e0c8c51f81420e4629082a037231480d449d918a1272927c8c524d540be462902ea31723148c5509f918a427a926c8c524b930d64628c34936b23144da5249918a4e92706c8c51c19491e4629372a427231493e51c7918a4dea625c8c51895462646292dea2d723148c44fb7918a3eda847c8c5211d3f764628fdca2d323149374ee7918a3b9a1c8c8c5072131164628c449ab723146ad4337918a0cda545c8c515150f7e46283de8e0f23143834bd9918a2f62878c8c524ed202e462880aa1d7231496b50cf918a4baa449c8c5112507de46281f6a0d3231483450c9918a45a2414c8c510510ab646282aca0db2314864506b918a43aa7dfc8c521e13e664628f989ed323148364943918a41aa49ec8c51f7d00be462802e8fc723147b447df95c614c456d8ad9077e2b423eec5f704461f72298cab90db214c48b786830cd21aac3ef87490946482c1a586488fbf19a424b831f14c514c62988ab88fbb398c3604749892e44b40014531a2de1b6456d91c70a621d244a18933249a24f23a4cadb15c6130c56e867121fa2b42298c8c50d1248243f18511219e45aa293c43d053618943ef87dd0e921e9c23c85270a611b6656986d915712176285885c8db31b648b7517781c6244a36ccae10db245dc56d8ad12426228456c5231825e314a909d13315b145de8bb86d88f37142c3cd51c386962e442df8fdea3270e84499517795c22b6c56892751486066487f8ad70a161f14989885c97c310945f0516f8642262a8b5c4d3130323144c046d995aa2b6c00f8ad115c61b6492348558a164b1442a84eea2b73e6c2cc51498bee1cb4360865d0cb613b41898872970b43d481840e5874203923a7c74f0c3d19f62a5867d1709451e17492b6a2772314399902f204544de462809f262e484a899c3a122361e843ea87572702503a1dfc3a10886191432383bf0ab943f684990fca133130c8794fe587ae1eea7c2c0b502b5398e84c8fe510e5378e2eb85510f76398c7c28de307dd44862d18fe29bc700b46f1511787ba47aa843c8c50bae17dc31d8fe3212e45ac2e690870cb6501a884d35f17c543fe1d083dd0ff24e048f550b7918a1a2490394330d8a177c14490b7242543ce8499000a1db168440741c38d12070a733c2231cce4fa286ec08123ca00fc24650bf8cd604bc8d786ab0b860c6a857c6650d6d3c9e793911ca11304bc18d4be79fbe16fc18d49f197ce27c460050758bee175c87990308f371f144c285c30f35415634184cd20893d1e4628f46a08b231428591bd1d0240c2282c4990a0940d63019244a063142c3604ffba1261f527fcc3a1172d3fce34085cc9fe30d3430586c29fcb155c9524fe38bae493a116d29f0ca6197419d941f0d8e1d4c11684ea9fc3142c2a04fdb8c06481a7e8c5a107713f160bb814f035d3ece173827e9f630d9c02b48bb817222ea5dcc1fb17713e3697c869097f3))) (q (ReplayFast.packedGroup 6 0x185a64ec6650cbe319c64e4ec9864e2722394c5ad0e5113ce1f884f29bb319646ec4c499d921462340c6bf0d012dfe3388b7e92cf25cc19189ba8aeb31244b3441d883a15d25bfc6730cea2dfa97ec2ab251d496692c825a8b8b196c2e252f9892e026a976c68925d70c2437042d9a5320b642da52e587ba2b5a969c50b25a54b7e6028542a5af0c2488352cd8cde1aca965c0ef197d4b267e68bf319554ae651c832313394ad60d5800e906f209441b45c58cc2142c2e29030a563418484e86c09f4b45ac7d24041808201140af435186a218046c652a7946a0c8c0078998a52b2bd404183dd164949be06a8a6ca4d7027404582b48a1b14342a14099904a02624b4c9a7031e064c4b4525da686008292cc88d04b9321e27b8c8684f309e41774f718d162e4404b852486a71a2c1a98f70a4ab0f7458f51dd810202fa4b3c967097625528c3d3f927cd45e60459346a213010c0af50f385860cd4877d01722a205fc8c350db8cd6199a861c66b08ce199a7e4c66b0fc630d27bac5d70bea18ea793c3471e4d3d0e1a483189e4f0d2415d4f098a3e060c2784e418cc2126c2444cfb904a0c62445c2c311152fd687782ba97a3164c2c8842d22f12d9e12d8e4104b92d967e4848896c7132c5fa4b6189523c2252fd1fd08621be24bac1c722a100ee27d803a9147209490b488ba7e20c62202c2c3080a0c62307c50909d61ccc1f383eb24a514961618c530696101641282fe848310c492641bd8c1e183415d40cf81d200ba04cc0cf013106de19f82ba813706f456d8b5501362b840db9265001e000c25182d6836f01c45aa91dd0fea1e9c3f587871ee61fb43a581bd15b6026c29292650cde289c5508ad111162b6421e934b051a090420283d7235e2b5c79681b7064a436a445c2d70946244c56a85ab15ae1c7c27a8cfb217d221e27c871f14bd1496932888717661492443c2d70946149656890f315a50cae8848bd085af06ac3378f750a8e0c942198f43206506f6570852501360d5c5aa8adb00e247743f986d705ae1fac7b987ed0f821eb411780830cde178c3bc8ec7237e508c89c86510c42187c20881bd065602c41fc88a3020514960388b5523ba1fcc36b809b0a4a2d5456d807123ba221c56e4525844649148f185df0c423ddc146832516f60c6c1b780410a49221e3f986d70fda1eb42f2914512ea188243dc07907550b5e5b2888711162d843108f7710f6187c13480b12185083e261820e83331764855409b96aa026c55c8ae120761fac7b9914b0bbe0c9c33a82d7227249d456e924503312d560388ae4947f3c9c38f409b96ca01c45b3866f16aa0c7c51f8b61013647ba5b0c5df0bca178c5b0924516c5482e3a88e5697db1bcc27c850117d90b760d591bb05ba4f1a7bacf7501914776349903b0cea2d9a302c6050c0e0aea8add15b218931f663e9342a3931a0c33584cd1c0a189e7c886f72042189c7ec920aa1170b0c0c183189fe7145444781810525035e19d868b23fa035c37c41ed8bee175ca03872d0cbe196c7f9831881af479c8a8407183da01c406b908b23923d8c93251c986764b9c335822d225a4b048e4928120662b7e7b78135282e2b7a8e4c33b0a224a24363862b06dd422e06b8f5b00e14226059836e9ec73d6c7b150699ffe168a7b1c66b1ec534b683a850b1a593fd62fb863a83db035c0388f5b260d01c65708913211207b403891c906763f7c2ef8683253e13d456a8ad909623fd43d286d72636187a038c0d7211207b4266807120aa3f44a19894386764b9c71285110d060cec3cf82bb035a151c1b780bd128641a4937879e83db42248e4833b12262b6c571925d23ba1a24a0f90350d8613d404185df03da153456c822d15aa2b5c8458ad0a3bb422419d80710b3a477434591fd058605bc0cd9250a3bb273456e8aa106124edc37691dca4a34d4436151c980e2262a8e1c7ab0f6e4ed28bdc7e309113a0674086c0a26f4e1c2f45089957201c48b74f51811a3d426fac17902211f7e047809f035d01c606b866b00e21aac19d92e71bea4224912913728123f7c7e88df304fa50c43ef800ea26f035c0388df521124894966833b25ce19ac3558be124d644dc075915302b604a48fc927ca26f123c85bc15f0086454a844cbe11e430cec0d581a703423c840a78ca51f4e0c6c32f87630d853c86244865d24f937d6038833b01ae19ac3558df528123f7c44784cd1e1e48946f9827d0bba0ad45f3808b025e47da6f9d22506764b9c6f9815b1e2304a48b54f0f834e06847c987632111031634580c49beb01c419d92e701ae19ac3558df50bba3c4478792cd02be03a4075848509023d1c8fc833b25ce4a7c36186670c0616f483e83909e233c3c92892249beb01c406b866b0d563c449669225049637d2788c0711e1f06ac26a4df597220c226f9c33b04aa093c9128151063537c60ee8ada9a4b4cec6924cd386ce32e2667cf470ba90ff61fe8ccf07f60fe46f84ccf9e1e0ffc6f9439d999e0e741fc83ff19a50ff66fa8f2107fa3c427e3c5110c2a1b1a7b8c5110d893bb636292e50d85149e3f88546895b0c24811407180e22ae21cbc2c3069629f41cb91f680e32b8425680710a4e2b425f0d1c9235d149e56c8913032e149c4e644ad80e2035c2668f9121562f8425685dd23860c0a256c4f501ae133482a90ab0bb2) (q (ReplayFast.packedGroup 6 0x23f419188dca6a72bb42628ad0a5230c8c51851c38f222c9458b929508c2138a8adc5110575443e9bd80432821440e8cf9352a17b4b1c1b18316a04f130c87e4f7b80ee42f26aac50700e120c60488067010e024c04a920d106134ce3398f7a9063018c41848d991b234ca582c06700c6021c0498b04906337ac14c8830842f409c10b4ccf884a108c36349c7849640ca4bccccf1b2501b64bc89ff00da271a315c93d0c564a4250fcd55041235ba501c55122b521ce8e191be8fbb088c43987dc9403182c30482ba8f7f1bb41b745b78a9a1e4c3ca876d0f7e46fc88185b684df176c13749f59402281c4fa8e75140528662f083dd1fad282e1a1910e81cb281c50c89fb143e03945055285a24a4a149d35443a56e04440bc90e6993f062c1b28c9f0a5d3f1e04e809f068a3f1a404c101101130468ba86149307260c29f49f1982227c2a20c42b0d810be634582f920a61b12439c65b10e5487690e8542a87f05ec36253f98b9e17442ab83ee87d30fa430485cca7b34dec01f9410929704546844933929624ca952c6b9254a17328e7c00d00e1253e4a7831897a71a3c4af8bd29307301463744fd832e063c4c14105a5b213f4082519382560aea47cc31711f20d527cec54d2541323621885209283250467c4935926a464c49d4c6f9d3e06bc2a34c1d8ab23072627c10f27f930767a38c1d00ce4fe2617c12f08da0fb42784c278142473a30cc08d011e186260ec0551e8e171c2dd809318dd096e9ec825a982330446278399073e30ba608c39b073e30425eecc2717b92e7e60e8b6b064e2e7a496c969125931be2ab93f91f3a1862564c5c306391d563aa8c8d159213dc6374be389ee30725ebcbd717c550be2ce8d849aaf355c6ac542b8a8e150405e90910846114a8f6d091089d42ee26d8db2801b00346df48eb83e223aa20cc41908223692726cce3041233925fecdbf1b3e0f3c6dc4a17942e10e421f89fc942f285c21d89f697bb301c5ee843d17f925068f68d128e2f17d43dd8e4d0e2d24e67db90ba92672504499843d1271333e68982d31ab925ae98b8cce929f209417a494b929e25ac21d894aa83309ec15a494f887210fc4a754159b36335c1ff8db4a7f735541e58d52999f114c212901b012a333a6abcd57079e354a5b4cb6916dd4fe62e785d100d23d1a9fbd03d22ce0dba41ecd59107a352a9fac1ad1fb94ba61d384e69c930e9c2cb48a7914e355a6cbc08d013a06c25ffc24725d12fb68528f9d28591bce5f686f31c922ffa2d6cd631b4216b46cb53f18846150283bc0bd20ed05b60b68dc4a7bb178c49b53dba0fa461446453cfa56e1d4436253cd8f3a1df261cc43918712e965d28624a73f09f430a4dd189f637427ddc39f273e324a74ccd371f7634ca092c1251d314f0e942869292bf132c259895ea7670d2c60f52f98d1640c280fd161033e30d25d5c66f12512e865d083a11755400e5528aab077e2a8a23dc7ad0efe1574325847a9ff310f4a0784790eae189496c826b02d2400a254c4a921f9380e25f90fc8cff153c2f5867e85f70e6c7fc426f9c060ab417d82ba842b437c32890cd04de08523bbc5e323a51c762a6871c89d313a40c1901e87bf020c1ef8777121d0f7e1ef877709962a823bbd2f90eee4c469388910a5f30f7c2658bee929325242598932982f0c844ca477787be1a3c1838777182e4f32729c9170976247260bc675123e1a4c3f6879109463b1c1c9848f090e44c495e891908d2246c1fa89151cea0f742498e528eef0f7c60b84c30eed305e1ef866b09964be21efc083182e0f7c54fd311153d305e1ef93b30d2e1fb460b809aa7670f7c7ad8aad0d2e1fb4552909315454e960c88a54a703063c4d45271863e23f2541c291150546de21f8ad294a30a545284b8795ea20d404d4869a72224421efc3df0d1e0c2c2d38d84909b0c844b9449f8dda081495d8b8687bf46dc45a91b7109a4e949388b010cea1a443f587871622176c434891f08ba040424f84f500421f1458f85ab26b22cfc59586ab0cb2194c53e83dea36f21348db86750d224e043f653a59eb646029c8c32111b946de33a93910d221fb43d691ff236e50aa9c8cf5b0005213633a86910fda1eb4562884d15754e1e4e581dd14494e1621f8a68a7071784a0753818f5a45bc41a92428b17043c8af92b70b154b4e93d906c97d301c45f44f2f80ee0aea467c11122be4af44674c218222457c95e808b02f23cba60bc7ad155a20d455149b7929a305c9ac8c20935326a40cb89b6a4df0e24243508b8692422a1dfc4bb077d3b6e0558eda9ba319dc6e84e9b8cbe4b4a5dcc48324dd15562aa8bb887070e0c74d4c0380e2300a8f3c31323cd45a69739168a6fb0f5ca0c5189a5ce46223cfc09d0f3d08d61468234a6f717649ed533589664f72367c0610d9d312e9738c4aa36f20d48db8ae6a303000c9c74899864222644ca4f41a302020a323d1b70c8e362a495c4cb125516be32e85ae9e730e6c6064ef99e723be430e8f40a5a7199496992c4928f0e7c4a34fcb8c1a3f2a874c6670fce120c8744b69873e2da2495c4b312552846090812f266a28429b9c33b24a124160d5890519554d7e19b9032a3d3177c8f4535b825e44d29a3c10f257a11ac24450458d12411299dc33b283d4cbe55584bb154942ee85d836e8bd303442f4530f884a) (ReplayFast.packedGroup 6 0x47bc2f28af085830134146822320761fcc36b866f0d1e0c2416091e323de167c2f28a331e2d0b0658390271249082e2ed90ab12460aac2ed903b0fe6082c02680832396177c136863f08960cd480b821b119a439a105c923055640ec3f687ad0d1e09fc0a6808323fe514c75c414d8556013209dc11f02762bbc0a6866b20761fac7b987ed0f82448c0419151092e084c59d85b505b249520a6caef20761fcc3af8b01029a2cac2ba8adb07322a320a6c14d15de2c0481d87f30dae1fb43bf874b0356082c59d8e1301061764891865515b60e645b1420b83562bbc58089d90556439c44a83a715b62d8417482e7123e0e64422894b08f9053681d87ed0f821c244cb8b010cde454410982230106053459d8dd50c96083c48f414da02e048419a886f21ce01ac0c58859029904ee09d811e829306ac3478c7a827740ec3f986d70cde1a3c09d8b3b28b2020c0268223051a478c8f785e5166d04ee4ec82ab124609fca29411f823e0524494813b0f621fcc57284cb193104ee4f18af9147a21d4572411f829204ec16082d10cd640ec3f987250fda1eb408f89cf03ba4704041912d15ea0a54108411f8cd640ec3f687ad0cde082c47a868f139a315c1cd91fb106a132c4ed854901061a3489689df0b4e10ec7c691e9023d082e168866b20761fb43d6866f03ba470437888751efa020c2a4912d0d1e2b7457085a70d1a0a54996903704150b5e62b837885a328a4335903b0fe61d7c3f687ad11fa289c265839b106a020c1ea912d087628e2160c13b029211ec81d87ed0f5a19bc4a882d10582273c22189d0858340ec3f687910f5a19bc0ee91d71efa192c16b83a115da0b0c4b182c115d50b5e57f901712c604848d18afc85a3254481d87ed05a20b5a519caf107422c0a23dc96720761fb423d852b8f5a51a223dc66f145243f4515414982922cfa03fd1e50a564d149d6807f222a4b7a0a4c13b1dee40ec1618963163e030c588413b88f604eca308567146605244f1903b0fda1fcc3fa87ad0e961d7c3d389cf13ae0de44e64149827611ec519866b029233c45248b3514d61fcc4408af90dae111c4bf8083225a2d42524ca4914e619d434987ed22ae0e6c5334149827611ec519866b0cde0524223808314c62bb49a9936d225a2bd2531ca3320761fb43d687f30dae21d456c897f24ca3d8c5704149829228a21bcc4c5238a10e41cd883509f213ec200837907a1052609d847b1466298c34781491ec60c242d3844f14ca3ca20a4ca6320761fd43d387ed0e961eb4a2284c924ca10e45cc839b0aca05242044a63a0761fb43d693bd0aca0e6c5304a3393b22cfc577903b0fe61b5c5198ef7165625fc7b18b3a946740ec3fa87a7151e3bdc519946314c528ce27a84f90e3e2a1a23dc13b08f627644e789d7077e274223dc13b08f62cfc4c2cb0b15f20efc59a447b8276518481d87ed08f62544168c1dd05a125fe14a8bea92a340ec53b87ec8887110c1d093bd0ac911ee23d857514662bbc0078b2b16024dbc59d87bb0bae0f5c4c2904a88f751ac519413b827611ec4f1868f061225fc4b3447b93c60b5e81d87ed0f5a1dfc4b389d913a2273c84993ed07424f4c251847b01060b5c4a89466827704ec5f48a3d1102251434887ed15f21eb443a8b5497d304ec59f4a6b91021a4a2b8c3a107362fa2168c7ad05a2159209dc13b0d1e15c4184897f85ba441c81184a312fd15c62b8866f0d1e3bdc0ee844701060c2475d868f0cd644b42d345718d1e15c423b8309220e408c4bfc325239a13d485587330c6e41da2b8d03b0fda28cc3f9875f12fe19ac3d68a6b094649941cd88350ae20f54896843b257129ae347830908ee360209dd03b0fda1eb4535813b23ae0b4616893a315cd0b4643a942682770b440d5903b0fda1dfc3378aef16022b6c25f83990276410c58f4a6ba0761fb453b8a6a94ff0e842b24a77945629dc52d84bf23e929dea1e8a2694d740ec3f6877f14ee29ac531934114fd0b4681d87ed0f5a19bca358a3305a2416440690fd898643f2a35d03b0fda1eb477b9469a3ae0c8c40683a113190b4602c82d10ac9519e89689dea8cb44b40415463898a4712224c26b08913446184836a930b04bc4c286ab09ea196468854618d1e0c2434785a31b09517e973836d034a24f29f8c205050a0daa9ccd08d064601620a4c14900b148a625f9228a4730d2c44543db8d160f6a85cc6c12172150a80ad3f10a8d2d8e8e993990bbe48e24b2c34b1b1a4054928494592ca12dc259894492cb2d8c4b2470b8d160d2c3858b90a167177c859545d943e351a986c335202e0dbc0d28ef1196312245b288aa9443297c3459017025226d43704a159962020a509c4d3278d25c64b8905305e9252654e908d052a259a428c94909962142504c3410df2297c1a98fa5140127f61a0868b0d9127ee50a843d13f5117e5048a2113fa284c22f930ca6db4c6c9b6545b960e4a54592845f09c532c65838e13161504ee91580e1196204ec1cc8ad49273112c49c54598d1e178c8cdc3092335515e517832313251b565598aaf0daa020aa2acb31250a2cb29c1c9cf13be020c9c189daa8a70c245be5451898a2aaa4bfd05912fd513e19d81eca89b10ec98d8ad8a8970c246c253f5834a4fd2a24c33b06de3e84a23d28920d94a46948899489875114261880ca88b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ec0d5868f06f20b4423e84d7068a50cc22842d1a37617f434082d089af46ec23e834503560b4428784518612202a168d1bb03561ccc226893883db421c7f185f70bae0a9c157863b20360d14361872d0cbe3da47d340af807607b422880af05a212be52f91fd0df21a2c1a093c51a7a454416190172116086c410916b28924d4413086a90887162420242d1807602bc8fe86f914be0d0416881ec874b31fc647940f18550b461a98d3d22a23e943b140af88a207b401d8443015e277c4eb89c9139e10f433a833b26961a4c2ba828d0fe61fd41b786d70f4e062c9c183a5281d02be228803b03da0cec2ba844309ae020c05782d115562a8c984843d0d263b1c9a587ed0fe61fd414687c10dae1e9c1b78c29281e062c55783a58d120e92168c68f0cea4a1476382d125da2bc2168d1250fea1e9c3f986d70fda1f04942854d067633242ef86c30d8e1a2427a945505a22c4a057cb311566267433a86930fda1fd43c887a7162e12bc0578b2524ee2ebc49242c18582400c19d8675224a4a1476387ed14661f043448a0b26761b0c21885df23de4ed4146821306de511c12c42c185822bd226bcb3b16562ab4577843d0cea44949a587f30fea0a3436b87a7281e0cec9db85df06de2c442578c9e8887135c22881ed00761a3c19d8443045a15d4146852b0bbe4c2404191ef0a9a2c5c592929508c216c490884e289af00ec0f6845109ad16d6363850f0a2245ac68845758446066c3a9452b86764b9c8cc93770d8e3f1c287916a89af1a3c59d8aad15de19d489287ed0f220cec221822d051a2c4458f91ef08c2177c271919907ba020a228c03b03da248c228886e89871a3c2d144bba35212ec9fa8c7a897746a415585db1e164674136844b1f6e41a2228c33b0436439c944906d0bfe333c78541ed80763bdc0f6845123fa1be43459151202e479c33585b5097623d44e7909913a112ee29584c32001114601d81ed0682307c37c8e610c0612ea0f6c03b08a207b44b384d725720c8c14a898d130e15d44ca44d78676288c51c8a31145219d4892843d0fe61fd49a586d70f4e0a34a0793b706de177c37a8c9e83db114477b803b12ce0cec0f6868f01064b040908fff16fe183c26b8447146228b45da8a2e8c1f111c2daca3114520efc515447d8d8e143c288893d1a211146347803b0676114423e81c30b3e512a2bac43d1ead135e335833b25ce04c43158d1089770d0416190ef1cc111f619d822d2582110c93581350052005401592c71895114619d8fff25ce39842219281013e0c24a2f444386124eda1bcc5f7212e0cec39693770a1e144449e9120867f0cdc098831a85b332246348bb518f10b462578756841717640269411195a018c03c8105066e397c3318f47025a443208fd1bb0c1e464a081c22326f6443c9ec8015003244545a68663243e443201dc03b167e2be4081811f010504ee8558335138e454208fcb5516360e6c99a41038076047c34793c5009a088c4408309051a0aac5a891ef1b0a177c9dc859e807704ec08f822f20761fb43f987ad0f821b5c01d81030416020c8ff91bf007a0b6423982d115da2bd43bc85e309f23ed43a7865085a340ec3f687ad23fe1f042a687f30dae0b4216cd03b0fda1eb48df87eb1ee61fcc36b87c10cde135c4e7885315da2bd40ed92bf0ef2508c2f1913926d605d48c8861e8417040c01d811f0276066416c41058446399c18d919908563c42081c03b023e04ec081903b0fda1eb40d58105041619ac8918083106a384c5704105823e04ec08181ab00762bd470981050105082e0d5903b0fda1eb4082808327a62852082d1230d1e169c653403b823e04ec0818105026e0d5c7ad820b15ce2bb401d8ae88417047c09d81031eb6041481d87f50f4e1fcc3af87ed0e961eb4337814d077e0b5c569414d95fe409c48e414986120dc2082c92305560524819832505020cfc064826f09ea112c3994103a0761fac7b987f30dae1fb43e087ad0cde08bc1058105029a020c8df8f5b06f2273c4298aed15ea076c3bc942326d64afc08143798f5a020c8ff854d0f820b4641a847b15c10536082820b029a0b449e2837885a340ec3f986d70cde2bd40268223051a0b421bcd03b0fd63dcc3f986d7009a443c9ec828d222a0de45f58ab3164a3cb491383250bbe46621bcc04d051a088c81d87f30dae19bc59891ef23c60de2082c20b20761fd43d387f30dae1fb43e087ad045e110c23e8083237e041404185db055621bc8e585df0c7e02dc22883351f42439a23ed3c50887082c81d87f50f4e1fcc36b87ed0f821eb4117868f0886020c8ff91bf08fa041626b89cf10a62b9c5768af503b612ec082877928464dac081c4ff053a040a26bd3d305824ccc57f447d8556248c13f800b1d72135c41e4443829a0b6681d87f30dae19bc0268223051a0b64026828d044640ec3f986d70cde0b048f791e317d60de62f28b2c85832cc41df8b06841740ec3f687c104160b0433591230106110c1bc447b8bc63322221c66b2246020c19a91510d56084c1259423219a0dbc1eb9295261a14e487b4379a0761fb43d69459170d0b06105903b0fda1f043d682c122a24f14109808328460de2160c20b20761fb43d682c1010651641bccaf527a62c1a160c20b20761fcc36b866f009a088c887828d05820b6657a82d1a3c6) (ReplayFast.packedGroup 6 0x4e2250ac27b1fbd28461e68d709413287c75749f985362a0a4fac117198127ce22c92bb1fbd271e34386a480a7014c6bd49c39bae38a24d7d07d230a1b024cec99d087210ec549499da70a29ba4cbc425119123ee1638fc285ef197417b46e988621ba247bc8f705222a5a47bc9c3052e286a479c8fb11e60a5c47b4995982223224c2cc47178e3f7a4b5d19f188e0c5a4b4d40106d91d96754876492cb05dc0da4955a0fa44ac1e1838909d5254634383b0929b19e46c892791941063e0c789ae929718d42cf44e18a021382385cc910e15251e0ee8a2692870e6c5b143d387a6324a49dc29b052228e249cc9d503ba28ba17ac6870cd2461c17a4935a75e23f245bcea90df90be601482c505f1156e5fc855b0219146652f851923f9204e0758f1909191d5628b8755089e204c98584d51ea90bde330866505ed22ce1cf8ae6912b27cc452437387360dcc62b40e588ce0392448c3ab091522061d3850690bf11742538d8a90a70b0c4068964897312e433b83bb09f63a9a422c4391f5d20de2b88c5490272f746458c39180d2036161834b21c5202e05e82bb08960ad23ccc68b24711de6161901e8deb36b404144ad843e4caa128c39f07362e72123c06716910906096831c844f0f047c1842d0e65072e6f7944082df0cec53e816f253e09043614105820a2dea0a6c68f1121047e107868f007619f408f814d067634441238d950ea60c6c32f8183025e49f20a6c67d0076083c34782512156094c256411f8076076433e88811efa153404181990076076408f88810d261fb43d685651efa153404192830396128c33e820f146605342ec861103563f3402081e9038e089c42f896a8c0b00b467641cb8076047c0e5868f0612181457a8aed089e169c98d8f288c0b076437a809a84a31a3c107803b0cfa06ac1848b8f04a2408a0e5c03b041e06ac02081e9038e072c01691bb03b219f4440869325064ca43f680830f5a1764891819902ca15942e9885f0cae28cc215860502560fba0a6d32f1ca619d40a6474f9f462e3a044d04d01120562298ca3f025e30bc8d780eb21d62b2225dc1830a61047e107868f023e19f415584bb251d047e08f86818cd6088624b867c823f047c01d81d904421d3c4c24655a37e020a110c68f0cfa0aac256820e823f083c33e85db05561a3c01d811f0e1208842d18ba88443176c111885e823f184473982ab0356125c02086570caa07a409e899b005a059411080770bf62f9408f83ee8cfb079401d464b844623e22f9c7990be5083e33e8aa30cea263408181d91efa192c2a680830d022b9c10789148d0326340cc90588cfb19f434046f5873615943d887f30d261a5c33a94508d03040c0ec928326123df4349854d0fda020c3d6856507421a045198b0b206a203233ec10303b21bd481d87ed0f5a19f42b246f58206076437a874f8cde3d0237ac66f0206076481d92831efa1fb43f987eb0f5a1b5c7b9856507421bd2396c5d721551c262fa924503c91bd608186810a92203458185d9280a43941118b070bbe381c3108325051a2dec84492588d0306640f241d78592075a081c10311661a0236ac01916991a0601d8ac5020700ec921868106422644081916e8d0300ec55f8103117912a633984a8820700ec2dc839b266a48a44568103115d19f61cd88bc8c77154461a462b864a4662313d423231a4cca307c4f51fb5053657984c9029917fe2a588128b6b25344aa8399127515664a3893483870cec0e1455796ca3d3424341d78ab2075a1f4c55707d116c60328bf48a5710c478744e3a812250a26bc6690c4d11f62148c7c88bf17d46f14451810e3e9220ec27508390de61ab896881af035c80b43438d161492194c27b1f610b468dd913a81f719e407d42c1826e2a52072d23127dd02be89b911c807700ec07282c1015e0b4416c82a90d1e288216cc6f90c063dc2168c03b01ca1be4160827d14be0b44057868f0b3e4e7c16c85d9065249240d0906d00ce097a194c5d9215646c450484d1001636fa16cc03b01ca0b0416883410d16468436483410d160b0c80b9103106d0b0601d80e5068202bc8fe86f906de495c0d082a38ec62e42072c03b067600ec34783291a220aa407292e705461a241848fca854700ec34780af05a20ca468882a30686039416092d70bbe0a3430a9351086219b4652875323de0484109824b05b242ac9bf945a85830b04a0f860d0a2a22dc92642c18c2a4d44215843121e9039601d80af06521a3c68882a308a21b1c27a86c30d1219b432f834305a20c5c7d38213049642ac34987ed0f220b0422f80e513ea39dc50889f8858300ec361866d05a21a3c057832906f2344432f8317049642ac34987f30dae1fb415184510d120d0c14680830daa470c160945517d62bba228c6c30cba1b1c28a85131e2a49321bcd1bb0b690d0e194820b015d0ca6168803b06520d0c19d868f1a22468496a939f0d120c243644343807602bc19482d106761a3c3058d11056a069c448432986860b4401d80af0d1e0cec68886c724d64b541948518868700ec19d803b015e436436142d1807602bc1688a5f0df2508433e91fc85a300ec057868f05a2176c15591a9195a34441a283431fba427c8ce86890b450b4616880af001e0b44a27803a85a300ec05791bb05a20d0437c8a5f06a643c2168c03b015e)) (q (ReplayFast.packedGroup 6 0x254c41e48978d0a134a437c30912d11de63bc88ee86f30de44964619894e225a1fbd0c90ec63b820cdc5d904464664733819b07ee10ac30c8f8724b11cc61098872827b06ac43780410279146e28d93c9089e40741d3856f0e6244ba3a7c74f03c921e6974807087cb160414383e490db262c8bb8ad28f97282441e47c989f648bc51b47bb878600ac0878d0e8dcf2b1c4908197165917be00b93388bdb229c6ac45cd9726047c5c645cb89b2145a294c17f001d109e81784310a850cc675e8ef5047e37da0bfc7c922a217342e485cb278a05fc0f285d70c3608a411582c31cf6405c19a93f30b520d5c16681290dce102c4cd84270852107c01d87330eaa1eec2f683311dae3b4c2948e8a8bdb3a147618ec10a5314a4599433184ea17b43e58741065a0cc40b38e868bdb09d42f785ed0d5e159c765896b0ada3a8a3ddd197196a1aaa373cfc10bf3069c15d45cd82fe0b0c73d9017066a1f2409485cd0bf2420c49e92568b9b454411582c302fe1eec4b583350dce175c2e6865b02b905fe0bf93c50cf91d5647289e082ff05fc9e293f303ca167c4f088e51a9d1b9e19a82c3129d05fe9e2867d02fd1aa607587e282ff0cd480b93c50dde1b9c45d85510d1a454411582c31cf64fcc3aa817f026a505c7b782ff002a00ac3338fc90d522c548628581195d1d5619a93c511764e6c8a882290eaa40cc0d582b5017a4b7a3aad39b27e622ec3aa46e791764e6c8a88229278a405c19a93f30b8621e446882b50d560dbc335886d1bde079401d86e720664c844f088e515ee2c2459393a1167923969a78a3a91a345442e188bb011e022c8a89017066a1aac33588d1026a00ac1f748d1811e495c0d38249286e057a373c1e50cd62c5465488d1277e1b9a45dc9630f934f149f9874d83ca040c1be46f38532259a377d26b19851b9e50e934f15311b2e0c490c88be3087c00745b78bbe3dda2c7c6a50d0a1682270c1ab0cd23f349e3942b08464c5c832836f066e04bc05b815a89230c044fe416b83b200ea0aec2c32206101209fc213229d04262a887bb1f36377a048c5d9277209fc501408791ee27b2024cd4b1a920f346a340338122166c0ae8049036649ec3ef8a3f20e61334247865d0d4a159c235846708e631bc4c184df0d5a01c4829882106060b340438491006636d4686811719e500ce9c580a509c201742c78d731a1e33d46d380c702d604fc207905702120ed401987c90dca17c41348dc12022363a019c033027e017436f86cb20e23b6c0dc8d4b249e36c22c7c3cd19de045c6854491997e27d466b4087892213840438cd7079a3342270cd21079a3472043c4e1079a343c0438cf489c333bc0438d0a892336946da8d1f19aa34346798495027e2392043c6e70dde403a024c09102ba166c2338049091e133434f902526ea3e4c2cb80710de6360a024c0910b36021c33280490eea22ec4148316809311a402483aa82bb11a4332865d0cd6458c1e0842d09be4092024c09108fe01241c9859b08d2119c330865d08b619ac2c78b4d04b205741098313024220943528303092216047ef80830e9a16dc5888b3f15de138458f45b787c2178c59485b715f11d3657a8b25167616de1ee85b71ef1163e2cd93070ace163c5468bc11f222fe43a689a724e227a46b98cd7006a35642c082e71fbd1d369838d3f1a961d344f488f48e9b242c3c789f88b1f163c3a649ed979a27b414a8a568f1f12d46a5474da71e4bdc93f92f302ba4e1c09085650f561e3c69f829513f21d34529458fa5ee49c49799305053612d46b940918cba1a8432e8e05204a021c23486650cc219ac23f8ff7285a163c37b82870cba381481286650cd650b40d986a302ba05dc4668f63211e141c0388f230b7e0c5c17388f8810f024404390a9035d2bcea19835318120aea572c3030d0e0c324d4cda70926342a446c0b3111907d614382ef0b1216041718dd883e7099c10481f2806b06ec01a820903e9269e9c38ac486f3269c1bc819117851de64d4819127022f1238bc59b0e2d1a067ad86810e5a2b24335868f03ca00ec186823b0e923b3c251927f091e19bc930468181d203ac3968ac90cd61a0424187788d031cb4564868f15ca1a0424384690cca03ac335830d05ee07ec73d8a8a95cb19ac3968ac901d603a424087799a7a1de224dc49b09192b2608f83de928f251c4e644db9afa360c26d8d18952f506c8244105867604142ba4a95a21a198c9f44a8f8736474c8ef8564905b129427d845d1059287e80e91648d9f15fc8c24127824e1b3a497cc3116de0c9c5d1490b925e242c47f4a0994122a3c1048a1f092a3402547cd47092a33fa546c17b02fa223a53bc09d14ed1c0666f8a8d0e02046c67e4a8d96963382485c29b0522242a543d35b0a4124be14a8291125d2a0e85292b09413282424a8d0294fb26944ae4a7781160ae2528cf35107928364478fdf0a222802448c10f26c60054015889093d312d476c89f9137e27a414b8a0c93f327e45288bba94e750b42734a63856639e405e8a6294df28241e58d6c8eeb02843ba4a6b8c62491a475d0250fc1237e47588de91b320f446c4a659b1e33ac08b8d068ae301c4601857117bd25960af896502b906d60da809d147d298e0509158949309fc3768258947f02e415c46fb8df6122a510c08d2129286e5fe84e70d36) (q (ReplayFast.packedGroup 6 0x19e448a86691226315c3d5879d0bfe3284a32892483b7247c09180cd1251048e4398122819b033448a413f824e249c4398123024e249c341891d0eee192448e861b094621a409f89151266244c48c81db0eae13d427b871f1235076e1cd8462827f128c48e8127124e245c8998914824f1a3c093813f024e1a3c564849d1242020c2a681db124a058422341db824e2b240ed83d1024e020c2a6866f20763b1c3f687f30f821b5c23d891487a319fc4944127824e24a440a880d07a1049e384868f024d2056347811f11ba24520edc68f010604fc2a681db088f24a40b588c083b71a3c24e8921027e020c40a83530682297c579891908a223d4339844711f9049e09381da93f327e449048dd924e237448b84a9123123763358911027e448c938412393f2248448a89111226048c266839b12222f047e9892511ea10ec14d938d126a40d446e49f9922624541cd89110012249c93886691222244c48a8c570f5a1f544fc8497124927e621d89f90c4921ce439891491bb020c2a689151ba6177c95089128eef148c3bb80831222203493847778b5219fe041854d069619fc9f98fdf111e24442ef84f527220d2c161808324620c6448d812121aa245233fc927093a248433f85df06963ffc492891d01062e4410993b50f821f54a078914827f249c564813f12521c3618687988cff2b241a59376827f249c488849d1242020c2a68ac90cde40ec34687ed0fd61f047b9813f0bc62494489839f122e1a049c8449d924e127493687f30dae1fb43e080830ce21a34988867f1852245233fc925122a0e847ad8916893b249c041854d159249b43f687c10cfe24a437c85df093919fe493926d0fda1f04041854d159217ac24ed28d0b65076e493866f11fa076c49383d1a4e21c2448841279222245409383d11241049e11193b90bbe049a1e8c92725a2244a066c3d1019a24921e8c91311ea1c3448f40cd923e244c33f83d1124e1a142cd8fd3019a128c21984391eea24740418e050a9a245c916891887a3247c1cd866f287a1a3448b94050d020ece0f28102819b247c489839b102a033449386690d0a1a8c18182c307663cf480e856f093a0f4476843b3819a249c34286a306063f4c334891f07662e041e8c49712690ece2518911123e244c1cd8e45064240ac46e8f63122e0e9c8498e930eb60d7c1ad83d11df63cc41d9863105ce164a33fc91f169a4fcc38b867f27be24d2386c39b08761f44041877703b224d4a08822300d61c348f1477788760e6c547938d0bbe0a5492288fc8cff247c4398929169a4fcc48788f5010646fc3d587ad0f3a1f5433f8921170e24943bb8912970f247c04191bf0f661e9c5c0891d1fa6128c48992ef23892e062cd86851c0a244c48b8fbb12312d36493811f007619bc0bf81d91e8121ce48f8b4d124e047c01d8b910df205fc0ec82130bbe21cc0414b4d91ea247c9f98b4d121d2d862ec8082969b2d341cd8912969b0cec7ef85df01f224842fe9431124a244c7ce808281f303e48a088a4969739d40414b499bea4adc1b742e585ca043a58dd24b07bd2b1e19c836e95331cdc4e44a57a77e2cfa49ac935123d294e02c93bd0326269a51cc337062d28763aa8eba85e70bcc9f34a09825e178ca11865104260f5c857831c940706b40d28a0b28660aea4fed2450105239658a92ca90ef038c5524823954e2adc2808aa89023056ca0e87e5816e23923cdc189287112fe59d8ae107462c1c25f86970fda424c57a43a396761e6c08f83a316622bd449284c90d2e1fb43f987f50f5a1d2c3af87a715c2518c16b84f523fa2d423cdcaf507462cc4565892509921a5c3fa87a717362b82346cec701050e8e1d18ae1099624921d1c3a3164a119c59d868d15662b2408f820f15963dac3f58f730f362d4441184f521f51a3659d86970fda1eb41d18b2515ea1f942a4854b16861a3416190c28fcb47ec57043a389b20e8c5a88b3b1fd21f9416180c3162d1f965a88ab31592047c56592f31aca176411185df27f2309c8cc43a38fca235c3f28b3b02060764107869707461fb404187ad273645145a147e5970221dc3f28b3b023e1a2c1a98a5f06823ea401d924d03c91f9634a87ed16761f04565866b063e28e4891808315921d1e2a680c48e1305fc08f46d3807e03440a980ec877b07c46a841db8106111c47a4127924e3ddc3f2832523aa243a091c919123e244c48b8c930f061ec49008083148649c2066c70907be020c4fe891f0d1e0c3475d89350a9a20542ed8747125240ec3f687c10fd63dcc09f85df0cde3b1c47a81db1022280c19280c909ea048c79283bd062639f49be812708b603343694a038d1a222a09fd2cd0b660c9409f49fd8e12020c40a81d9123e07942a685db11821d1c49447098e121a3c186891f1d76501449a49f9853623d22b9c671278615ca12ec07904b927d68ec8d8693db457c3a8936309d927a6993810d01b6122a4cdc99b03ca169c1868eba93374bcc4d3899b05364bda4cdc2b30b4e0c34779498393a60774516496ba0d6259e285903105121b12453c299114e2df24b0c2050d12319a4adcc3518cd253e1b8941906d924b604e8f0c91ef14ec5ea48ef88421aac472d1590fe1234678485168fef011c3fb482b88620aea1ffc96112b500de1ff8036888b0ffc222882a917704bc78348a78d3e) (ReplayFast.packedGroup 6 0x4a92271c1ab0a5508b611684e289af135c1dc45f585c6440a228c55118390ad60458450844b05fc879413b8356258c19a9151202e05fc09d9033258e08940948f7110164b7c15a45c584461964771864a8b4b184409a419d833a0ccc59985a502d70ccc0b5819c8a9f153c8dc416b82d62caa2d8c5691ece248a299c36508b2349c6ac811b023233948268d0086670ccc2fa8b308667171419980831486067459985330b4b047c59545338666020c0ce93c50b89142e36b87710f6247ec1cd854916c50cce0ce83330a162cac199819d0d1e05aa285d3f316650cce5958aab0c36067408f8b33161e2bb41998b350d0603f49e7810115b2513422784b51cde39ac34f8d7e86672bb42a685e30b4906764eb8b2b033a020c2ff8b3106662cd42f18ac3053614cc3108aab0fa63dcc9ab433393ae0ccc2ff8b3115da2b0c14d944d0a150cce2ff8b3115da2b0c59985b113ae1fcc14d86d7289a18920cecaed0c8e2bfc59583a1033a2cb42a885c50bfe2cc456190e527d2177c1eb89d70536188419987d503b21d2c3d794108c8f06642e245ff8b8a0674596940501062b642fa8b330bfe2bfc0058647165517fe59585f5166606745968ac30d02305a2fad3df0b8906765768ad916562c3c2a591fb0f661d841cd83bb033a03f2201c54b08760e6c62b92a10f661eb42ef85e10ee61f5404186250bb2088c14685d116f60f5c03584028bd31a0c42945c58bd22ccc59585c5165a28c44eb86f10f6a1c9c9de900b041a07c49f98aaa8b8b402c2f48b330b8a28c44eb85ff06021c5c5988ad9052a17d22ffd3bd03ca35022fac9d714622cac9de82110e421eb443a8aec8bd34a44595900b0a52047a2e2c00f252116c696d869682d72ccc2d88b3520761fb43d6816a8b632bb443283410df247f42e2803b01fa07640f29283165a17a484c82530b6117a692b836f02fa06f22e2c6f90bbe040c0ec9283165a4e6c8a88731010505ae5768b3315b20e6c0b585648b6342ac57f453395da16c42ef85e3166a374c5768b330a9a2b6497a853323f516c62a685a5a5422b62286c34b05864abc85a8c528a172b0c60b900b15da14349258c53101a0d2c9188b911b1a13d40908083163a084c285450da016275c341861b155618943ea87d70f5a1c8c3d4850d165a3d849d381d9010650440268ff117f51436576900b206a020c59586ad0a9a47ec5aa450b8bbe3dfa282d355080912764a082e91b25118e48588f2883f1dd498c42ef9ad61a7c6ba42799d4a3aec95d82791dd60bba183c1f103d735440e5c6ed27e105ce95e8dba82671794893412ba25e13342f440218a1600847ed822d163605cc095822d209d04ae9d98021045a142c65d9055237a50cc0958689283e07ac74d8669285a0c0c724807082570084095904520aa19a434485c517f204cc34f817301de05ee76a80fc82e70084a19850b1fb62172099c307101d04ae0108a8d0a1a142c9049316804346f428580211eda04cc095817b0d06223c8ba81cb0c5218c4226909f030205ca0e5c1cb060f08b49d98302839743b40bdd3b3025600847b6817b0c5a16920bdc22d060e3612095c50b0d8e4be411690310cba4b14189865b119204ac18384eb225611646628b4507be3d740bd412b8a1640c432e84eb119200847b6813302563f842ce84d320ea205a099c50b083e10945c2412b825604ca0bdd149133504ae86c80211eda142c4b39031084a05ec27592c5025616c485c85bd0d561bdc2ce8ca682f704bc32b80211eda40c421289670a1613bc0b990b90b7a1aaa0b9d07510a900868de850b004205cc0d4814f258a13bc32e8967039625aa0b9c02102674ecc099822d060e03bc696942e8267415407740218a16492c8de850b026600843348e2520aa30f49ed853d00e23ef44404021826600840b9817b045a04cc83a83df237a142c7df83071a5a2c546744021a0ea142c010903082e704cc83a850b0d8a008632e802109d504ce099850b111e08b4183942e8267118c285817b093a023404780a5035202ec0598133022605cc82a93db00e20e9c2d0850682e708b4285852309b20c1c28290310cba196c27592c522560c4c9c585f521ca0f7c40b81728beb08b44cd417391ca2c5402d8e2f1c4e38a46fe8e311c5a38cc20981728a0b08b430a8b7b133505ce13281730a0912760bd822d237a142c24e918b08561f140d7449d82f6118c116850b2062197432d84eb258a0c4c24e80a1097217d47ae82590c0a0fc22fac50b045a23244cd449da0621974962822d237a127415d4463845a46f423187751051118e05c850b0d8a1b1c32e827d09d610ac23144b982a24b4a24ec12f0fbd118e8de850b119a462c94392c4888f2c9c58c8b4b15ed0b7e7038f7c83b71fb43d6816b237d04fe21682de824f3e441b2888e8247123c964800e81fb033448f80fd027e249207ec0cd123e049c49381db10e6048c07e844708c5076e48f80cd024e249c439813f124a166c4fc41098bea0422066c0cd123a247c09381db124d03364898929019a247a231c49d08c624a224ec66910e62444902939088c7118c48b8919123a244c267849d124e049c48f449d9fa6248425c839f123d118e48f89250d5a4bbc48b891d1a36244a223c9111ec64e421e8c91d019b2454066892106e624620edc1db1242247c09189291232)))) (q (q (ReplayFast.packedGroup 6 0x4044e442439fba3f7a08bc11713a5048e13f8744822f045c56a8fd30246028c7f580fd16222c5c12192bd1d5203bc3e782cf057e260c5168d25052a0da469f42bfa2622c34521808315d20fd415f42cf82463d7c121c58f15aa0b3c57d824319e90b3e2c78117014603f47e98b1716223fac5538891091e0e4c3808cdd06ca0da45328ce709120b5416782950dee116c38e8b611459163e7f580a301c203f4091899101c62bec448858f08ae287c247458f814603f4091899101c62bec08b86850d423fac2bd827f0b1e4d8c06c90da8b1f038405180fd1322038c57d911d0e020d9418b831b244640e2299cd590232340222bc70106d2163a0e7c10f039e2d2209cc53b08ad004665f81e50a6638647108e1f0272386c70e801111bd14ce02c873703e2376a1bdc90f10ee261a0e7c01527ad046e89481e4822f03f45898feb06f62a9c0f880a31fd614cc0e78d590236045c6938df51a010dee58980a31fd62a9c0f8853306f633940e7cf67039e0c5a1bdcad51fd62c4c55381f102463aa41e1837b145a1b6c588437b9d524f7c88285a10019048e091837b1fa62c4a2c7c8151079138638080fc87ff260c588437b8cd20dec0d593c71f9a405437b83bda85620441b7833b0f350dee2278ad501fa06742638db5087e10e460d41238ace048c56a85a107720dcc22791bb09c10dce1bd883317f90c1e22c87be85cb084c6ca40e781ce428478541238ace19a456a8123005a00ac00c830705ca0dcc2368d5b0d6d0c1e09180191fd6159c0168203004e2b5483e83c5230a20cc70b93c7011e484c7858d5712a601f40f8941516d50b967f5802d04062b54334912d27be1bdc1b987b90c0a0c1c41e92b505c9048e2b38ad5078619a489693df06e60e9c882812286e7003481084e685cb19a437b830727be07947f588cf05ca0dba183c6351e250b96334912d01463fac1b1845928ba294414c83cd07fe40846d741eba00e1c0207ccf67039e50ea051cfeb1d6e028c07c8307154d03e605180f91d6e3fac0f589c9139a163c07e41eb83d6028c07c8eb71fd603f4172819d05ba4f7c0f28373077a2a8439b878e86e7080c2f78ce885cb3adc7f581cb01463fac1de837283d70b940518f911fd607ac5538ab70bca2a844e4877d1f3e2534401880501061e2c36b861926e22a940cc8a228efb3fac5538f9101462a841dd8eb7104625544f689a8860f0c1c4e9458f8202163a172c0a31d6e3fac1728ab28b1f0eec25a87bb1cca4af471b456b9b3a0f3c6db43d18c2245b20f5c1eb01463adc7f582e5860e277a0f5c6a71d6e41ba0b9d3fb1ab1028e05181eb1d6e2c0c352865d0f123fac55783d115ba05cc07e40a39d6e0f447f58aaf1f222d1c578833309f619a407e80a3168644b49ef92a683d73adc5898feb1d6e1a9432e80f91f222d1c55781eb13322abc23980fd01de04042b584ab1bfe13d4280915f09da2c820f5c45d01f20b7419984fb22861df43c38fb901f903e607c8eb703d6509475b80f915ba07ac5818f91168e163c16e833305ca2bc23fec4610f51163e07c83d19d6e2c4a0f5c6a501c219747f581ea81f31a94070865d1fd603e40f5c48b0ade313c07e40f981f20f447f58eb7039635440f889d081f303e47c883d113c607c475b8feb03d503e61e886a501f2163c3fe80fd095604041de89dd1cad1ff616e84a512e5163e07c82dd1322129607180fc81f311cc1e886a50cb63adc7f584a50666274c2c78ad516220e7c5888a7903e203e42ef85eb0106175c2e783a71ece3b722c7c58f0d4d12961e88feb0666129427d80fd0202482c79543d3a33e4cac10143d18ffa038475b8feb154e2abc5508aad07760f441e98aa487a31a9432e8feb0f12122c1e8856f189d0f4e253839f07a51ff67c88feb156d0dce5508aad06e62a8a2d8cfeb1fa60aac2d8883c8f330f0c6878dbd0932369a07dc4b101f51ce645b83c0899720a465c44b795ca3812119cbd301061ce442a82330cd61aac56484b7020609345c844b784661e6442a42338996217425b8233128912de429885d099628b425b89070ffa2432265c0fd099601c23ccc68f15921a2c69e82c30f3205bc186485d8d1e17fc39c8ac90cd6215435585db1ee1215642a8ec70cde251242acbef07362142429c739118e128c347913107264c2c5f78021128a19bc763895e908b13dc4d948178a2250fc86b4815902a3b6408b8f36902b393467347af8afe41e446447a3812a067c374479da7ca42c4464427d84fa285237fc94101f91b9e0f88b6c89fb4d244e041938412351208ec11d11b623fc0c98908823b13f49d2897c8147067425887570f461fbc7c086ff087a1ea422e84610c362c845818b4501462d1c3e480fb0dea0c9452190bf2515028e590819d0962040405190630e061b9c08e80e11801028e5908ff30d0619ac435879d146a448c051851322d606c619d9373244a1b0c04684e303611ea6258921a8f3b08bc953928b21560cec5f390bf025247da25cc4b902a21f7a3bbc7ad237e1d860ec81028e630a6c9b5472193a2038c4b9471b90b21c5e1cd88b28e1f48f407e46ed83fe1c6c8d5465786a219222d7c6570b5d12e60bb84b88cff39ec51c46598ce61c3a31bc63714c515a62b48a4885cb0e6442240d981b20b92325c0bb11ed191e2eb8ff48bff12fc5a7452b8cb6) (ReplayFast.packedGroup 6 0x2be64281f1171502ae82882608147413c04cc20f116902468b5837081033ccc0f4407382d603f444c81911311017e1a586c2807f12b40074037a08e0dc2008c17d10550036184800780221a1435080370af6161c7f580a3286a09fc01f8fd3001a113c00383a7022e254c33484e710f203f45708adb039e1c046da836506564cac1d3903d03fe3be404e80a10ae22f5c28f882d09f6187478240378cd2017c0f28fa301fa045c7f5801100be18440878fd3001a113c003803680bf017c01f811701460034003801112a61a143508fd301323fac33488a706d201cc9b1915f01b2043c0888751279e055c44e857d0056027c9358dbd0dda024427940738146001c04c800d114e0da401f84e080bf00fc05180991fd6017c087845680bf001c04c800d114e19a400a91530d5500fe006800712a602647f580ef07a2017c0aa9395007e1bdc014915327ee20f202fc0fd000e004408b8feb257a3f4c006844f006f0e9c4a98745282a366c5b48b5c802300442d08011000e003404c811712a60e9c2278bfd15b62b8479f8bd70ae237445194011800e0e9c003800d022e3fac008803712a62884102807300be18448b680fd0e02192c3cc405f9fd6045c0068011006e001c4a980990b62017c16780fc80e7028c00380992222181422b40379c8a0442008c0070132045c0518feb0cd200dc8af92bd01b2043c6fa82d52886286c014801500561b6c040886d04060f0c0084037822e003400389531fd603f401b807303ca181407384e71a1e0404550407381fa045c006800712a602647f585b1057e352a01bc0fd001a026408b8feb0cd21a845fe86430cba2a8456e81e5057e07c413c4007801a028c05780372262001c1b281a123ee145c0934007815e00dc243865d0d4211a489880071fd6045c467800d013219a40558fd3089e01cc095912307ea145c227819d1bc24bfc7aa8f5326364a52095c0fd057e3492055c0af006e123c07591b12426001c7f5830703ae001c0578037090e123c07591b124263fac1839219001a17c201bcfeb006e02aca1a858f04fe001c057800d16ee4074095820303fe4fdc7e9857b014225648558e231b8e17542ee825900f205548bd40ab8146001c0578feb022e233c04c80ab06d21f2c1bf910508ad02ae7f580a3022e00340558fd3015e2f8401b869b16ee39042b7866902de19945b2889306fe16642ef90ab000e026446787cb22a6056c0908363025247dc0ce87db110a071697f87c882df43a43f38d5f02bd02ae01b8007015e3fac08b88cf013220cc3e590ab0c6a168202fc737277a24d42588744806f3fac04c800d000e1a843428669203a00dc101837323da0a6201bcfeb0146026405780070d421a14467901d01fa080c14c83691a6e14cc56e81f11541001e057866903ca18148d28a1f090e123c35481c521563e8c0e382530cd2448c89883f500be121c7ad865d0d421994117800d0b42113c01b80730a2e02ac1e0840b000e15ac6de40ab89ce001c7a2840d082a3d22039c0710f5e139a01bc0af02de00346f04007815e123c7f580a3119e11cc6ce8cd91b6e04dc11680ab00e60d940a780370dba38fc00383770dc63bfc1338ede845b02ac222803706ee3a52057c38d143e0e3405787cf0df502be051869b1fd600341c680fd0eca08b405786690f9e122c44886650e023e8444687e10a8a0fbc1ce8ad08a8b3e843f08a72871b03f42a2838d045a02bc7f5878b09164d8c3be478b9fd64af411680af071a1df600681171fd606746f084b11ce204044c38191024e3a72376c9b109f621122a2cfeb0a8a163c7af88910132028c22bc45701f9163e80e903c8a8b00347f5858f0a8a3d7c80e81ff1b2e13822a2c58f001a026408b8feb0a8a294407e458f9fd62d222a2cdf51f42431c3e544d7896203f21ded3bd126a064402c438d845a4b0a167c2cf1c8d08b6006807b1f9e19942338fa70a2d04ae4f98a0b03fd01ee4108cb0801b003403d822d02560e341de8821282e12221c6c07b001a08b40958541034a2b7a116c07b01460034116854106ca48ec7e7422d801a3fac051822d0dee0da41de807b022e4d1c04c86691f9e1974330846908ce0e3435090790a8a135c0f28c8d0a421f2c050827f040a17547e985dc8a8b0d9497381ad06d2125c2d08a03191a14842cc80a104fe1bb2116c00d0a8e40542a2845300f63f3c233822d180915161de807b001a47247e7846720c90ef603d800d022e3fac9a380990cd2027404f817d03123a7c98b873921ce3f4ca1581e5040a1f2a006c00d00f706ac80a8fcd278e19a41de86aa801b028c7f580ef0b1e451c8af810f022237d43a88029002a00ac7d5808b013e151403d83c108a60dbca2190410c722274006805910da338a2c7c1171fd60e9c07e858f10da0dec38d84b51189163e7f5811701fa03bc2c78aa11fde2b4a2c7c58f022d1b6e077942501fa2b742c7c4b519e9135e051836525ce06b433484d70d5628342ee42bf8e6e36ec6f88a26824f045c07e819d0962049c6f08dbc839f4d8c06c86668133045c07e86db039e163c04c82be8e8b040468741cf8b1e25ca04ccfeb021e37d40e780988b1f03f408b858f0db712d44e64619843e0c5a16ac10f28860b522c7cfeb119e0afe15f8d0e85ab005461042bf9fd6045c15f80fc859f040454c8d4a857f)) (q (ReplayFast.packedGroup 6 0xfd61ed823287df190c847919c80b7016c22443bf80b610721dbc05b20190e7602d8838810b016c042438f80b61b92195c05b0dd50c2e02d902c85eb016c80242e1a67e34a2150d31b11a5090e28783f6815b02b49e68c92830f1c5ca1440498d5a0b841958243030e24e402441879ffe166c967833d05ce4022024c049051a2c848a287b50e4e08444ea404984860cac0248ac1145e24e4a0589d50f6a0a44393821080931ab4170859b0d061a8402486ad05c248242fe91ad0c81012635682e10092504c9044049865624e40f28a8d013a090c024834f111e061c7598e8305ea42144f982a116b501261a786ad057e0cac49c81e5151a090c1708fdf27b60c2c34f862d00910c2e7448eb11d9a3b141ae8bbf07762eda121c32b0d5a0b840f2893904862a341a28fdf06de18bc6a74243871e1ab41708243055e0c2c1b7424386764b9c121438f800e0e3c29c92c2871f1ab418591f6871b1a7c37043778d3e165a1b6c35306050cf634192090bfa166c5e8432b8d5a4f7c170430b86762ca2183c0070c910bf6817924685f7369c34f8daa85c32c941708afd05f60c1c59482fb057e0e7c94b82fd24022294041903516410bf615f87ad0faa4e4c57542fb857e0b84594868310c603f457e8ac109220e7c0038aa9279e2c341d3880885f3133400342e181fa2c9417c82bf1652001c266819d087e2c34431868309224f3c554844f02020b8417d42f996520afc592868305fa133470292a315d6100c59082f917810c1e14d89d485fb0afc0ce843f057e131c5608669254643e43d0912315d61eb441a808285f72ac42278e6e85f3374c2c0834285df16044b842e18d3e395216bc00717810b569449224854b1804152863c859f197c6ca872b0d120cec30a86c714f64de20cdc5a5202d041619d8105206a066a15fc0711651035e095852901ad09e634186c505f226144b8423985de35ca11acde7046a08e4755426b870e0e3c2cc42619aba36ac2b68dc484a709fc18b42518d161a0c184823d8d121a2c0e5836d06d608f4344868b0d06194c3558df51296396a11ec68b0d062ad4345811f155904a619c8129158e05640ad8e97063504ae1a986f9068247f452f915102fe1d8c15a8f70820b0cec08282230ea6466403b831b03062802030cd390232345202ec3650365016e128831f025601743f686930ce6210c11e805b101a04ac02e87ed00c108f6095805d0fda44944234061a076220a02ec23d00ba066402d405d90ae219c3a582530f22017402d8251063e0c8442088bb105d016e13087ed0e96219c13588b100c2016c454839b080d09ae433812b21be1f0c3f7826a847b08f4128426184d604aa128c2610256212c384812b04a209ae119869684c304ac12882610ce622fa130c6930255094642587ed0f82219c86f825084a7018402d911884a304ac384887080bb0174030885b21962182122c68702b908f618f883e845b0b847ef41ff88a24fa20e7d3cb0a85071e0109314836f18744ef419585fa149a095c87d0cd2091435540ff8b022f1a064cac902de19ac89181950256047c107816f019229545238a610cea0e6c34980090fe62a4436b868115262674312829b09f903260ca812b023e05bc54f811f0cea06dc07f80711496299c19380c8836f13d41078ac9023e06dc0e3888714cd071e34987ed0fe61fd43d6874b0ebe1e9c16b927e836f01c41cd80091fb61c0a0cac12b023e2b240b7866b032a296c5268a4114d219d426286930fea1e9c8968903133a43e20cac16f0cd6448c564418d832a28a20b7c16f1592047c095868f150206340db8b9d149e2d5c5cb82fb0bb219d421c80090d2a2eb43f687f30e96142c2008fe5176106de08f83bf172a09441db418d823e1a3c5408ba1076e2bfa0b7cac9041e047c0ce818d02de2ba445d8aeb176a196409083d7152905be98486930fd63dcc564820f077e2bec55288bb24c62c2c81a87dd02dd065645d8aea82df2b243478b7f0bfe10f41df934b1c7a2c0a095c16f02560c8c4d081951ec6071c09581b71201071e0ce819502561a040db86970d2613245d541b78fe61b5c0ce816f025608bc57c8b5117d60a5c0078709159d05be0db816f06461c2481d87ed0f5a08bc0e741b782de047c117852882df05bc0958195003608bc00781b70d1e37840648325038e07fc18c82c3061507fe1178195033a04ac00d800f036e04849828bb52545071e0958195003608bc00781b71bc2145c34792f509aa3caa0dbc467185e04bc980881321d506560db819502560c8c11781c7134240ec3f687ad02fe073e02c8654838f06541178529036f08bc0c641958d1e04ac08f822f063e2a0493f9325260e19bc67b8690831b402c99283bf24cd04ae0ce92f50d2e1fd43d387f30dae04ac3568323045e1a3c18f86d9109621242d49267077e2af4335912d0bfe503c7fc875717d611e413592d9031a065411e86eb250617ca083c61f020e14b20b7c22f0b7104ae0ce812b25c61a5a095c68f023e04ac2ff86f90bbe1fb43f987ad0f821b5c9b8862102de4e6c0db928313b506de08f86f90bbe1a3c09585ff0fe61b5c11e862082df020c3b486548257047c0ce86f90bbe5084041854d25c61a5c5c187ed0f821b32093c33d036d024e0338069012602546654117a46e34c2073c0490bda082441e8a1128b9) (q (ReplayFast.packedGroup 6 0x8d6571826304da100c3f58f730fda1eb411a8b550d5a08f4119801b04462b6c13691d504d20c94a088e0723c109b6119823516aa1ab4571809b0b8a1aaa134c07700f247541618f27221a397c0968f46846b2b8c1198235260d098e119823515c508f65718233117a08d63848ada8467020c5718b5504662b6c56484030eee1fb2119cae315b62b2420187eb1ee61fb43e080830586457456e87ad23fe19bc3f986d715a2061c949868115c105be150819c8273178c09c416b9f361ad42a884a082731f0c40187fa814702b4051819b08061fb43e0814d02d5028e056814d0d1e04e4051416b915a1d1c45a4139901a16e2083c2c91e3d02b6083814d015a08cc347899a815b041c0cd8139029a02b40b7938e827322ec3ee410782720f6c0834139820e0534347880d1335041e0568bb3020e0534347830d0e15041e056840306961fd43d387f30dae01b409c8aff160e46dc0834139815a1a3c20187ed2462314c0908b9104260d2c3fa87a70fe61b5c3e0879100da1ab40b585ff0106041c21e843f057e45fc57784f521664ed2056c0d7015a04e4119c19b2246053481a868f0b3a25da09cc139029a08ca056c0ad00da08f411a835106a601b464b826f092e39cc4f5906b0576010403b8e42847b325c010819b0bee501c2eb86c127f2144418983f703523e141364235815a05341fa83db230106c66e483fd1dca2382056c0ad01af0534347870c815b083c0a688b480db06c403680ad029a035c119d38f24ce12a4982421f863e28a2056c0d70d0602b20d8c6830d16066c06b8b19167a020c42f8ae2833705341ef4139829a4c9206bc68316121a2c0a683df0ca6448c992406d8cb6197c03640ad967a1a0c4f0868b0d122d1458c8ab5015a2b8a059c00f06f901b687186bb21c9004619d92e700da00840d581ad01664a7c361879f002102ce0368071067604ac0cd406d80e202cc036813906764a7c27186c280db01b4059866b06764a24038906712d206c47ff82330d8649f410f80d684670cec8fc896883634a2419d89691b2e3e8403680b300e206c413182510cd61b0c928830903db0b0c22141b186760b3c77640b380e20cec05991fd03364a7a059c07109a20cec944806d01661a2c37c888b05862e44202850509c6471c2fa85810b1a190c257911f239d02ce038833b0166138c361819b847a3442059c33b251221ba038c683253e001c9f986e10a721a7c1b4833b1fbe4b9ca048a8d0cd201b4325823324fa138c13187051b2e1ce423e80a50166258427880710bfa0fbc0f682d923ce066a038c2330d06001c855929f27e61b843a8869f06761ab41ab81b10b2a154c6aa80710bba213c6c9822f0532285c7818269053e1cd439e832f02e239ba119c0070d061b8434f936084630ddc28341ed901e488416c836913e60a620cdc259080d01b60e1806c8273436426a8f20820b379c11a82311bd901b6082806d0272053465b912302c3079450e4139820a168a036c1050b46041403686f9061101b630481ed020a0c248fe8139020a0c248fe817d06d20b64418806d035a2802036c60b0c12041418491fd02fa41b40f68369029a4f8441887551402379476881a700da29c414c919f1bd504160038683151a4fcc19d92e70dc227cc361940719a6280434f8105034e0794379415d81de277c07e87211385035e06b8308829b05840ae81a1068a05320aec67d02ba0cec155415d82ba0a8c0cd415d84660a940b0815d06764bf466782ce84670a940ae833b06ce3bb40ae82a506760fa49bc85df02c20a8c15583670466069c0c5811f0d1e19b434486910fda1fcc3f587f525ce1f0436b87870f4e0b541d2836b18e2308c2a78c8087d3058415182a506760aac1b38233034e062c08f815d0d1e02541a082d50d121a5c3f687eb0fea1f043c387a706d631c46418c2319024d3463f436b86d617344b78c7726b2318a1b5c479136e2dba11ec36904790d9e19d814d854605321a0d2b30d890aae0b0815d0bb20aac8d8836f22d618241f486c30a561b1a155c2a30d1e0c241b582ab00750b567ee8f0a854b0cec347816125ae0a8e095816123fa0a940d086f9034e0a8a152c2a502c20d0452f868b02ba0dbc01d861122da426c20642a582c214a433591fd06821a2c0ae85191dda00ec0c18fa302b505860ae81610cfa0a9419d857506ce197c7d38d9502062ffc16a85a486cf1e7c9b942d98c0a41844278d54856b109483942ab86ce0da48d2823d19a50a9633e84510c860aac8ce85db054a089619d9169244a0b548e3416182ba058411282d882c30584a198a0b06764cec97382b522b511268b582a9089105860b082d98d12066e34792ea82c305740b091fd05b2422c0cd84ae88a3130c98e833b1ffd11262888e0c888b46c48b5441d8a2a04c4652421f85aa00847ad92770d7206c20aec33b25ce098c010868f04a21074361830902fe4544161815d0a4a08cc282821f01fe162433584d11979107612886c8880303f44c680e315cd0f6672287e8842f085c21a41f3816210440ba81f2873b02c4208832a83e7430419541338bca1ab42a582cd080215cc82f813325063ddc3f981f30f7a1b5c38c83d921a6103c058839c882b199489a440d8d8a3bb46244407998e26ea201c6930ce61a5c11984010ce22c4c9cd880d2609100681d8c950d25) (ReplayFast.packedGroup 6 0x15fc37f44b780e22c8a257c537016e265c22941bd899a1a0c14f8077057a0e9c0de85370a7a114c8ba9433217106f63418817095a50cc0de82bb069a3f7a256c09b0b4226bc2834193848e001c7c88e250a22143c0c9808d095a2bcc18144ad853e3f420c9d06d27760aea0b9c173107a517453783cb032512a600386830cad007e16b835300421a0c14f834b18a617a47ef8f6f003d11ee1079104871f11a42a9838e83db1f043d6854d08f647fa065c0cb0091007e00f81ec8943007c3ff4497803e1432248c01f12b5122e00f88ee85e7007c17941f5803e07d223cc01f0e9d11de00f916288e7007c54142f7803e0bda22bc01f11f5114600f855a8887007c9f3443f803e18ea206c01f2711101600f858287ef007c5f643f5803e3272194c01f06510fbe00f8bf887d3007c40d43cf803e1d221e6c01f27a90e9600f942c8747007c40e439d803e15f21c7c01f27610df600f93aa86ef007c92d436b803e41fa069c01f01a50d9e00f924083ef007c0fb4057803e015a1acc01f1ff90d1600f8c6683a7007c0e9430d803e429216dc01f22c10a2600f90908453007c7d1421f803e4082107c01f0fcd072600f81c8831b007c33340ad845219fa01ac8370135002600480ad0442026c186801f07be448c54f8675043e380c9924009815a0024933800904420d14144903b0fd61e1c056820f07be08bc4288aa301fa2ba42d5818c8013026c1108345051240ec3f687ad0fd61cec3f986d70e9619bc056830d073600248fd85650a92193400f83df225a0e8c5b1843b0bb24d2c2048a9f06b200d416d4345803e0884056830d0192026c1ef80212246012418f9305153e49c4933847708c204041cd80091a66183c3814289844202b404d8345128a1a5c3f687f30e961b5c00f83df24fe44b41448af9074617643318942868b02b41ef8221041e0324199d1b50a6242aa186c221013602b4199892b15760e6c5ac86910fda1eb41864333803e02b489183de861b4e1c2b242bf8bee1b02110c01f015a0f7c891938e815b007c11080ac828f007c89640ad8d1e169c347944a80930afc5608147015a012458f4147828e0c3407e80ad000e0d1426788cf15d6026c594851715520ccc58692fb020210e473683519ec6113a1a2c0fd015a051c1868007119e13341a28b7518760404682869f1a250d16575809b073202b40a3830d000e233c2668aa9161a04041d38d08865f165c04d430d815a4fcc15f8ac085bf0f0c419926e857f2c7c94b801f057e125c59242bf815a0afc57592971486020c16cc54d05ab4a8404d42bf803e275414d861b015a012459483570bc6020c89182b303ca24e469f42898446176418b88f9184e0a249fc42ab8bc6020a12fc2692821076e263809a815b051c59381db0556097c59480ad1eb64e7412f82bf164e0b5433886930fda1eb462b8aea85ab051c155825f16522c9c0568b1f0d022c8212fc01f164e076c12f82d507bd097e1618b2708061fac7b987ed0f82097c8ae8b21163e097c59384030fda1eb415581470d022bf49e98aea84bf097c0ed8a89003e0b5689682aa859f0c942db425f963e020c15581471ce6176c59384030fd63dcc337822304d2475412f832503b20b7a160c32d0e860e72155c2ab03b62c9c1608b29059e2ef463b8c750e62283a167cb2705822ca433781db05560f7c20187f30dae1fb43e082cf164a4a4c57542cf8556020a160cb2703b60aac1ef84030fda1eb435682bf01062c7c41a8aea85570aac15ec01f22450aae4cd81db964e2c7c1558083023e076c20142ab964e1c2458f42a5803e1aaa151c6df071d092619a800f220e40cc95a82c322a2405c85e8249025a04ec3bd42a1a0a62d020eec1dd1b95051e0a38b1e84df10ec04d414793260c84560826f164e001c02484a305422c9404d82a3099a06745758ab1089e145c6f0839b028e3cec2428e388547264c1378b2706422b0404d800715fa0e7c16080ef074e38d434f8e2a8543515c14fc01f092d09be107899308061fb43d68321163e2b0438487610ca90266166809884db0f3404d423d879e026a00fc6690cd608f4334866b003d098e30283c0847b134c6514233a3f6026a0a3c439028e052c5cc91130811050e2f580828137026c37b823315c2050c55c85db24e908ce30d814301362ae45aa93070bb2020c56d85e304661f0c3e0876d0faa230c8ff933109ea061c21984df02dd08ce5aa8143260e176404185e315b6194445e8a0925ca2b420e5c4b723b5050e0e58b61139a072c04d80070106289c2eb8df115c22b6c0f28b5506460a544c58143064a08cc11ac3a7030e255c75a423395a2026c00384a3099a42fc0ce944d25f62e920a1cb5515b62b4404d80070286133407e819d289a03ec56a4143874e061c75681431d7d072e04d823515c24f7c56d89470396166c9ef81e51a9d072e04d8007046608d457089cd27be079456d894703961a7c6a741cb9d76072c31a8b7c846b2d5456d8233154215342f1867b046a0c9435993dd10021eb43e08ad11bf247fa11ac09b000e128c11a864f057a2b4418b92a904262b4c31384cd066508d633d809b15a208f411a84f510320fe4814423d8a9a178c00391eb1fae061c266944c846b2b441eb83dd15ae13ac87b845b030e1c72119d3f301372b8c11982350bae176404d817f260d))))) (q (q (q (ReplayFast.packedGroup 6 0x2c12044c4eb009101be33e806e80ef0a4c024406f8d1e01bc0e38ac880df01bc99284030fda1eb403b823b27a6499a03bc68f038d01be03b8009013616e498284b300060ccc024806f054a2e441a58343012e16fc6c64077819216e4982807701ca012203bd00b019201bc6598bb480df49fc81d930501860b0c00440418d06166c967833d1ffe48242fe828505ce0df41fa8e0b085a0e9201bc399013500c601b80070356026c17c83a7008214dc01880910602233c34f807900ee46ec37b829f0916093c0e78391063a054c37f40378062024403b809b237606ac184806f206600dc0448127202a0a7c11485a700760a6437f8b3d13fe0eb435e406f80de00c2048d02300df09541524031827a00c403782f90b4e512a037c13d237604ea018c1ab19562414078801703d200c49fb8335086d00c6655911103d2001c11391bb027a06ac0ad84bb120a04349c582bd01360e9c02092530a6e11e4152822f0062408c6a08ccd01220b446958d831b0e354412580a7081605a413981bb1ac21ca46be403183f23ae4655911103d2001c11391bb027a06ac0ad84bb120a04349c5809b074e0104078803108f208bc09b869f1a6e0a6466d8445205e0d8c053840b1b8a364c037827502ce0a8a0fcc1e9000e0e9c6bc869f1b3d07a60d5847900760e9c09e85a713e2367a0f3c4a70135071e0a3899a826b004409a922483270cec18d4173a45601220aec12d044607fc9f485d104ba154496e4135a2d609441a040f3a1c2317a02fc57b0b0a0632022c639083e001c2d340418a86133402280410a0e41e488886fe808b414c015819280831a7c2668041046241e4079817a8083133400982311f3641e421683890d6e44440f381588027010404d801300be08c402080450a72143c28884cd20f2420488886ff0082133402290792222144428790810a721a7c0bd405f808213341d34045808213341d380411192004c04d80450d3e1b3c2cb4045a4961a0c94f8796802705740108045008213348888f9701de14dc46484250d061b1429e80130dee2044188818d0b761772022c0410a6e2324022862905490116020853d008a12bc0af4045808a010400986830a6e1b14464805f22ea04d20aec0410a6e232431486f6826b08949258796808b010429b88c90d0614f426680130d3e4874022405f86760ada022d3e31ad62524674404185ae04d41dc879d1f2204d41a986830082158408680d9002a0daa020c04500be0d2c7ef888f1f220ee41a9804102e614ec41381a902ba039e073809a82bb3f7c9b2858102b905ce02f834b1fbe3e441dc81350082001c00980210a8e0adc316817308c606c649a8d3e82e72944380838303e904d67c8800706060ee43418135036226ba09ac17300be004c00382b31f220c0c1a98041026a026a0b9cf91000e017c181835300820ee43418fd3192e12a404d89af004e4174226815d02e506c6a19857f045a0e920aec98503f2483209acf91000e0c0c1dc817305ce0b8c26285a080bf004c00392f6808b004c00385b88083004c0f2401f8e02118a009c01304520af402088c91fbe0624009801f1f220ee4308810d0c0a008402f8f950a1e13d48098683109e1844302804902ba01142478471171e04d40d8415d83d207242d7829f0b4102e620b841b1b4501060ae86bf00be144427a80b9003e0ee43168013004201243028611021a16843018a1f008204d491d81b1890e130a020c2a500820934625415d803e001c9258bc08173007c02f80130a764694712405f80be007c009860520f214fa02fc013003e287c013401f899a004c00f853d04522e3c077853700be1a7c9258ee902f5017e00f84cd01de1a0c29b86c5101e451c29e86fe803f004c00f93db2866098a00fc4cd05e2026a009c05f099a007c00980b5017a02e4047808b02ba431c7cd83c1210200ac88892ad013613340108135038e1a7c0d841c799f21c6c6cf415d80be026c00f8013099a02f4178405f803e004c05e80b90a8d004e00f827d0d06004c0038f910772417415c836d1fa6325c1568b77135e009e273809a8027007c00980950a1e017a009c09b099a0574009802707820ea4118853708a618c4464415d84fa1a0c15d84cb0892435c5358a7680bf45d446486830d8a0a9402f82bb2316456486b405f91921a0c362809f0652109a00fc683048e057412c801f00be3a04464809b099a071c212842f05e1071e123815d0d06096400f805f0d8a0d3c25b405f80421444121401f803e113412381c71c4a0ee47c8800701160c0c2f486830586131435f805e898b1a0c7ef85770b020fbc856401f838e02341238981003d071e266815d04b200840248683098a14e40d486c511920c4c0e384db01de1a7c7d9829901fa1c8467c44c5899a023c045815d04b2008434180bf0a6e113436283131ef6131434f84c6898b03bc46480490d06203c6e484c9132a15dc26283ef1dc9132646482590d06171c1f7817a838f17240e344c781de203c8a386fe898b23b447488e321fe2382261c0ef113a1c0447688e911c61fe447044b7857643249d442f1874e08c20dec09b0032064e83c823082bb4f7c1238193037a13340108683095e205c25b85430a1e0e9c04d8683046242043cf809b04624f6c34183a50986057417883f482bb1a7c2c38b7d02b9130e0778683095a) (ReplayFast.packedGroup 6 0x10f4028804907ba04f426b918e80a301b409e8021033a000409c804d002217fc028811f038e497a028c04d00a21a2404c85df21a20af40ae84670d12434435b92310e3e4d0c91f826b071e09fc09a4099809a00442ff8139057a020c16c800080db013400885ff027200840ce843d057a020c0a683d707ba012403681370642032435b87c52462116c27a8133027a1ea407e4051809a00442ff81390042067421e82bd010600042a6814d03c2178494d8a191fae071c02483d7235e01b40ae4021800204e415e8083009a00442ff802100920f7402881e10bc200f48f5405182720af4041804d0002153400885ff00a2177c16a4051809a0af404180110bfe000409c802100920f7490384f503d21e543b88e3b0135013602881390c36000415e8099009a026a0ffc43d0271014614f85fe809b10ec08192a123a61f4c7b9839b0fa2020c54781d90a9207fc0a68207026e1764111804d1cbe082c02886d504b5081e192914b23aa04ca0ffc43b2542191449b4135863604bc0ae406d883a0cec09a4041864e2792008c1ff008201b400886831ec6133c18341ff83fe4f7c02041ff802201b44dc406783ca06cc6a08a531a55004614f85b900ce004491281938c6a0a92020c0670082168a033c29f00cd02ce1b9809a80cf064c03680670d06191c0594193832607fc00883e883ff0c0c3518160832701b40338647001e1a2c1a5924b1b1a422c24b406780ce01b4722406780da288403381ff040e0a7c0c942079fc6421c05e901a83ff0cec0089225199e24f20c9c06d0db1019e036806500ce425c0c98e730db107260f283ad1daa24d46a0419b83920202020cfff06760a7c020816680db004c09c8013040e01b40cd81ff0676501a0cdc20700da004c00080210092020c2a683dd0336083436084f509ba1e4c3b68232841b004c010804901060f7400085df0bfa194410681e0840f008402480130002081c2ef85fd0bee078404183dd0ca208363e1876d18ae026a103c0132156176c0b390d12156175c04d80130d12078432f80210092020c000854d18ae1eac3db82e5236507fe0ff85f700420f6c396806d057e1b0c731834d061e08ac22f820708e607840f281cf060a3a820ffc0210fb907e621c809a83e70b2c12041ed8e3e0122000c0011679058600081608167000405941e98002111a0f0c0011689073e0008754838f00049e8419b800208da0bac0011629059e0008d3482bb0004827414d800221fa09ec001163104ee0008b728273000457b413780022b32099c0011569047e0008b08820700045a940e580022e4a06bc00114750326000899e818b00044f040c38002279a056c001134502660008b53055617fa037c467009100ee161818c801309fc10184592655000601d800100de00242018d3d0fe61c94061825f04d207645bd828d042100ee01d8221000200ec0bf88b4812702840564085810a2a6c14d8a58810b0a4414a8bce80a30aa419f916a800b17642a8821d1c96181c1454001800203141d940018126020c347829f0bfe40ec3f58f730fe61b5c337822f018a01bc347929926d64cc42f191390e620a74147841102ea000419682cd23360262000d03b0fe61c9401d873f0e821c540428051000200140f0820c818b01bc01d80c501920d5c049866f20761fcc3f586d71ee6002416680d7202e258c090804901ca040c4658c8325324dac99891390a060a3c16041038d62178c59d40e5807632045da8c6081af00c48dd8248812700ec0498b3e8193024c01d8b3f00de031406484bf0e62020a064c66f018a0f7c20187eb1ee61fcc36b82cd007601bc5e5889f179a4dac998913925320a3c0f940c5853e030e01d867d271d024e06b819a80df276401dc0090126100c3f687ad0076020c41a809a807b0e6c04d403b807a01bc07280c5007a119c0248665019201bc08f84030fda1eb40a6803b03b246fc60c80c3186d0396037811f12ea00ea064c70900dd0316040803a814f0b6c21f4097a22a0122037c06f01260f7c20182c30fda1fbc3e080970a9a04cc0628af88147126c0c640978126020a037c03d00de3d6c25f403d807a2b24049c2bd00dd00f6051806f08061fb43d680a7007a03242ec8093012e29fc0ec825f0205025e064803d012e01bc2ec84030fd63dcc3f687910f5a0b0c8ea8223221a0c940908f771c0e177c2e883d72196012445d91e10205025e06480a7014601bc2ec8097007a100c3f6879101ca0b0c8868121064226b445d815d26d20122064c0a70806028c01e80c90fde0b0c04184bf15f204ce33781388193100c3f687ad2806191406440e5814600f45d39099126103261d0868c807b00f40538c0f0146304c0998c0b0cde100c3f7806f058604e460691d5059e491201ec0a7160e029c06480e5007a012404180a308061fb43e08a09161500f605380c901ca0b0c05184030fda1f043c887ad00de08bc09b813b117231442a691ff07ba46cc01e83950426085418e8465232904ee20187f30dae1fb40f68082826f029c06480e50586100c3f687ad014646fc62880c318810396161806f1a7a028c20187ed0f221eb42ec8709221a097c45d812102ba076402483d70f9a157a064c4030fda1eb408181d9115e1c2432a40a7853e01ba04bc09b0076076438484030fda455c1cf87ad237e3ce48ab4091a34a)) (q (ReplayFast.packedGroup 6 0x1a140594141889e009a09ec001000e06cc46c413b8002004c08fc547262e04da06acf9b0111000606a8000809b01bc0a781a700ee08740818dee80030134000408980de0222081c09d1fd903c601b8fac81cb4f0409b40d783524ab2068c1c10682172a064c59b05f2113c06440cf9f421ce2064c00705f21a7c6bf859b02dd01660f281c9104a372402c8d40818b2c4c2808c86818735e41208d7a814f04bc0244093a20a121a03ac177263d00860ed93bc801705f4112400381420d143d140018e9a0324001819d027a000403a84f70042000c2948f6301fa002c00080031ec607fc2ff40758042000c007814d019d002e25880030042003c06b852d0f4a1b5c00580750f521ff422d80cf00d2087203ac13b018625fc072400b8242440409740018006000406b800b027a071c08f8fad0f061ec48eb80c48007040c00181470042266c081800301a2051c35681ab025205fc03a81370aa2024c32f82c927ee029c39986e90451029e0d580210a6e4b5c188941d01e1024e0108103000605fc0a380750aa21ab40688129035646ec053809302821ccc40581488283051c11484e908624b542ea8313206504de0b385408207040c06ac011004205844cd8011038601d2053c2a50042029c06a80c901e306ac0ad87f10e6503560018021028e0502053c31d00060c641408e7b01a21ab40108a7b026e14e4835853b085a029c78c8026814f39ec18c831d05020084356800301a2041c53d813703560d540a38f8b0a722a5c99b8195014e035435480f0814f17042df8e7b01ae029c01d81e105d60cc42f285fe826f47c4047822881a3008409782a501a239ec18c831d019e0a042e1807f043a081c09b906b272d0346097810701a2051c010866505960874034802f028350740d5899a800700040108003094605d409782a5028217740cc8665009208749a1801922224cda0ccc12f1cf60c6418e92690502005c99b819502b6068c8358707040e14fa0bac0210d5a000400184a3019206ac9e3812902cf40541144161802205762ee82a4828301bc03b821d090e081c94e40d78042035a067c12f00de204c09780d1020e033c99b4139a4760122095c1a10bf1049e3b38dcc81a30574106821c819300840b340b5a5c204bc037821d020e204c1068c4480c7018c79740b1849e056a056c31d063606248aa407f825e088203ec0d1263d01d6010859f03c201d400081e1039e451406285ff0f5a1f5406b80ad0c4501d62ef80750df20c240b040758bfe1794081406d8ab216d2006c00d00fe05d4003807527320794036407580fe00340ba80130ede0a7c5218a9d10b240fc0c387d104de1002036c859046a05d2006c0e100ea003401881ab02b201b46558543016e4f1c05a807d002a02c434f810d0dfd02c6006807f142502b60f785fe801b03840d5815900ea003441280fd1daa00c48dd80b1061100360d58cab016a00340d58159104a1a7c37f400d835600341b78cab1f9a06ac0ac8183202a02dc16e8007136900366558fcd016e06ac80a91bb024e003416e407581c246ec05680c9206601d4226844b066d01d60708cab035602b40648371206646ec7e684a3025601d47cc8fd9079e0002095c0e1195600c40d58159015a01f40478183002250e2064c2a7035605647b48fcd09460abc0188cab03aa01f41e781bd000102b60d58543051206ac2a1844b089a46ec9af407f81c20be403f800101fa02b40d5826b09460f3a056c07f05f20a7c3a6407f825606942a180e1015a050417c813d0bfe4c5c09c81ad0206066403f80e102f6209438980c8835b04ac0d280e1015a47f4088817a834b0be407080ad0bfe0694123848e834b069417c812b01fa038405685ff035a47f4088824727f906b609582f901fa0384056813d046217fc0d68489048f14f46bf81ef84de04e20d6c06f08fe0a34795412b81c204ac17c80ad0282091a05ac371054a02d412a894e828306ac0ac882502f504ae05680e1025603f43a893fd0a723b52056c273035a06ac1b281a504d202b4382876300f60c6a056c2f903de038413982690282177c17c81ab051602b20a0c06f02821232145c13d0206406461f40ad81fa04f411885df051602b4037428b81fa038409e82310bbe12340568141811210ac15285bd253902b609e8103051a118461f8bf102020504056427381c20be407e828b04e50a3609e850102050a2e17c83f3061109d66e190bb1a4509ce2d3894084d7151c2a093230e0109a6134836505f23634184419985f206640418dcf04de01bc246800107261f42134c1ab05f2091a12fd0eb03190976037848880c301846e0425b85f2072a128c4d3112e1a8a125c17d0381092627d84d71ec9091e026874c81370f5404d4243876a026a120c3c9013508ee220809a846f130404d42338796026a118c4b5013508b61dd809a84531364290422789b211c2112c4d90a3901262768048844313bc024421d89e2012210ac3eb009104c6098804884231394024420d87da0122105c3e70091081e284804883d3145402441818a260122097c12f009105762368048826f11bc02440b182fe092202dc0b100b504d6008925082530684094405180a21162099c013072d024e046809281331244221405b8826016a036c1810ddd014614282f280430af4041804d002217fc09c8021033a) (q (ReplayFast.packedGroup 6 0x3600180f7033a003408b8083021e07142f59062822f067426b84fb021e18ac919410f800607e492140f7800616e2072c0eb0d5a000400184cd01fa072c07b8fcf0cba1994235806f060e0a8407280f9043e14fa072c001099a09ac09b80e50bde24b207cc0030fbe05f411440f78002000c2d081ca81d7000c00080eb259e3f4c25184cd060606cc0398e99000103ae00080030d0a03ac07e830301ee0674227816f0366064474640f787620002075c00101f2133407b8fcf16ee407407587e281f30004001819d089e05bc0d9807325fe049207bc00100061334243806f02761f7c39c9073004d03ae0018001002a03f4023804301d61334150878900661c02075c003089e05bc0d980731c2a052c6ee40cf86422afa064c00306050316183800080fb136c110403189ea13e4053400d8cee19e45894007878e0cba001c001000e01f434f8003006203bc267800d19f101f60008003006203bc00384cf001a33a2018c00101fa000c00384cf006206ac03e9023220e1bdc06285430312032419783ad216d0326001842d20f242048888ed4818b0a2483b407d8002000c003869f00fa367c054c187028901f600183a680e3026c88d875a80b3087c22740398c72113a001c001000e0164180807d0ade043c34e847f0d3e121406483450dfe000400380590d3e0314054864300721a7400182f91f42033c0388e58819300040038059060201f42b7810f0d3e121400182f91b2e1bfa054c001018a0be405440c580020164180858b000200e403e800700b21a7c34e830108fe000c17c80c506d2365c0678dd909420d140c685930532207c86e8406818b000403e800700b21a7c02ec4850dfd00e600082f900720174054c29f089d0176000800700fa20cc02c869f0d3a0c04242847f00060be4251856f021e017201cc001000e01f402c869f0d3a11fc00182f9094200e41b480c480730004003807d08fe016434e80a90d3e20cc18080c9090a0be42518339169200e2064c00105f23912054c00100fa001c02c869f0602121400182f9022202a41ec86fe818b031469b40a9800201641808007022201f4419869f0d3a121423f800305f2128c02ec6ff00ba00e202cc07d0006016405491e480b30164054c29f015203062d08d848153000406491d080b3000402c82f9089e087c6c240598002361406480c10b423614000807d000e4b3c419805303ca0044242847f00060be41ab869900b20ddc07b8d51032602a45be8d411b0635ac9de8a57083213fc6668267047e0bd2060c0012442032403e80070d0e121423f800305f201646cb8443012e198c2b78c58812f263c000407d8002030404b807d0192001c34f800305f203ac2e580f9065e3e6c1e283c3013e00ac98f84da81f3000417c800307b20004003807d0d3e0be477e844e81d70004003807d0d320e32060c001000e01f434f80c900063aa41e1832f043e0682040d01b0111013602689411265013608b804c80fb00049108003010203ac02a8f9b0e7210b4044809f018209d403e848c81d7000400182f907b234dc000800305f2113c14f81e5018b0ef46a740c18002001c17c80031f42120437f4081a57a4d8c24640038252000a02acdb91b3e09046d540038002001c0cc81950102128c0d28d9f000636e412082fa800706940ca80031b7101360a68f588007000417c80070102065491081990d3a01348d88f631f36233c6cf8055126636cc4a083f901d203ac24080c1018a0fdc001808904ea5034188897916d9031601682c901460f0a060c35927ed000e83e800311a10156000804d2362015417e922480ab00048558011000e066434e819501020be42568d55027e37cc0e1800e809b0004038800103320654910836525ce001c34e808100aa01346ec80a30cc2094c2ca404d8002015417c804d0b9606547cd82750002001c0cc869d032a4884040814f091a1bf4330866502463fda02ac00105f201342e5819500aa3e6c1e186fd029e09d202ac00105f201340608054809b000404082f9009a025a02ac00103320d940ca922101020be42e5812b018a42ac7b180f904c201542de85d90b7e079418d9189029e054402541a580020be406041a180020be4227412b9b3a36dc1208da88103000437b80010102001c0cc869d032a4884242847f025617642a8935d031a37647cd837f1faa0c542ea412b8002001c2b782f90342113c23f81990d3a066c0d281952442177409580a1068a0a644ef8db9034f4c6c13789f682570004003847f03321a740cd8081034a065491084852152431c6ec81f700f2057c12c821b0255020600082f9010203060d0844e8103030404041a580020664003848506d242da0d0c00105f23d8a060c001000e06640ca9221119e12141b286fe8103000400381990d3a11fc0ca92211066233c24282f9094600e69c58377034206940e98d5d19f2344c4bc8db91b2602040608b5f081e05c41388d4f04760c2c01c81bb04860eda0d2d38b0342357467c8d1312f236e46c98d6901822d7c207817104e208ec195830b0da208b421a41a185f600020cccd85032b000417c8f63000203242d0417f825e0c620a6c14d14ea25b20a6c501029905d66828d7b13ea125458941678c6e0a920b0c14f0365053627c895c803f000400382b30e02007c0d84021804234920a4c0010d42) (ReplayFast.packedGroup 6 0x41ec0fd862d004e179c05f403f8292023c0168311011600a400b80ed007e00440858f6324ba147c044931f219d00fe0168025002e03b487580ab0622023c045808d0c2a07fc072803f063204dc09740e5802e009407680ab011e023430a81ff005a03940a480bd0622022c0f5813705f103b60cf80ab01da16820f5c00f089e4772076c149011e00b4188808b0052005c008810b1ec60a7c92e851f01ea02240e98141033203b40f541fb8052009400b8f470456173a0a4c149033e023c01680ab078e0ebc10f80268293067c05585a0817b067c0c980ab017a05220ebc26d1af5067e0f682e503dd05060f28011029a24d46a6410b889a151a055c10b015607cc0168025002e43ac072831704561772085c1cf02160c84016801707560094014819f011e43ac0c683c101ea07cc047910b004e1c4419980bd016e097a085c02d002e0eac0f9800105060502055c0ab03f6005c016802517b2022c014810b021a42b2085c0ab03f600b404780250052005c0cf823f021602dc05e81f3065a023c38881d704bf2dec0f2410b805a023c1e0830e8157023c01683c10622022c05583af0216032438740ab804e02f405b80ab04be0c841988665004a00a400b819f03e602340f28333047609fc15c4333811e02342c081d70c2d0cc601381f3065b0004227432b846635ba006c00d0385097e0168017004a00a40cf81cf04bd0c860e781ec862300b404783c106210c566db8da904da36f2188c0bb061f4074013430b89ee140459a42f98bde097208cccf31afe0b9418783150642032418881ed0232120c17c82c307390be66bf8cf3062a0c8406482e5061e0c4417c811880bf0b8c02f42f988f61fdc33182e3047504666bf82e503da009c2c3857f090e16bc185809f13d2098403782f91b6a36dc6988d0d02320532190c30f099e33cc187917106550c566798311062a0c82195c0ad00da3662190c02705be44441e1431599e635fc17283150cc611ea18acd7f19e62ee404b80c886230c446bf430f9afe0c3c188c1a11b710c3e679830f1afe0b9418a82df004e0c440644315a2e2009c888909d0a7d05262d08148861f35fc0e7830f053a03241858311858611ea185c0270616121a187d171004e14fc888907885f30be4243430b885a19941d242f985be11a417c4309909a06ea0e2c0351601059e0e48b79006e0712069c0d322d902b65fb8db48007000c0b340678006019a009c00301590006009800084fb09f400040f3800603ca048c00301210216001808484b7096c000430780060de211cc239000109e613c8000860b000c4754245848a0002181c003214d0c0600191a685fb000c63942fb8006259217cc7af000101ce001807285eb4b3c00042f3800612e2178c0032012000208ec00302390bae28d800080670004001803285cb000c5724109821200020dac00303690b76001863685b7000c3ba42d9800628fa16bc003125d0b560018b9e85a3000c53b42cf92a20002165c00314f90b2691a80008583271c00042bf80062f2215dc003184d0ae600188f8856f4f6c00042b380062a7a158c00326490abe001938e855b000c38142ab80064bca154c0030fbd04ce0998000854f000c7e242a380061de2150c003165d0a7626f800085271e24000428f800649ea146c003134d0a2e70280008513000c4d54281800623c2139c003134909c60018e7884d73e44000401b8006006a134c003056103d600180f484cf0004001879684c3000c812425794ba000212ac003127d094e9b28000849f4c4c000424980064bc2123c00325c1090e907800084832324000423f8eb2000211dd215000108d64478000844b000c46b40578006015a10dc80f000108361dc8000840f480c00041ff9fbe00020f9cfd3000107be353800083db1a8400041e18d3a00020edc69b0001074e3438000839f1a1400041cb80062afa0e4c0031579071e0018aba838b000c5d141c3800626220e0c003057106be00181ae8367000c0d941bd80062b2a0ddc003139506c60018ac4835b000c56741ab8b3600020d2c0030565068e00189ee83431a7c00041998d4a00020cac00314490646266800080f3057c152807922a506269ff8c6c82fb319427c8c5a82c308dc07e40878006021a0a8c0030fb22af20a5c12f063505160018ec9139504fe001816080e3000c0008d7f01fa01c40a2861b027e274411b89d916f21f440418a43056626ec14b814a827f051403880fd013604fa0a5cf010d3e3c0a04dc001053618943eb87230eba077404d8a2b1486020c0c387d0813708dc5bc809a827f03f409f8b00828b05144e88b0716020a7c64d81e51a91051607e813f846e04e600081391afd01c60018abd01fa2b1411b8b7900e104e66dc869f1b6904ae09781388253000c092812f0a8601240d18414824b000c61380f5031214e4365812503e61daa092c003184e2a1a049c06f01260972091c22d0bca397208bc00325ed043e00180010d0a095c0cd84810066057a075c00311a9039687586188103027c04780a10846020206ac00109463a62067d0b101a902d600180b5001d02c6001806f025e07b410e8103015a10a44ac80b0801b0c840008003001a2b3c00981b30006000455f80fd0026067425881911d31003600180eb01ca033c001819d001a177c0e28a3703f2201c55d87a70491)))) (q (q (ReplayFast.packedGroup 6 0xa1c09a85a903a207340dc802d0052004411380150422174c2ec81a5023a42347008e0f1c2237ec06382650431014600084cf0006015c02a805303420004008847f090a016c0678051053206940da807900e634da02dc00300aa11fc02b8053034200440e9834b04a607fc01590c703ea0b4414c405780aa074c02b847f0335015e00084ce80ab0004008844f0002133c00482b700aa0f04234836680ab1834216824080570004015405382660c22028c00305ce07d40ff400b84c2002a024c0c9000500ae06882348047006c49d89ba80370a4405e4015845e03da004c003004e068402a4007887a06f2001c0030436001c0e9800904f208d417781fe8013001c1a58003800e0b2400180150012087c19740098036002200ac00700060bd40e98022800700540018825021a061490b8006800700ac004800301c2001c1678051074e014c197402b800e0b2402b85a080470b0c20640158006016c0048007058e0b3c16485a10c223eac00a804916fa095c202827b04e20cba00ac007059e01447d582c90b420054015802301c2074c0fe857b0b0e026419780db00a7428c6bc8ed500d9000e0048007059e33a41e8800700120b3c02d8ce922220b242d080030b0e0f0416d8b7c800701440048007059e019c67482bd22220eb41178053065e14dc851800324a63d446bc8d8301aa01f498781690da6361c6b58d7d017237a4666406780b6002403381a5000e0b3c0f28d41051a326c49d8b7900363bba042cb79006e2bba02dc00900b62762033c1a5010e35aa02dc007059e27444e9845d00a22de42518117057a49cc04140578b0e15e404b804985ee001a004c04905ea0022027c1cb059609cc0c74049800e0304164821f000e014426781d30092013c014802d058a0f0c62c832f08fe110a024c051099e001c06081d3013a028417e8103078a0cbc1d6847f00ae209422880490bae17ec59c806680af014419783ad02f5013e00381d30402226c00380c10402013c17b8051099e074c02b872d08ad015e412810d20a6027c03b83c5065e356c26d404f800e074c00a82c318b101266bf80c302ae01242f384da808309d411040078b16001a01ac3c5011e027c0b5401981be14d2003c00705ea0064004c44f02de35fa003c0190012001c08b8f5b074e3ae46bc400780320024003829f03c9001e00c8009000e2df40c98d84800f081410180a1144200b480e80068013113c6bf80350012354201ac035008203b498d86e7184901064ef8c3303e22dc201ac1f904de02bc4ef4019800203340288191003203bc01a8dfd000201040278aa5003638ac5bc8aac809f04040e5832701d500d602881910032000401a80fd008301440c8801900023b946bb80f5060500d63b7837b064e070c25281c88033006400dc05103220e9a00cc00100360a940208051032202fc6bf832f010a3e6c069853900fe037402783c1078a006412885870c0a2df48a983fd05ae0b540288191000235e46c185010069013e1978f9b1afe148c050842f00ae35e46828d6b1afa361c027817107f2016a06ec00101ba0aec6bb40dd80a206441e083c504a218142c38d7710522df2069c0010a8605cc0ac842d030608a205fc2a5008201440c880010a6e14f416e80d3017e35dc15d80dd01ea45649b381e322ce2df206ec0010576014429e82a502be02dc22986331b09034e7c18421003244443f2815e817f014406a8d051b0635ac6bd835d0932072a042c0510322444404280c307860f040e782f504a2161c050808f038215e40698b7c810b0eb40284041808202fc6bf4041810a014400089e30a6e35dc6c180410d5e0a942808d8700fe052c21286290b7a222205fc0850002278c0288191003603749b391111dce005402380bf018610b42178eb91cd10376042805101fa00044f18ed51aee14e46c180410a0204aa020c0410395021600089e300a2064409280850252360c28089d2817f01440c8911114da0f04061408580020a9407a82bb00a2064409280fd13c614f400191591b06204476a812d025e054c189916d0a0204144df405181ba0394028853b05821d443874051822603940f7813b01ce02fc6b58051045a087c04289c5034602f614b89de80a3044c07281ef0276066432e80e71c2e0b040f280bd17e6014408b40bf822603940f7813b033219740738e1705823c6c05f810703ca01444e9410781ca039c70b8f1d1e36066432e82c1020e124c2808e5122be012209dc6390349039607380e482270a7c07385a103dd02fe05e81d7017d02f605e8d80821710f457c410781ce09ac5a3826b13c6042c083828505820f4a083c10704d6278c085cd5103e20b0455b41078582081206ecd81020e07cc0f7819901ba074c6bf862d0c66385c05e849f1c8a15bc089817480a3072c1358b7d233e01442b481051aee29141938a84820f039c22780e4804b009462188a118b903b60d3844f1afd039e0e7819881cb03746bf40df91422de488d835f23e5037606f80dd106635ea06fcd81047a35e206ec26d1b0102fe5f98d7e817b35ec1198d788157037c06e818c807f039c08b402583ce135c57f40178622023c045802d0052005c05583c7029200fc012810701260eac98f813b06a2009a046cd6d065608e2012c03f0456005c01280291e8e02f40cf808f005a02ac1e383110bae) (q (ReplayFast.packedGroup 6 0x1241618025004e0b7c20283a5000a11ac04f810d09c2006c01282df00920b0c202846b004e0e9404f810d03e60b6c0028477006a161c36780e10f9e046400f89328037012401282df0586009c0028477006a07cc01580e102de0462001c049002a009400190ab003600ac01b8009090e0d44319811f00dd00de02482c3004e11ea015c04905860094013848f02be083c6af401ba15601240128005009600dc08d83290b420a7c10f803e80070124161802700ce17bc0018005060606bc14781791e19000e02482c30006006c67d400380ce000c7af80088007000c02d8067009200547278075004311ac778905b089e012402f80390586009414f8141004204f4015831880eb00942ab405b8092005401282a1026e01ec037805b0439000e03385ef00920b0c0138025013a0d2417f820103e6000c5dc93170011019e0248015004a097403a807902ee209403d80670e02053418a8455053e050203cc04905863d0c03ac025091211ac12e8049002a04340d78701026e05342e5805980b20c52039cd3d009101b600080250116023c704822900de121c00580351ebe02dc034c12f02b5019e012848908d6097403d80750a81019600a82f080c3172c69b804f0616370a02dc06f004a016c243405f80de0094243808900b70e040494057800a0b7c0058008806b06442a3402d832e0d8487c401d803a00d401380250189007607e803500ae050c030806504620ffc2ef856700be07942eb802500b600ac016801d1a86349431f86af0c963532032c0250ace081a030c057006a0094030893503ca352a02fc2c300bd018601a80250ace081c02b8143006a177c0f280251a96159c161805f00c20ffa02fc5d7004e0e2c186863f04d20f1a02bc29f00ae177c01a805f0285018611682311b4d017e0b285d9004a475487283470446017c00d81df16ce0b64380405f8bb2088c079405b9a7615b46a34035806a051c0a140578d5a033202ad17119f1014e1d38d9e806b014c2f28567012201542ec8035162e08b46d540558ace1bd2029c5e50555014600a8048807700ec60a400380be000a025c2450005010e24e80028083036400140378bea000a018d147000500b6176800280570b9c001402983c2000a013c1db000500960d0800280370ba4001400f836603e414e400b890600148be8fcf029e0874005864b054a09d431985a08017000c00280b303b6120c8828385031a0b0c06240058006003c002910517720d9c06440058006002c007901d16ee06840028489005a45ea007c00300160684002801b090e009c2348028800b000c00d800b035606842b383a70056009c2c3800f1aa600946b681a51f120c0416d882904ee0b441178005247e36246b185ad042e0b3416981111a1100960018031001e002c0d0801b074e009c0d5802b1b32368430e89df0412351401b842d0a7e009201bc00300160e9c00d81a104c6009a019c003059a0322018c003001e002c0d0802f874e366a007c0030016068400d83a7004e161c0d5802b001e00bc0188d731ab237040d28f8906020b6c4148277045e00146b3923f037e36c41f1872f18d500c6017801b027100be001800b0356003c00d823d023235c423a8f8900e209f40e240298006006c00581a120f20f0429f82608037000c005801b034202ec0d58f8f2306113c83982b5262e025406482a10746390411d805f0d5200cc247802903a9006e001800b0356068405d9183008a0e9c046800f089e0004219802f00360af401889df140a278c3e88a068063072414d8b06805f000c0d081611b35003e75c816705362f6c61680371899002e190800b0a7a0c12005c0030092073c005800f05c60c341078008801f154c0248015064200bc13081cf0b2a25648638389070e133c24680510111002e00780030016079401782fd232e010a007c00300920b8c173800b005e06cc0e78031001e0c5c18c804102fe15441e6812d0066089a018c00305c60b9c017813f0631002e0018321005e06cc13082fd0946073c0c580c9002a0b0c00580e1027e046415e829f054a485c18e81b50c2e0b9c109824d0b220a64330854913c6277c4fd85e30b661f1c4eb87a7006214ba005c321005e133c0018321005e06cc15e826101920b0c124812f002a002c17e88cd014a0a7c30b804105f60a940e78567021e0afc1d2825927160c4c6e2816d1b260efc6e1404182aa0bcc124403b89f22f8a017c321039e14e402a8f9b04b600ec1d3804105e60484029826709460b0c152830d074a17647ea808f05521554153812d025e00bc113804b012e0764126854900ae2c0404181871a2d015e66d80851b32410c697878307f61ec42b18aee807700ec0e7805504ce0b0c18683a51faa09a4320815c80770c840e780551f3614e4133825b0aa2010405582c300760c341d2822700fe0aa202ac25b074e0022029c06500d20102028c13f04e9006e0e4801b1379010e14c8116805b010c019402b8afe0ad400440298526123c234887b0065005600a8342800f001c0e3401f94a20b840db8060802b04cc0018051041a0b9c0ff81d301fe07341f280110bde005412e848f0056022c168801f1cfe096200fc00300a2083417381ff01fe17bc00081b307ca0bb4008801e802b000c17382ed03a6014410681ff01fe0d6411a8821000206cc0b185ef0b02) (ReplayFast.packedGroup 5 0x1c07d81cb005a0a6c4e94007800610f40038ae915ce065c89f400b8092074c0054009802a0acc15581d30016069400480231ae90056001800f01c2007c00a8b1715f6072c071899113a6035c00b401f8006003c070805116a206b43b780d713c6005e14d8d751b2609ec0e040158006003c0708015154a005c0a84015802a006e15e8082802b19e400780e1002a44e43598ab31b5a005e0028042802b12ac40088050efe1b5c07889cf15ea1e040e3400f80060154006cd9f000602a2005c4a303d900260ca81bb052a08e2001c003001634dc00780030012073c145800c801f002c00a815901d2003a00ac12d001f003c1618048801f002400181cf03da0a2c123800b002e028c242910903ed0026004800304b500260058003002a007c00d80290012103415b8e17106641f41e282c30576364c6e1830b0076003c0c4817d007a09bc747400f86160d6c0e5400980360054005800300420024242800f0b96370c0a689410062010467d4021803e113a00dc015002e000c1068b65091202cc2e5801b06a222aa00fcf6300220054005800300c1006e00a80170006121c8be8274802b0054044801b003e00840138ea907e2051c2274027802e1234981814705d5008600a8089225601dc00d800b0006002469b80b3090a20940278307128208b47a58021002224ca010c00301660054044912b001634dc00d828100ee209400484851282370c14488e712660c8c14f811c803f0054044912b00ee006c00580030102082c10a824f001234dc059925d090a0a8c412804f05020c1c4a089330245005600d800b000600542168181086234dc0278281060e08b400e8f4e802b0054098800f0a3d0056152801b002e087400a93eb0636170c23e4015802e0874895800b0006004400a820d0ea22e2402e8d548037002c00b90ab014e02d409780b102b6049c0f4818100c5002e00b80050036002c0c8826106a20f140048485003e029c0978254803f000c032801b001606441a882610006092c6e18f6300760c2c0c4826f1b71002e00b800a8037005c00d800b890e002c244401b832206ca00bc0030cba1994121828b002e00140d9840d06a2002200bc0030cba0a2c037800f002e0182006c8990019005e03780030cba0a2c00785cb03da12047b18351057e0132007c0650007009402480150036000c00b80050176015c12e800f03523d8c1034017804a006c001808b0092005400f806d264e45e400b8009090e0d4401040178092006c001801f004a005c03982c3004e120c023820f151601d200fc0250036000c047808b00920054013825d091204dc114866107de1c040a680588037))) (q (ReplayFast.packedGroup 4 0x7e0038025000a10cc2a3816e8027000c5838af5074247fc3d58f730d5a005c8f583e12296445c1eb8213156601fc09790e1002500660018187001e005c00d85e323fe477c7f3400f8006061c02880fd000600445858007004a003a008c29f0006004400c8b0b16f2005c00ec021147900660018019002e0a7c00e8a2b1606007c378401d853e012407e8019002e2de411b8021146a152c33b801d0aba03f43d587b31ee61e14359904325560c94065897a8043475c00fc61303b9006600180190212020c0f984a3053e28ac5168b792679006618f8017800606c40e4801700062de40294017800603f40d881c9004a2de4007c237005d00264ef800913c6276400189d106ea000c000819d13a222840018001033a27440dd800ba2361e8498d80188013000c003800b137627440dd89df004a2764007800516f2005c004835f074e3a4200bc00302c22742007c9db001e0c940258144801f000c4e883751129002600189d1001218847fd89ce80170c7c0dd4009803a276c2ef85e313f9001e07e8049000e0c940048005009500260038325001e03844518940800f00cc001800f00a200240ce800716a22c1c25e800b162d0056227807080171e3408a913c800f000c0288009033a001c58581ad13c612f414d810b0059001e004800b033a) (q (ReplayFast.packedGroup 3 0xe08b8001801e00040068b37000a001c012800b0a8e000c0058001001e001c59d8025033a4c6c05680fc8017003c00380250016005c0008b3b0536011411c400d8ace00342d0800f80020a7c157400d80060e9c006400b800600040b08b008003005c008801316f2003c000819d1142002a007c01316f2005c00a800f00390046008800f05550056008800f0556000c00b80130022003c011831f1452006c1568019003e005200dd14d23be45ca00cc0030022001c0128005002e151c219809b01f9004e00182b1001f003c0088019044a006c0018b0715ea0e848ff87b30ee6004c6d68005003e102441d806b00d1) (ReplayFast.packedGroup 0 0x1053e000a000c0010011)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35143 : (runProg 6 (evenMask 217) (s35143,get4 s35143 0) p35143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h100 h102 h107 h110 h114 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35143 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R (R Z5148 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5696 u100 100) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2860,Z7053,Z2860,Z2860⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4310 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1169 71),(R Z5281 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2166,(R Z5839 u114 114),Z2166,Z2166⟩,⟨(R u57 Z3034 57),Z7388,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z503,(R (R Z4772 u76 76) u100 100),Z503,Z503⟩,⟨Z1427,(R (R (R Z5376 u26 26) u90 90) u114 114),Z1427,Z1427⟩,⟨Z2413,(R (R Z6751 u4 4) u68 68),Z2413,Z2413⟩,⟨Z3443,Z7723,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z745 71),Z4927,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5478 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,(R (R (R Z6844 u4 4) u28 28) u68 68),Z2646,Z2646⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4022 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,(R Z5187 u84 84),Z1056,Z1056⟩,⟨(R u71 Z2010 71),(R (R Z5726 u102 102) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7091,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4450,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1207,(R (R (R Z5315 u26 26) u90 90) u100 100),Z1207,Z1207⟩,⟨Z2213,(R (R Z6010 u4 4) u68 68),Z2213,Z2213⟩,⟨(R Z3118 u128 128),(R Z7491 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z599,(R (R (R Z4794 u26 26) u76 76) u90 90),Z599,Z599⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5392 u26 26) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2453 u107 107),(R (R Z6775 u4 4) u68 68),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3509,(R Z7754 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z787,(R (R Z4951 u26 26) u90 90),Z787,Z787⟩,⟨Z1729,(R Z5601 u102 102),Z1729,Z1729⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R Z6862 u4 4) u68 68),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4215,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1090 30),(R Z5211 u102 102),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2048,(R Z5757 u107 107),Z2048,Z2048⟩,⟨(R Z2929 u128 128),Z7193,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4602 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5344 u26 26) u90 90),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2257,(R (R Z6714 u4 4) u68 68),Z2257,Z2257⟩,⟨(R (R Z3258 u125 125) u128 128),Z7534,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z658 30),(R (R Z4846 u76 76) u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1586,(R (R Z5408 u26 26) u90 90),Z1586,Z1586⟩,⟨(R (R Z2503 u110 110) u128 128),(R (R (R Z6796 u4 4) u28 28) u68 68),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3610,Z7814,Z3610,Z3610⟩⟩,⟨⟨(R u1 Z825 1),(R Z5066 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5628,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2752,(R (R Z6880 u4 4) u68 68),Z2752,Z2752⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4283 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5251 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2095 57),(R (R Z5803 u107 107) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2961 121),Z7268,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,(R (R Z4740 u76 76) u102 102),Z440,Z440⟩,⟨Z1368,(R (R (R Z5360 u26 26) u90 90) u100 100),Z1368,Z1368⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6733 u4 4) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3380,Z7627,Z3380,Z3380⟩⟩,⟨⟨Z705,(R (R Z4872 u76 76) u107 107),Z705,Z705⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5449 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R (R Z6819 u4 4) u28 28) u68 68),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3658⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1893,(R (R Z5663 u100 100) u107 107),Z1893,Z1893⟩,⟨Z2826,(R Z6949 u28 28),Z2826,Z2826⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3895 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z971,(R Z5154 u84 84),Z971,Z971⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5710 u102 102),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2865,Z7064,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z319 71),(R Z4322 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z5288,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2185 u110 110),Z5847,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u121 Z3055 121),(R Z7409 u52 52),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z519,(R Z4777 u76 76),Z519,Z519⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5380 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2429,(R (R Z6756 u4 4) u68 68),Z2429,Z2429⟩,⟨Z3452,(R Z7733 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4939 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z5489,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,(R (R Z6848 u4 4) u68 68),Z2652,Z2652⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4046 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1064 93),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2018 71),(R Z5737 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2907,(R Z7118 u28 28),Z2907,Z2907⟩⟩,⟨⟨(R u7 Z337 7),(R Z4499 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R (R Z5319 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2245,Z6114,Z2245,Z2245⟩,⟨(R u126 Z3204 126),(R Z7510 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4798 u26 26) u76 76) u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1571,(R (R Z5396 u26 26) u90 90),Z1571,Z1571⟩,⟨Z2463,(R (R Z6782 u4 4) u68 68),Z2463,Z2463⟩,⟨Z3519,(R (R Z7761 u28 28) u52 52),Z3519,Z3519⟩⟩,⟨⟨Z799,Z4988,Z799,Z799⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5608 u107 107),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2719,(R (R Z6866 u4 4) u68 68),Z2719,Z2719⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4261 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z5221,Z1105,Z1105⟩,⟨Z2054,(R Z5768 u114 114),Z2054,Z2054⟩,⟨(R u57 Z2941 57),Z7212,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4626 u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5348 u26 26) u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2261,(R (R Z6719 u4 4) u68 68),Z2261,Z2261⟩,⟨(R Z3263 u125 125),(R Z7544 u52 52),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u30 Z666 30),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u93 Z1591 93),(R (R Z5412 u26 26) u90 90),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2507,(R (R Z6801 u4 4) u68 68),Z2507,Z2507⟩,⟨Z3619,Z7824,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,Z5637,Z1819,Z1819⟩,⟨Z2761,(R Z6891 u28 28),Z2761,Z2761⟩,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4292 u26 26) u90 90) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5261 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z5811 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7280,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z473,(R (R Z4745 u76 76) u114 114),Z473,Z473⟩,⟨Z1373,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1373,Z1373⟩,⟨Z2336,(R (R (R Z6738 u4 4) u28 28) u68 68),Z2336,Z2336⟩,⟨Z3386,(R (R Z7650 u28 28) u52 52),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z714 7),(R Z4884 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R Z5454 u102 102),Z1649,Z1649⟩,⟨Z2626,(R (R (R Z6827 u4 4) u52 52) u68 68),Z2626,Z2626⟩,Z3670⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5118 u84 84) u107 107),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1909,(R Z5671 u100 100),Z1909,Z1909⟩,⟨Z2834,Z6976,Z2834,Z2834⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R Z5167 u84 84),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u7 Z1986 7),(R Z5715 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2872,Z7071,Z2872,Z2872⟩⟩,⟨⟨(R u71 Z324 71),Z4338,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,Z5293,Z1193,Z1193⟩,⟨Z2194,Z5871,Z2194,Z2194⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7464,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4786 u26 26) u76 76) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1485 93),(R (R (R (R Z5384 u26 26) u90 90) u107 107) u114 114),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2437,(R (R Z6761 u4 4) u68 68),Z2437,Z2437⟩,⟨Z3472,(R Z7743 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z771,(R (R (R Z4943 u26 26) u90 90) u107 107),Z771,Z771⟩,⟨Z1706,Z5505,Z1706,Z1706⟩,⟨Z2661,(R (R Z6853 u4 4) u68 68),Z2661,Z2661⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R Z4124 u84 84),Z35,Z35⟩,⟨Z1077,(R (R Z5201 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R (R Z5742 u102 102) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2914,(R Z7134 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z344 7),(R Z4539 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1229 u84 84),(R (R Z5323 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2249,Z6166,Z2249,Z2249⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7520 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4837 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1578,(R (R Z5400 u26 26) u90 90),Z1578,Z1578⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6788 u4 4) u68 68),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3525,(R Z7774 u52 52),Z3525,Z3525⟩⟩,⟨⟨(R Z806 u76 76),Z5029,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u114 114),Z5614,(R (R (R Z1764 u100 100) u102 102) u114 114),(R (R (R Z1764 u100 100) u102 102) u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6870 u4 4) u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3780⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4268 u26 26) u90 90) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,(R Z5238 u107 107),Z1114,Z1114⟩,⟨(R (R Z2078 u100 100) u102 102),Z5785,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7250 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z4662,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R (R (R (R Z5352 u26 26) u90 90) u100 100) u102 102),Z1355,Z1355⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6724 u4 4) u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3326,(R Z7559 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z680,(R (R Z4859 u76 76) u107 107),Z680,Z680⟩,⟨Z1597,(R (R Z5416 u26 26) u90 90),Z1597,Z1597⟩,⟨(R u121 Z2544 121),(R (R (R Z6808 u4 4) u28 28) u68 68),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3641,Z7834,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1839 u52 52),(R (R Z5653 u100 100) u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R Z2769 u125 125),Z6913,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3825⟩⟩,⟨⟨⟨Z269,(R (R Z4299 u26 26) u90 90),Z269,Z269⟩,⟨(R u7 Z1146 7),(R Z5266 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2131 u107 107),(R Z5817 u114 114),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3020 57),Z7287,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4750 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1378,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6742 u4 4) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3413,(R Z7692 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u7 Z722 7),(R Z4899 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5461 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2634 u52 52),(R (R Z6834 u4 4) u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3675⟩,⟨⟨Z926,(R Z5123 u84 84),Z926,Z926⟩,⟨(R Z1920 u102 102),(R (R Z5676 u100 100) u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2850,(R Z6993 u28 28),Z2850,Z2850⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4002 u76 76) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1049 u29 29),(R (R Z5179 u84 84) u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1995 7),(R (R Z5721 u102 102) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2876,Z7082,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z328 71),Z4362,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1198,(R Z5301 u114 114),Z1198,Z1198⟩,⟨Z2207,(R (R Z5978 u4 4) u68 68),Z2207,Z2207⟩,⟨Z3105,Z7479,Z3105,Z3105⟩⟩,⟨⟨Z553,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z553,Z553⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5388 u26 26) u90 90) u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2449 u107 107),(R (R (R Z6769 u4 4) u28 28) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,(R Z7747 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z779,(R (R Z4947 u26 26) u90 90),Z779,Z779⟩,⟨Z1723,(R Z5591 u100 100),Z1723,Z1723⟩,⟨Z2665,(R (R Z6858 u4 4) u68 68),Z2665,Z2665⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4138 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,(R (R Z5205 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2041,(R Z5750 u102 102),Z2041,Z2041⟩,⟨Z2923,Z7164,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z368 71),Z4585,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1233 u84 84),(R (R (R Z5340 u26 26) u90 90) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2253,Z6638,Z2253,Z2253⟩,⟨Z3254,(R Z7527 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z653,(R (R Z4842 u76 76) u100 100),Z653,Z653⟩,⟨(R u93 Z1582 93),(R (R (R Z5404 u26 26) u90 90) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2487,(R (R Z6792 u4 4) u68 68),Z2487,Z2487⟩,⟨Z3560,Z7808,Z3560,Z3560⟩⟩,⟨⟨Z811,Z5041,Z811,Z811⟩,⟨Z1771,(R Z5621 u107 107),Z1771,Z1771⟩,⟨(R Z2745 u61 61),(R (R (R Z6876 u4 4) u52 52) u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4274 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1123 u94 94),Z5242,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5794 u107 107),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z2953 121),(R Z7254 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4733 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),(R (R (R Z5356 u26 26) u90 90) u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2295,(R (R Z6728 u4 4) u68 68),Z2295,Z2295⟩,⟨Z3337,(R Z7594 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4866 u76 76),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u30 Z1608 30),(R Z5434 u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2551 121),(R (R Z6814 u4 4) u68 68),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,(R Z7846 u52 52),Z3651,Z3651⟩⟩,⟨⟨Z864,(R (R (R (R Z5082 u26 26) u84 84) u90 90) u114 114),Z864,Z864⟩,⟨Z1873,(R (R Z5659 u100 100) u102 102),Z1873,Z1873⟩,⟨(R u126 Z2807 126),Z6932,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3829⟩⟩,⟨⟨⟨Z290,(R (R Z4305 u26 26) u90 90),Z290,Z290⟩,⟨(R u71 Z1161 71),Z5273,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5832,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),Z7303,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z496,(R (R Z4761 u76 76) u84 84),Z496,Z496⟩,⟨Z1390,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1390,Z1390⟩,⟨Z2404,(R (R (R Z6746 u4 4) u52 52) u68 68),Z2404,Z2404⟩,⟨Z3424,Z7708,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z736 71),(R Z4919 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),(R Z5473 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2642,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2642,Z2642⟩,Z3691⟩,⟨⟨Z954,(R (R Z5143 u84 84) u102 102),Z954,Z954⟩,⟨Z1925,(R Z5684 u100 100),Z1925,Z1925⟩,⟨Z2854,(R Z7020 u52 52),Z2854,Z2854⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R Z5149 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1947 u54 54),(R (R Z5697 u100 100) u114 114),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2862,Z7054,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4311 u26 26) u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),(R Z5282 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2171,(R Z5840 u114 114),Z2171,Z2171⟩,⟨(R u121 Z3045 121),(R Z7401 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z509,(R (R Z4773 u76 76) u102 102),Z509,Z509⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5377 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2417,(R (R Z6753 u4 4) u68 68),Z2417,Z2417⟩,⟨Z3445,(R Z7725 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z746 71),Z4930,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z5479 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2647,Z2647⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4030 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1058 93),(R (R Z5193 u26 26) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2012 71),(R (R Z5732 u102 102) u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2903 u52 52) u64 64),Z7103,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4469 u100 100) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1210,Z1210⟩,⟨Z2242,(R (R Z6014 u4 4) u68 68),Z2242,Z2242⟩,⟨(R Z3119 u128 128),Z7498,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z4795 u26 26) u76 76) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5393 u26 26) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2454,(R (R (R Z6777 u4 4) u52 52) u68 68),Z2454,Z2454⟩,⟨Z3510,(R Z7755 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z788,Z4964,Z788,Z788⟩,⟨Z1732,(R (R Z5602 u102 102) u114 114),Z1732,Z1732⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R Z6863 u4 4) u68 68),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4219 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u30 Z1093 30),Z5212,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2049,(R Z5758 u107 107),Z2049,Z2049⟩,⟨(R Z2930 u128 128),(R Z7205 u28 28),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4610 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5345 u26 26) u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2258,(R (R Z6715 u4 4) u68 68),Z2258,Z2258⟩,⟨(R (R Z3259 u125 125) u128 128),Z7536,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4847 u76 76) u100 100),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1588,(R (R Z5409 u26 26) u90 90),Z1588,Z1588⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z6797 u4 4) u68 68),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3611,(R Z7817 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5067 u84 84) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5633,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2755,(R (R (R Z6881 u4 4) u52 52) u68 68),Z2755,Z2755⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4284 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,(R (R Z5252 u100 100) u114 114),Z1129,Z1129⟩,⟨(R u57 Z2099 57),(R (R Z5804 u107 107) u114 114),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2962 121),(R Z7270 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z453,(R Z4741 u76 76),Z453,Z453⟩,⟨Z1369,(R (R (R Z5361 u26 26) u90 90) u100 100),Z1369,Z1369⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6734 u4 4) u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3382,(R Z7633 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4874 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R Z5450 u100 100),Z1637,Z1637⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6821 u4 4) u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5087 u26 26) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1894,(R Z5665 u100 100),Z1894,Z1894⟩,⟨Z2827,Z6951,Z2827,Z2827⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3899,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5161 u84 84) u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,(R Z5712 u102 102),Z1977,Z1977⟩,⟨Z2866,Z7068,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z320 71),(R Z4323 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,Z5289,Z1177,Z1177⟩,⟨Z2186,Z5850,Z2186,Z2186⟩,⟨(R u121 Z3057 121),Z7410,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4781 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5381 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2430,(R (R Z6757 u4 4) u68 68),Z2430,Z2430⟩,⟨Z3469,(R Z7738 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z758,(R (R (R Z4940 u26 26) u90 90) u100 100),Z758,Z758⟩,⟨(R u65 Z1701 65),Z5491,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,(R (R Z6849 u4 4) u68 68),Z2657,Z2657⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4058 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1067 93),(R (R Z5198 u26 26) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2019 71),(R (R Z5738 u102 102) u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2908,(R Z7129 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z338 7),(R Z4506 u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,(R (R Z5320 u26 26) u90 90),Z1223,Z1223⟩,⟨Z2246,Z6134,Z2246,Z2246⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R Z7512 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z629,(R (R Z4829 u76 76) u107 107),Z629,Z629⟩,⟨Z1572,(R (R (R Z5397 u26 26) u90 90) u114 114),Z1572,Z1572⟩,⟨Z2472,(R (R (R Z6783 u4 4) u28 28) u68 68),Z2472,Z2472⟩,⟨Z3521,(R Z7763 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z800,Z4990,Z800,Z800⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z5610,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,⟨Z2731,(R (R (R Z6867 u4 4) u52 52) u68 68),Z2731,Z2731⟩,Z3775⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4263 u26 26) u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1106,(R Z5235 u100 100),Z1106,Z1106⟩,⟨Z2064,Z5772,Z2064,Z2064⟩,⟨(R u57 Z2945 57),Z7230,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4649 u114 114),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5349 u26 26) u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2262,(R (R Z6720 u4 4) u68 68),Z2262,Z2262⟩,⟨Z3319,Z7549,Z3319,Z3319⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4852 u76 76) u102 102),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u93 Z1592 93),(R (R Z5413 u26 26) u90 90),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u57 Z2509 57),(R (R Z6802 u4 4) u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,(R Z7825 u52 52),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5639 u114 114),Z1820,Z1820⟩,⟨Z2764,Z6893,Z2764,Z2764⟩,Z3822⟩⟩,⟨⟨⟨Z247,(R (R Z4296 u26 26) u90 90),Z247,Z247⟩,⟨(R u7 Z1139 7),(R (R Z5262 u102 102) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z5812 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7283,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z484,(R Z4746 u76 76),Z484,Z484⟩,⟨Z1374,(R (R (R Z5365 u26 26) u90 90) u102 102),Z1374,Z1374⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6739 u4 4) u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3388,Z7661,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z716 7),(R Z4886 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5455 u102 102) u107 107),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2629,(R (R (R Z6829 u4 4) u28 28) u68 68),Z2629,Z2629⟩,Z3671⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z5120 u84 84),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1911,(R (R Z5672 u100 100) u107 107),Z1911,Z1911⟩,⟨Z2836,(R Z6980 u52 52),Z2836,Z2836⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,(R Z5169 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1987 7),(R Z5716 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2873,(R Z7072 u28 28),Z2873,Z2873⟩⟩,⟨⟨(R u71 Z325 71),Z4342,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1194,Z5295,Z1194,Z1194⟩,⟨Z2196,(R (R Z5958 u4 4) u68 68),Z2196,Z2196⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7466 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1487 93),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2441,(R (R (R Z6762 u4 4) u52 52) u68 68),Z2441,Z2441⟩,⟨Z3489,(R Z7744 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z774,(R (R Z4944 u26 26) u90 90),Z774,Z774⟩,⟨Z1712,Z5506,Z1712,Z1712⟩,⟨Z2662,(R (R (R Z6854 u4 4) u52 52) u68 68),Z2662,Z2662⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4125 u26 26) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1078 30),(R (R (R Z5202 u26 26) u90 90) u114 114),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2030,(R Z5744 u102 102),Z2030,Z2030⟩,⟨Z2916,(R Z7136 u28 28),Z2916,Z2916⟩⟩,⟨⟨(R u71 Z362 71),(R Z4546 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1230 u84 84),(R (R Z5324 u26 26) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2250,Z6318,Z2250,Z2250⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7522 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z644 93),(R (R (R Z4838 u76 76) u100 100) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1579 u29 29),(R (R Z5401 u26 26) u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2479 u64 64),(R (R Z6789 u4 4) u68 68),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3530,Z7800,Z3530,Z3530⟩⟩,⟨⟨(R Z807 u76 76),Z5035,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z6872 u4 4) u52 52) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3782⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4269 u26 26) u90 90) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1115,Z5239,Z1115,Z1115⟩,⟨(R (R Z2079 u100 100) u102 102),(R (R Z5790 u107 107) u114 114),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2949 121),(R Z7251 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4666,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R (R (R Z5353 u26 26) u90 90) u100 100),Z1358,Z1358⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R Z6725 u4 4) u68 68),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3327,Z7560,Z3327,Z3327⟩⟩,⟨⟨Z683,(R Z4861 u76 76),Z683,Z683⟩,⟨Z1598,(R (R Z5417 u26 26) u90 90),Z1598,Z1598⟩,⟨(R u121 Z2547 121),(R (R Z6810 u4 4) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,Z7837,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1842 u4 4) u52 52),(R (R (R Z5654 u100 100) u102 102) u107 107),(R (R Z1842 u4 4) u52 52),(R (R Z1842 u4 4) u52 52)⟩,⟨(R Z2770 u125 125),Z6918,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3826⟩⟩,⟨⟨⟨Z270,(R (R Z4300 u26 26) u90 90),Z270,Z270⟩,⟨(R u7 Z1148 7),(R Z5267 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2136,Z5821,Z2136,Z2136⟩,⟨(R u57 Z3021 57),Z7293,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4751 u76 76) u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1385,(R (R (R Z5369 u26 26) u90 90) u102 102),Z1385,Z1385⟩,⟨(R Z2347 u125 125),(R (R Z6743 u4 4) u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3415,(R (R Z7695 u28 28) u52 52),Z3415,Z3415⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z5462 u102 102),Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R (R Z6835 u4 4) u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3677⟩,⟨⟨Z938,(R (R (R Z5127 u84 84) u100 100) u102 102),Z938,Z938⟩,⟨(R Z1921 u102 102),(R (R Z5678 u100 100) u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2851,(R Z6995 u28 28),Z2851,Z2851⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4006 u76 76) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1051 93),(R (R Z5180 u84 84) u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1996 7),(R (R Z5722 u102 102) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z7087,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z329 71),(R Z4422 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1200,Z5304,Z1200,Z1200⟩,⟨Z2209,(R (R (R Z5990 u4 4) u28 28) u68 68),Z2209,Z2209⟩,⟨Z3106,(R Z7481 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z559,(R (R (R Z4791 u26 26) u76 76) u90 90),Z559,Z559⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5389 u26 26) u90 90) u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2450 u107 107),(R (R Z6771 u4 4) u68 68),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3503,(R Z7750 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z780,(R (R Z4948 u26 26) u90 90),Z780,Z780⟩,⟨Z1724,(R Z5596 u100 100),Z1724,Z1724⟩,⟨Z2697,(R (R Z6859 u4 4) u68 68),Z2697,Z2697⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4154 u84 84) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u30 Z1084 30),(R (R Z5206 u26 26) u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2042,(R Z5753 u107 107),Z2042,Z2042⟩,⟨(R Z2925 u128 128),Z7173,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4590 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1234 u84 84),(R (R (R Z5341 u26 26) u90 90) u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2254,Z6678,Z2254,Z2254⟩,⟨Z3255,(R (R Z7529 u28 28) u52 52),Z3255,Z3255⟩⟩,⟨⟨Z654,(R (R (R Z4843 u76 76) u100 100) u114 114),Z654,Z654⟩,⟨(R u93 Z1583 93),(R (R (R Z5405 u26 26) u90 90) u114 114),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2489,(R (R Z6793 u4 4) u68 68),Z2489,Z2489⟩,⟨Z3572,Z7809,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R Z5622 u107 107),Z1773,Z1773⟩,⟨Z2746,(R (R Z6877 u4 4) u68 68),Z2746,Z2746⟩,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4275 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5247 u100 100) u102 102),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2083,(R (R Z5796 u107 107) u114 114),Z2083,Z2083⟩,⟨(R u121 Z2955 121),(R (R Z7255 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4734 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5357 u26 26) u90 90) u100 100) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R (R (R Z6729 u4 4) u52 52) u68 68),Z2310,Z2310⟩,⟨Z3341,(R (R Z7595 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4868 u76 76) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u30 Z1609 30),Z5435,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2556 u114 114),(R (R Z6815 u4 4) u68 68),(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3653,Z7847,Z3653,Z3653⟩⟩,⟨⟨Z868,(R (R (R Z5083 u26 26) u84 84) u90 90),Z868,Z868⟩,⟨Z1876,(R (R Z5660 u100 100) u102 102),Z1876,Z1876⟩,⟨(R u126 Z2813 126),(R Z6936 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3830⟩⟩,⟨⟨⟨(R Z295 u102 102),(R (R Z4306 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1163 71),Z5274,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5833,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3031 57),(R Z7358 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z497,(R (R Z4765 u76 76) u84 84),Z497,Z497⟩,⟨Z1391,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1391,Z1391⟩,⟨Z2407,(R (R Z6747 u4 4) u68 68),Z2407,Z2407⟩,⟨Z3425,(R Z7710 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4921 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1674 1),(R Z5474 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2643,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2643,Z2643⟩,Z3696⟩,⟨⟨Z958,(R (R Z5144 u84 84) u102 102),Z958,Z958⟩,⟨Z1928,(R Z5686 u100 100),Z1928,Z1928⟩,⟨Z2855,Z7038,Z2855,Z2855⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3884,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z968 u84 84),(R (R Z5151 u84 84) u114 114),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5703 u100 100),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2863,Z7055,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z317 7),Z4318,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5284 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z5844,Z2177,Z2177⟩,⟨(R u121 Z3046 121),Z7402,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z514,(R (R Z4775 u76 76) u107 107),Z514,Z514⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5378 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2423,(R (R (R Z6754 u4 4) u28 28) u68 68),Z2423,Z2423⟩,⟨Z3446,Z7727,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z748 71),(R Z4931 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5482 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2648,(R (R (R (R Z6846 u4 4) u28 28) u52 52) u68 68),Z2648,Z2648⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4038 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1060 93),(R (R Z5195 u26 26) u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2013 71),(R Z5733 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7105 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4478 u100 100) u107 107),Z334,Z334⟩,⟨Z1212,(R (R Z5317 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2243,(R (R Z6018 u4 4) u68 68),Z2243,Z2243⟩,⟨(R Z3120 u128 128),(R Z7499 u52 52),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z621,(R (R (R Z4796 u26 26) u76 76) u90 90),Z621,Z621⟩,⟨Z1553,(R (R Z5394 u26 26) u90 90),Z1553,Z1553⟩,⟨Z2459,(R (R Z6779 u4 4) u68 68),Z2459,Z2459⟩,⟨Z3512,(R (R Z7757 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨Z794,(R Z4982 u107 107),Z794,Z794⟩,⟨Z1734,(R Z5604 u102 102),Z1734,Z1734⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z6864 u4 4) u68 68),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4254 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1099 u54 54),(R Z5213 u107 107),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2052,(R Z5759 u107 107),Z2052,Z2052⟩,⟨(R u57 Z2939 57),Z7207,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4614 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5346 u26 26) u90 90) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R (R Z6716 u4 4) u68 68),Z2259,Z2259⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7537 u52 52),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z663,(R (R Z4848 u76 76) u100 100),Z663,Z663⟩,⟨Z1589,(R (R Z5410 u26 26) u90 90),Z1589,Z1589⟩,⟨(R Z2505 u128 128),(R (R Z6798 u4 4) u68 68),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3613,Z7818,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z840 65),(R Z5068 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5635,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2757,(R (R (R Z6883 u4 4) u52 52) u68 68),Z2757,Z2757⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4288 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5255 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2102 57),(R (R Z5806 u107 107) u114 114),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2963 121),Z7274,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4742 u76 76) u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1370,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1370,Z1370⟩,⟨Z2332,(R (R Z6735 u4 4) u68 68),Z2332,Z2332⟩,⟨Z3384,(R Z7641 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4875 u76 76) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R Z5451 u100 100),Z1638,Z1638⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6822 u4 4) u68 68),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3665⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5093 u84 84) u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1897,(R Z5669 u100 100),Z1897,Z1897⟩,⟨Z2830,(R Z6957 u52 52),Z2830,Z2830⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3939 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R Z5162 u84 84) u107 107),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z5713 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2868,Z7069,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z321 71),(R Z4326 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,Z5291,Z1182,Z1182⟩,⟨(R Z2187 u110 110),Z5852,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u121 Z3059 121),(R Z7448 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4783 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5382 u26 26) u90 90) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2431,(R (R Z6759 u4 4) u68 68),Z2431,Z2431⟩,⟨Z3470,(R (R Z7739 u28 28) u52 52),Z3470,Z3470⟩⟩,⟨⟨Z765,(R (R (R Z4941 u26 26) u90 90) u102 102),Z765,Z765⟩,⟨(R u65 Z1703 65),(R Z5496 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R (R Z6851 u4 4) u68 68),Z2658,Z2658⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4078 u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1072,Z1072⟩,⟨(R u71 Z2021 71),(R (R Z5740 u102 102) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2910,(R Z7130 u28 28),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4518 u102 102) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,(R (R (R Z5321 u26 26) u90 90) u114 114),Z1224,Z1224⟩,⟨Z2247,Z6158,Z2247,Z2247⟩,⟨Z3211,Z7514,Z3211,Z3211⟩⟩,⟨⟨(R u93 Z631 93),(R Z4833 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1574 u29 29),(R (R Z5398 u26 26) u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6785 u4 4) u68 68),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3522,(R Z7765 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z804,(R Z5011 u102 102),Z804,Z804⟩,⟨(R (R Z1762 u100 100) u114 114),Z5612,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2735,(R (R Z6868 u4 4) u68 68),Z2735,Z2735⟩,Z3776⟩⟩,⟨⟨⟨Z88,(R (R (R Z4266 u26 26) u90 90) u100 100),Z88,Z88⟩,⟨Z1109,(R Z5236 u102 102),Z1109,Z1109⟩,⟨Z2076,(R Z5776 u114 114),Z2076,Z2076⟩,⟨(R u57 Z2946 57),Z7240,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4650 u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1341,(R (R Z5350 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2280,(R (R (R Z6721 u4 4) u28 28) u68 68),Z2280,Z2280⟩,⟨Z3321,(R Z7550 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4853 u76 76) u102 102) u114 114),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u93 Z1594 93),(R (R Z5414 u26 26) u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u57 Z2512 57),(R (R Z6803 u4 4) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3633,(R Z7828 u52 52),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R Z5640 u114 114),Z1823,Z1823⟩,⟨(R Z2766 u125 125),Z6897,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3823⟩⟩,⟨⟨⟨Z267,(R (R Z4297 u26 26) u90 90),Z267,Z267⟩,⟨(R u7 Z1141 7),(R Z5264 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z5815 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3018,Z7284,Z3018,Z3018⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4747 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1375,(R (R (R Z5366 u26 26) u90 90) u102 102),Z1375,Z1375⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z6740 u4 4) u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3390,(R Z7665 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z719 7),(R Z4888 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5457 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2632,(R (R Z6831 u4 4) u68 68),Z2632,Z2632⟩,Z3672⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5121 u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1914,(R (R Z5673 u100 100) u107 107),Z1914,Z1914⟩,⟨Z2848,(R Z6982 u28 28),Z2848,Z2848⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1044 u29 29),(R Z5174 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1990 7),(R (R Z5718 u102 102) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2874,Z7077,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z326 71),Z4350,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1195,Z5296,Z1195,Z1195⟩,⟨Z2198,(R (R Z5962 u4 4) u68 68),Z2198,Z2198⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7475,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z547,(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),Z547,Z547⟩,⟨(R u93 Z1490 93),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2443,(R (R Z6763 u4 4) u68 68),Z2443,Z2443⟩,⟨Z3491,(R Z7745 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z776,(R (R Z4945 u26 26) u90 90),Z776,Z776⟩,⟨Z1718,(R (R Z5587 u100 100) u102 102),Z1718,Z1718⟩,⟨Z2663,(R (R Z6856 u4 4) u68 68),Z2663,Z2663⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,(R (R Z5203 u26 26) u90 90),Z1079,Z1079⟩,⟨Z2035,(R Z5748 u102 102),Z2035,Z2035⟩,⟨Z2917,(R Z7150 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u71 Z363 71),(R Z4550 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1231 u84 84),(R (R Z5325 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2251,(R Z6362 u28 28),Z2251,Z2251⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7523 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z647,(R (R Z4839 u76 76) u100 100),Z647,Z647⟩,⟨(R u93 Z1580 93),(R (R Z5402 u26 26) u90 90),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6790 u4 4) u68 68),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3545,(R Z7801 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R Z809 u76 76),Z5037,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1767,Z5616,Z1767,Z1767⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6874 u4 4) u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4270 u26 26) u90 90) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z5240,Z1118,Z1118⟩,⟨(R Z2080 u102 102),(R Z5792 u107 107),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2951 121),(R Z7252 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4686 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1360,(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),Z1360,Z1360⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R Z6726 u4 4) u68 68),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3328,(R Z7564 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z689,(R (R Z4862 u76 76) u114 114),Z689,Z689⟩,⟨Z1604,(R Z5431 u100 100),Z1604,Z1604⟩,⟨(R u121 Z2548 121),(R (R Z6811 u4 4) u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,Z7843,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1844 u4 4) u52 52),(R (R Z5655 u100 100) u102 102),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,⟨(R Z2771 u125 125),(R Z6922 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3827⟩⟩,⟨⟨⟨Z284,(R (R Z4303 u26 26) u90 90),Z284,Z284⟩,⟨(R u7 Z1149 7),(R Z5268 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2151,(R Z5824 u114 114),Z2151,Z2151⟩,⟨(R u57 Z3022 57),(R Z7297 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1388,(R (R (R Z5370 u26 26) u90 90) u102 102),Z1388,Z1388⟩,⟨Z2401,(R (R Z6744 u4 4) u68 68),Z2401,Z2401⟩,⟨Z3417,(R Z7696 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u7 Z725 7),(R Z4908 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5465,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),(R (R (R Z6837 u4 4) u52 52) u68 68),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3689⟩,⟨⟨Z940,(R (R Z5138 u84 84) u102 102),Z940,Z940⟩,⟨(R Z1922 u102 102),(R (R Z5679 u100 100) u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2852,(R Z6996 u28 28),Z2852,Z2852⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4014 u76 76) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R (R Z5181 u84 84) u114 114),Z1053,Z1053⟩,⟨(R u7 Z1997 7),(R (R Z5724 u102 102) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z7088,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z330 71),(R Z4434 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1201,Z5310,Z1201,Z1201⟩,⟨Z2210,(R (R Z5998 u4 4) u68 68),Z2210,Z2210⟩,⟨Z3107,Z7483,Z3107,Z3107⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z4792 u26 26) u76 76) u90 90),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5390 u26 26) u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2451,(R (R Z6772 u4 4) u68 68),Z2451,Z2451⟩,⟨Z3505,(R Z7751 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z782,(R (R Z4949 u26 26) u90 90),Z782,Z782⟩,⟨Z1725,(R Z5598 u102 102),Z1725,Z1725⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R Z6860 u4 4) u68 68),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4162 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1087 30),(R (R Z5207 u26 26) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2044,(R Z5754 u107 107),Z2044,Z2044⟩,⟨(R Z2926 u128 128),Z7179,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4594 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R (R Z5342 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2255,(R Z6694 u52 52),Z2255,Z2255⟩,⟨Z3256,(R Z7530 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4844 u76 76) u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1584,(R (R (R Z5406 u26 26) u90 90) u114 114),Z1584,Z1584⟩,⟨Z2498,(R (R Z6794 u4 4) u68 68),Z2498,Z2498⟩,⟨Z3606,(R Z7810 u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u1 Z817 1),(R Z5063 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z5626 u114 114),Z1787,Z1787⟩,⟨Z2748,(R (R Z6878 u4 4) u68 68),Z2748,Z2748⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5249 u100 100) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5799 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2956 121),(R Z7256 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R (R (R Z5358 u26 26) u90 90) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6731 u4 4) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3372,Z7608,Z3372,Z3372⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4869 u76 76) u107 107),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1614,(R (R Z5443 u100 100) u102 102),Z1614,Z1614⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z6816 u4 4) u52 52) u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3654,(R Z7848 u52 52),Z3654,Z3654⟩⟩,⟨⟨Z877,(R (R (R Z5084 u26 26) u84 84) u90 90),Z877,Z877⟩,⟨Z1879,(R (R Z5661 u100 100) u102 102),Z1879,Z1879⟩,⟨(R (R Z2821 u102 102) u114 114),Z6941,(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,Z3831⟩⟩,⟨⟨⟨(R Z296 u102 102),(R (R Z4307 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1165 71),Z5276,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5837,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R (R Z7360 u28 28) u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z499,(R (R (R Z4768 u26 26) u76 76) u90 90),Z499,Z499⟩,⟨Z1392,(R (R Z5374 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2409,(R (R Z6749 u4 4) u68 68),Z2409,Z2409⟩,⟨Z3427,(R Z7716 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z740 71),Z4924,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1675 1),(R (R Z5475 u107 107) u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2644,(R (R (R Z6842 u4 4) u28 28) u68 68),Z2644,Z2644⟩,Z3707⟩,⟨⟨Z961,(R (R Z5145 u84 84) u102 102),Z961,Z961⟩,⟨Z1931,(R Z5691 u100 100),Z1931,Z1931⟩,⟨Z2856,(R Z7043 u28 28),Z2856,Z2856⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3885,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z969,(R Z5153 u84 84),Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5705 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2864,(R Z7058 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z318 71),(R Z4321 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5286 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2183 u110 110),Z5846,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z3048 121),Z7408,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z515,(R Z4776 u76 76),Z515,Z515⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5379 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2426,(R (R Z6755 u4 4) u68 68),Z2426,Z2426⟩,⟨Z3447,(R Z7728 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4937 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),Z5484,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2649,Z2649⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4042 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1062,(R (R (R Z5196 u26 26) u90 90) u100 100),Z1062,Z1062⟩,⟨(R u71 Z2016 71),(R Z5736 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2905,(R Z7108 u28 28),Z2905,Z2905⟩⟩,⟨⟨(R u7 Z336 7),(R Z4486 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1217,Z1217⟩,⟨Z2244,(R (R (R Z6022 u4 4) u52 52) u68 68),Z2244,Z2244⟩,⟨(R Z3123 u128 128),(R Z7502 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4797 u26 26) u76 76) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1560,(R (R Z5395 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2461,(R (R Z6780 u4 4) u68 68),Z2461,Z2461⟩,⟨Z3515,(R Z7760 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z798,Z4986,Z798,Z798⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),(R Z5607 u102 102),(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R Z6865 u4 4) u68 68),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4255 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,Z5215,Z1103,Z1103⟩,⟨Z2053,Z5766,Z2053,Z2053⟩,⟨(R u57 Z2940 57),Z7211,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4618 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R (R Z5347 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2260,(R (R Z6717 u4 4) u68 68),Z2260,Z2260⟩,⟨(R (R Z3261 u125 125) u128 128),Z7543,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4849 u76 76) u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u93 Z1590 93),(R (R Z5411 u26 26) u90 90),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z6799 u4 4) u68 68),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3618,Z7820,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z843 65),(R Z5071 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1817 u107 107),Z5636,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2758,Z6887,Z2758,Z2758⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4291 u26 26) u90 90) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5257 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z5808 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7279,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z462,(R Z4744 u76 76),Z462,Z462⟩,⟨Z1372,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1372,Z1372⟩,⟨Z2334,(R (R Z6737 u4 4) u68 68),Z2334,Z2334⟩,⟨Z3385,(R Z7648 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4883 u76 76) u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R Z5453 u100 100),Z1640,Z1640⟩,⟨Z2613,(R (R Z6825 u4 4) u68 68),Z2613,Z2613⟩,Z3668⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5100 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1908,(R Z5670 u100 100),Z1908,Z1908⟩,⟨Z2833,(R Z6972 u28 28),Z2833,Z2833⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3978 u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R (R Z5166 u84 84) u114 114),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R Z5714 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2869,Z7070,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z322 71),(R Z4334 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1189,(R Z5292 u114 114),Z1189,Z1189⟩,⟨(R Z2188 u110 110),(R Z5854 u114 114),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3071,Z7463,Z3071,Z3071⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4784 u26 26) u76 76) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1484 93),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2435,(R (R Z6760 u4 4) u68 68),Z2435,Z2435⟩,⟨Z3471,(R Z7742 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z770,(R (R Z4942 u26 26) u90 90),Z770,Z770⟩,⟨(R u65 Z1704 65),Z5504,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,(R (R Z6852 u4 4) u68 68),Z2660,Z2660⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4083,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R (R Z5200 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u71 Z2022 71),(R (R Z5741 u102 102) u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2911,(R Z7132 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z343 7),(R Z4526 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1228,(R (R Z5322 u26 26) u90 90),Z1228,Z1228⟩,⟨Z2248,(R Z6162 u52 52),Z2248,Z2248⟩,⟨Z3231,Z7515,Z3231,Z3231⟩⟩,⟨⟨(R u93 Z635 93),(R Z4835 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1577 u29 29),(R (R Z5399 u26 26) u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z6786 u4 4) u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3524,(R (R Z7768 u28 28) u52 52),Z3524,Z3524⟩⟩,⟨⟨(R Z805 u76 76),(R Z5022 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1763 u102 102) u114 114),Z5613,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2738,(R (R Z6869 u4 4) u68 68),Z2738,Z2738⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4267 u26 26) u90 90) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,Z5237,Z1112,Z1112⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5777 u114 114),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u57 Z2947 57),(R Z7249 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4654,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1353,(R (R Z5351 u26 26) u90 90),Z1353,Z1353⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R Z6723 u4 4) u68 68),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3323,Z7554,Z3323,Z3323⟩⟩,⟨⟨Z679,(R (R Z4856 u76 76) u102 102),Z679,Z679⟩,⟨(R u93 Z1595 93),(R (R Z5415 u26 26) u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u57 Z2518 57),(R (R (R Z6804 u4 4) u52 52) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3635,(R Z7832 u52 52),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,Z5644,Z1829,Z1829⟩,⟨(R Z2767 u125 125),Z6902,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3824⟩⟩,⟨⟨⟨Z268,(R (R Z4298 u26 26) u90 90),Z268,Z268⟩,⟨(R u7 Z1145 7),(R Z5265 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2128 121),(R Z5816 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3019 57),(R Z7285 u52 52),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4748 u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1376,(R (R (R (R Z5367 u26 26) u90 90) u102 102) u114 114),Z1376,Z1376⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6741 u4 4) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3412,(R Z7689 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4891 u76 76) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5458 u102 102) u114 114),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2633,(R (R Z6832 u4 4) u68 68),Z2633,Z2633⟩,Z3674⟩,⟨⟨Z917,(R Z5122 u84 84),Z917,Z917⟩,⟨(R Z1919 u102 102),(R (R (R Z5674 u100 100) u107 107) u114 114),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2849,(R Z6990 u52 52),Z2849,Z2849⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3990 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1046,(R Z5175 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R (R (R Z5719 u102 102) u107 107) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2875,Z7078,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z327 71),Z4358,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1197,(R Z5300 u114 114),Z1197,Z1197⟩,⟨Z2204,(R (R Z5970 u4 4) u68 68),Z2204,Z2204⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7476,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z550,(R (R (R Z4789 u26 26) u76 76) u90 90),Z550,Z550⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z5387 u26 26) u90 90) u107 107),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R Z2448 u107 107),(R (R Z6764 u4 4) u68 68),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3500,(R (R Z7746 u28 28) u52 52),Z3500,Z3500⟩⟩,⟨⟨Z777,(R (R (R Z4946 u26 26) u90 90) u114 114),Z777,Z777⟩,⟨Z1720,(R Z5588 u100 100),Z1720,Z1720⟩,⟨Z2664,(R (R Z6857 u4 4) u68 68),Z2664,Z2664⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4130 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1081 30),(R (R Z5204 u26 26) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2036,(R Z5749 u102 102),Z2036,Z2036⟩,⟨Z2920,Z7154,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z364 71),(R Z4554 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1232,(R (R Z5326 u26 26) u90 90),Z1232,Z1232⟩,⟨Z2252,(R (R Z6562 u28 28) u52 52),Z2252,Z2252⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7524 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z652,(R (R (R Z4840 u76 76) u100 100) u107 107),Z652,Z652⟩,⟨(R u93 Z1581 93),(R (R (R Z5403 u26 26) u90 90) u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2485,(R (R (R Z6791 u4 4) u52 52) u68 68),Z2485,Z2485⟩,⟨Z3548,(R Z7806 u52 52),Z3548,Z3548⟩⟩,⟨⟨(R Z810 u76 76),Z5039,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1770,(R Z5617 u107 107),Z1770,Z1770⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6875 u4 4) u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,(R Z5241 u114 114),Z1121,Z1121⟩,⟨(R Z2081 u100 100),(R Z5793 u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2952 121),(R Z7253 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4726,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1361,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1361,Z1361⟩,⟨(R (R Z2294 u76 76) u100 100),(R (R Z6727 u4 4) u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3335,Z7565,Z3335,Z3335⟩⟩,⟨⟨(R Z699 u94 94),(R Z4864 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1606,Z5433,Z1606,Z1606⟩,⟨(R u121 Z2550 121),(R (R Z6813 u4 4) u68 68),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3647,Z7845,Z3647,Z3647⟩⟩,⟨⟨Z859,(R (R (R Z5081 u26 26) u84 84) u90 90),Z859,Z859⟩,⟨Z1871,(R (R Z5656 u100 100) u102 102),Z1871,Z1871⟩,⟨(R u126 Z2800 126),Z6928,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3828⟩⟩,⟨⟨⟨Z287,(R (R Z4304 u26 26) u90 90),Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z5271 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5825 u114 114),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3029 57),Z7298,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,(R (R Z4755 u76 76) u84 84),Z493,Z493⟩,⟨Z1389,(R (R (R Z5371 u26 26) u90 90) u102 102),Z1389,Z1389⟩,⟨Z2402,(R (R Z6745 u4 4) u68 68),Z2402,Z2402⟩,⟨Z3422,Z7698,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z733 71),(R Z4914 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1666 1),Z5469,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2640,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2640,Z2640⟩,Z3690⟩,⟨⟨Z943,(R (R Z5141 u84 84) u102 102),Z943,Z943⟩,⟨Z1923,(R Z5680 u100 100),Z1923,Z1923⟩,⟨Z2853,(R Z7000 u28 28),Z2853,Z2853⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1054 93),(R Z5183 u84 84),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2007 71),(R Z5725 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7090,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4445 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R (R Z5314 u26 26) u90 90),Z1203,Z1203⟩,⟨Z2212,(R (R Z6002 u4 4) u68 68),Z2212,Z2212⟩,⟨Z3117,(R Z7484 u52 52),Z3117,Z3117⟩⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R (R (R Z4793 u26 26) u76 76) u90 90) u114 114),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5391 u26 26) u90 90) u114 114),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2452 u107 107),(R (R Z6774 u4 4) u68 68),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3506,(R (R Z7752 u28 28) u52 52),Z3506,Z3506⟩⟩,⟨⟨Z783,(R (R Z4950 u26 26) u90 90),Z783,Z783⟩,⟨Z1726,(R (R Z5599 u102 102) u107 107),Z1726,Z1726⟩,⟨(R (R Z2714 u84 84) u114 114),(R (R (R Z6861 u4 4) u52 52) u68 68),(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4191 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5210 u100 100),Z1088,Z1088⟩,⟨Z2047,(R (R Z5755 u107 107) u114 114),Z2047,Z2047⟩,⟨(R Z2928 u128 128),Z7185,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R Z386 u68 68),(R (R Z4599 u107 107) u114 114),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u57 Z1250 57),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2256,(R (R Z6713 u4 4) u68 68),Z2256,Z2256⟩,⟨Z3257,Z7531,Z3257,Z3257⟩⟩,⟨⟨Z657,(R (R Z4845 u76 76) u100 100),Z657,Z657⟩,⟨Z1585,(R (R (R Z5407 u26 26) u90 90) u114 114),Z1585,Z1585⟩,⟨(R (R Z2501 u110 110) u128 128),(R (R Z6795 u4 4) u68 68),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3609,(R Z7813 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5064 u84 84) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5627,Z1791,Z1791⟩,⟨Z2749,(R (R (R Z6879 u4 4) u52 52) u68 68),Z2749,Z2749⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4281 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R Z5250 u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2089 57),(R Z5800 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2957 121),Z7262,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4736 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1366 u28 28),(R (R (R Z5359 u26 26) u90 90) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6732 u4 4) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3373,Z7620,Z3373,Z3373⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z4870 u76 76) u107 107) u114 114),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u30 Z1620 30),(R Z5447 u100 100),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6818 u4 4) u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3656⟩,⟨⟨(R Z885 u26 26),(R (R (R Z5085 u26 26) u84 84) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1885,(R (R Z5662 u100 100) u102 102),Z1885,Z1885⟩,⟨Z2825,Z6942,Z2825,Z2825⟩,Z3832⟩⟩,⟨⟨⟨(R Z297 u102 102),(R (R Z4308 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1167 71),(R (R Z5279 u107 107) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,(R Z5838 u114 114),Z2164,Z2164⟩,⟨(R u57 Z3033 57),Z7367,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z500,(R Z4771 u76 76),Z500,Z500⟩,⟨Z1393,(R (R Z5375 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2411,(R (R Z6750 u4 4) u68 68),Z2411,Z2411⟩,⟨Z3434,Z7720,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z742 71),(R Z4926 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z5476 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2645,Z2645⟩,Z3708⟩,⟨⟨(R Z964 u84 84),(R (R Z5146 u84 84) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,(R Z5692 u100 100),Z1937,Z1937⟩,⟨Z2859,Z7049,Z2859,Z2859⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35143 ok35143)
