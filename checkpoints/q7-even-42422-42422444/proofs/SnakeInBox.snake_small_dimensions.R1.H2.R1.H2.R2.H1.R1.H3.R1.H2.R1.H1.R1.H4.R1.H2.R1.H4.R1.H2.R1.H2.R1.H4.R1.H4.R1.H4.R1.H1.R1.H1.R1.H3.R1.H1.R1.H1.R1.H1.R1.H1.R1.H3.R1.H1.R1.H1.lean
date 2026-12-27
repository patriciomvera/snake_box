import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s25444 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035944471588290644) (lf 90117) (lf 90117)) (node (lf 8338730055520019054755) (lf 1035933474257109046) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 7305604284502109274124) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227529) (lf 999917878088810570) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 125357211287616) (lf 1138699) (lf 1138699)) (node (lf 8633913990596238000266) (lf 1008908579166224442) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 7453277320681902964756) (lf 112713566560397) (lf 112713566560397)) (lf 7986798647)) (node (node (lf 10805715081) (lf 1026906483658768412) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 1080976068808933452) (lf 12148170915) (lf 12148170915)) (node (lf 5704810516) (lf 972881983854592032) (lf 5704810516) (lf 5704810516)) (lf 3326247)) (node (node (lf 18143888236557) (lf 1008900882584829996) (lf 18143888236557) (lf 18143888236557)) (node (lf 1144019321196232862) (lf 5460866824533992112136) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6510329888) (lf 118759067811888) (lf 6510329888) (lf 6510329888)) (lf 15704612970))) (node (node (node (lf 1204359) (lf 123153356161035) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 1035940071326974006) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 7010528436916257636364) (lf 57729259986953) (lf 57729259986953)) (lf 129207784521898)) (node (node (lf 95117487743109) (lf 123159530176596) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 1053947873035206720) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448519) (lf 999880488116797460) (lf 14027448519) (lf 14027448519)) (lf 140204243140798)) (node (node (lf 12013723795) (lf 954848890963263516) (lf 12013723795) (lf 12013723795)) (node (lf 99517749035156) (lf 9371972926716181774420) (lf 99517749035156) (lf 99517749035156)) (node (lf 123159866671304) (lf 972881984123027492) (lf 123159866671304) (lf 123159866671304)) (lf 3260743)) (node (node (lf 2214846491) (lf 1053941275965177908) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 972881982243979272) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 108864000032838) (lf 7181492323) (lf 7181492323)) (lf 1080949681804935196))) (node (node (node (lf 2483134469) (lf 131951865233436) (lf 2483134469) (lf 2483134469)) (node (lf 11879637157) (lf 126450683002934) (lf 11879637157) (lf 11879637157)) (node (lf 936859236700815496) (lf 7305793435686459179020) (lf 936859236700815496) (lf 936859236700815496)) (lf 62129856716849)) (node (node (lf 647215) (lf 139653010145376) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 8486529204579442917448) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556937) (lf 972888580253368342) (lf 123709085556937) (lf 123709085556937)) (lf 3195149)) (node (node (lf 810733704834072708) (lf 9372026939125384740892) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34088820228122) (lf 128650914381910) (lf 34088820228122) (lf 34088820228122)) (node (lf 1794205) (lf 972886382303821862) (lf 1794205) (lf 1794205)) (lf 3309935)) (node (node (lf 14966579355) (lf 8486457135990288580660) (lf 14966579355) (lf 14966579355)) (node (lf 46734412128323) (lf 999917873659625480) (lf 46734412128323) (lf 46734412128323)) (node (lf 55531981545509) (lf 7453376422963449479230) (lf 55531981545509) (lf 55531981545509)) (lf 1035926879670681652))) (node (node (node (lf 319495) (lf 131953475846196) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 1080990361923141686) (lf 1400875) (lf 1400875)) (node (lf 8634058124478226456714) (lf 7010456383720266088468) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 64877763379250)) (node (node (lf 7600842271574581133446) (lf 7527046286976412385308) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 1035940071327055948) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 8191210137324945391642) (lf 6107603027) (lf 6107603027)) (lf 3293463)) (node (node (lf 85232590957989897410068490) (lf 7822284272944942678060) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 8855473108646722584676) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451415) (lf 855777394668585002) (lf 69825364451415) (lf 69825364451415)) (lf 14228185172)) (node (node (lf 123708011454609) (lf 8855464075059188760628) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840344261) (lf 7453151215494289850380) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 891820485338775620) (lf 61029808136231) (lf 61029808136231)) (lf 918836587893719098)))) (node (node (node (node (lf 155659) (lf 116556286296075) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 918844280247222326) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486173379) (lf 7010483400919983849484) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196226605860044872) (lf 122060287049822) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 614411) (lf 139650862661696) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 9371981919621785370682) (lf 26941055131661) (lf 26941055131661)) (node (lf 936861435992506508) (lf 7305793440084505690132) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121139304)) (node (node (lf 14027071633) (lf 9371783744745506291740) (lf 14027071633) (lf 14027071633)) (node (lf 837768498751226002) (lf 1035944469373567060) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368581) (lf 7453367399271520305184) (lf 14564368581) (lf 14564368581)) (lf 3178801)) (node (node (lf 17594132414476) (lf 1053936878858616876) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362584096) (lf 7674512142180183867400) (lf 4362584096) (lf 4362584096)) (node (lf 123710025179345) (lf 118760007991358) (lf 123710025179345) (lf 123710025179345)) (lf 983051))) (node (node (node (lf 1335435) (lf 125353654681700) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 116554004594742) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 765688909849247756) (lf 57729796874249) (lf 57729796874249)) (lf 62129856929871)) (node (node (lf 95118293049477) (lf 15033172054) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 8634103152771341254720) (lf 3288719399) (lf 3288719399)) (node (lf 14966972615) (lf 7305658333195195957270) (lf 14966972615) (lf 14966972615)) (lf 3195139)) (node (node (lf 1220629) (lf 85769960734748) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 1053958869091172436) (lf 34638307581975) (lf 34638307581975)) (node (lf 51683154083914) (lf 8191246171619522560036) (lf 51683154083914) (lf 51683154083914)) (lf 3342667)) (node (node (lf 2080595991) (lf 7822320306140008218676) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 7674728314962298044424) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 118761215950928) (lf 15772459235) (lf 15772459235)) (lf 981879286095626284))) (node (node (node (lf 10000343173) (lf 102266124582956) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 1008926169741606966) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 972888579582279692) (lf 1663051) (lf 1663051)) (lf 62129386946608)) (node (node (lf 1302673) (lf 15301804132) (lf 1302673) (lf 1302673)) (node (lf 62126769446957) (lf 8634112164368642523208) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353737) (lf 6272613645666841002010) (lf 132506252353737) (lf 132506252353737)) (lf 3211535)) (node (node (lf 954862087519248516) (lf 837764092583657516) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 105015911211163) (lf 1026940569861783642) (lf 105015911211163) (lf 105015911211163)) (node (lf 1745101) (lf 118758396723238) (lf 1745101) (lf 1745101)) (lf 3219847)) (node (node (lf 8191210140627843104918) (lf 9371900851529957670964) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 42336097181701) (lf 74774173515784) (lf 42336097181701) (lf 42336097181701)) (node (lf 55531914428452) (lf 891817187206545470) (lf 55531914428452) (lf 55531914428452)) (lf 109955995058183))) (node (node (node (lf 1368199) (lf 14227767350) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 131949449314358) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921925) (lf 7010483405318030360596) (lf 44535388921925) (lf 44535388921925)) (lf 1859795)) (node (node (lf 3288473613) (lf 810733698457960476) (lf 3288473613) (lf 3288473613)) (node (lf 16174686353) (lf 1144026463994560588) (lf 16174686353) (lf 16174686353)) (node (lf 6107586627) (lf 972888580521803802) (lf 6107586627) (lf 6107586627)) (lf 3277083)) (node (node (lf 120409073885339) (lf 8633995055385167888428) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115691405487) (lf 1053967665184194660) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862863) (lf 972888581595545642) (lf 140202833862863) (lf 140202833862863)) (lf 704523)) (node (node (lf 8265006124671624773776) (lf 8855473082258443518004) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377247941) (lf 666609717644263436) (lf 125908377247941) (lf 125908377247941)) (node (lf 135255434215590) (lf 936856481612562500) (lf 135255434215590) (lf 135255434215590)) (lf 1053944576715079738)))) (node (node (node (node (lf 548883) (lf 1080983766665396314) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 1008916274136809526) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177416278150) (lf 8191075021639542636556) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 61030076604459)) (node (node (lf 1663115) (lf 125357748158536) (lf 1663115) (lf 1663115)) (node (lf 24741830492172) (lf 900825486644019264) (lf 24741830492172) (lf 24741830492172)) (node (lf 6376005711) (lf 972886381095862292) (lf 6376005711) (lf 6376005711)) (lf 2089087)) (node (node (lf 1543675923) (lf 9371810766343270563868) (lf 1543675923) (lf 1543675923)) (node (lf 29140413874196) (lf 981901275053113428) (lf 29140413874196) (lf 29140413874196)) (node (lf 972894631594852500) (lf 891800694129475616) (lf 972894631594852500) (lf 972894631594852500)) (lf 3326257)) (node (node (lf 10805813403) (lf 864790088797044788) (lf 10805813403) (lf 10805813403)) (node (lf 106115691389089) (lf 6494019600652427411464) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101272225) (lf 891820490707484740) (lf 15101272225) (lf 15101272225)) (lf 837755301926486044))) (node (node (node (lf 1597603) (lf 1080992562758418538) (lf 1597603) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1035944469373550646) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119311039013063) (lf 909828289194442764) (lf 119311039013063) (lf 119311039013063)) (lf 69826438324271)) (node (node (lf 7526974222789667537028) (lf 123159932829786) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 9371981922920320254016) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 8191210135125922136086) (lf 62128917192781) (lf 62128917192781)) (lf 3318163)) (node (node (lf 46732801122309) (lf 8855464061865049227292) (lf 46732801122309) (lf 46732801122309)) (node (lf 531458844581576726) (lf 1144030862041350228) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14698504347) (lf 891813892429758502) (lf 14698504347) (lf 14698504347)) (lf 3342673)) (node (node (lf 6375596055) (lf 8486421107193269551156) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 882780301137838088) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 14497022062) (lf 15504007363) (lf 15504007363)) (lf 94566053412871))) (node (node (node (lf 11074117765) (lf 123156845821996) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 1035951066443415606) (lf 12416491657) (lf 12416491657)) (node (lf 113813212455107) (lf 5903633724897170210836) (lf 113813212455107) (lf 113813212455107)) (lf 16174940336)) (node (node (lf 1433739) (lf 15436021862) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678096) (lf 1053952272021405768) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906966728) (lf 972865490777276442) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3326223)) (node (node (lf 86871553228934) (lf 954857684640120876) (lf 86871553228934) (lf 86871553228934)) (node (lf 102816283967642) (lf 1080983765390327898) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826911) (lf 792726999885283370) (lf 1826911) (lf 1826911)) (lf 11543863340)) (node (node (lf 53330676293649) (lf 1080962874132316212) (lf 53330676293649) (lf 53330676293649)) (node (lf 55530505150469) (lf 6051198665889813790732) (lf 55530505150469) (lf 55530505150469)) (node (lf 125909249589412) (lf 936853183077679166) (lf 125909249589412) (lf 125909249589412)) (lf 116557561364534))) (node (node (node (lf 9740205138888510980100) (lf 16107044918) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 8486367067296275890234) (lf 129204227498147) (lf 129204227498147)) (node (lf 43985633099844) (lf 7453223277486374420500) (lf 43985633099844) (lf 43985633099844)) (lf 2023543)) (node (node (lf 5435957257) (lf 8486313007608072929308) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 8486529206778466173004) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 7305658338692754096160) (lf 14295916691) (lf 14295916691)) (lf 3178789)) (node (node (lf 120409073868947) (lf 8265096202707324796972) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117023) (lf 1144039658134372452) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621479630) (lf 7305766433879904206896) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 15033491552)) (node (node (lf 2617548835) (lf 9372026952319524274228) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 6272568601973985820684) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 972888583474593862) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1053947875249963072)))) (node (node (node (node (lf 1138821) (lf 1026943869403299936) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 954875276826345526) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 738667311682322444) (lf 57729259987013) (lf 57729259987013)) (lf 129207851638955)) (node (node (lf 42334217805837) (lf 123158993305676) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 8634031095177303195712) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 972891878654083092) (lf 7449731147) (lf 7449731147)) (lf 69826907979838)) (node (node (lf 10403094675) (lf 918820093944234012) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 8486529211176512684116) (lf 99517816152213) (lf 99517816152213)) (node (lf 123159866671304) (lf 765702103586127908) (lf 123159866671304) (lf 123159866671304)) (lf 3178821)) (node (node (lf 10805813397) (lf 98961818304564) (lf 10805813397) (lf 10805813397)) (node (lf 106115624272032) (lf 118759604944904) (lf 106115624272032) (lf 106115624272032)) (node (lf 1859683) (lf 107764488405060) (lf 1859683) (lf 1859683)) (lf 85771235803164))) (node (node (node (lf 1409359877) (lf 109961632350236) (lf 1409359877) (lf 1409359877)) (node (lf 11745419427) (lf 1144030862041055286) (lf 11745419427) (lf 11745419427)) (node (lf 119310502109321) (lf 7231979437793722482700) (lf 119310502109321) (lf 119310502109321)) (lf 110621361578709332299202606)) (node (node (lf 253969) (lf 126458870415456) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 918844283200045128) (lf 11879702699) (lf 11879702699)) (node (lf 114912858317001) (lf 7674737329858134196246) (lf 114912858317001) (lf 114912858317001)) (lf 3260681)) (node (node (lf 117110136283283) (lf 8855473069064303984668) (lf 117110136283283) (lf 117110136283283)) (node (lf 1531963) (lf 125352379449430) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 972881984257245222) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342697)) (node (node (lf 12819112095) (lf 9371864822732938641460) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 891787499989942280) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 972885284402790462) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 918833289358835764))) (node (node (node (lf 13221798021) (lf 139649520484396) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 1080989262411497526) (lf 96768164659336) (lf 96768164659336)) (node (lf 129206509461699) (lf 6125012668180596998164) (lf 129206509461699) (lf 129206509461699)) (lf 974899)) (node (node (lf 1695879) (lf 16107110512) (lf 1695879) (lf 1695879)) (node (lf 132504104607919) (lf 8634031101774372962380) (lf 132504104607919) (lf 132504104607919)) (node (lf 8855446076609906933904) (lf 6494019610548032061466) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3277077)) (node (node (lf 1269787) (lf 94566053494828) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 1035951067651424352) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701911) (lf 101166479114282) (lf 69825498701911) (lf 69825498701911)) (lf 13422878792)) (node (node (lf 123708011454623) (lf 8634085131775761973300) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 828743704692031500) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616135) (lf 104460987465790) (lf 61029942616135) (lf 61029942616135)) (lf 128652189450294))) (node (node (node (lf 9731907717) (lf 12482953274) (lf 9731907717) (lf 9731907717)) (node (lf 129205167022243) (lf 954865381355978810) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082885) (lf 7010528441314304147476) (lf 114912724082885) (lf 114912724082885)) (lf 8121147447)) (node (node (lf 9731940489) (lf 864776894657511452) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 8855473095452583051340) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 855785095008075808) (lf 1744981) (lf 1744981)) (lf 3211559)) (node (node (lf 8043618171440365453450) (lf 1008900880974135340) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1144019871287689390) (lf 1144040757646000230) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144036915530023070) (lf 972886382974910512) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 15301959780)) (node (node (lf 11476967587) (lf 102262634922038) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 6272586616372495335436) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 999917877820375110) (lf 66528037642343) (lf 66528037642343)) (lf 112159515148364))))) (node (node (node (node (node (lf 155653) (lf 1035944471856726100) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1080969471201902646) (lf 1351717) (lf 1351717)) (node (lf 113812943986883) (lf 7453178237092054122508) (lf 113812943986883) (lf 113812943986883)) (node (lf 66527500738633) (lf 999917878491463760) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 106507) (lf 128655746220096) (lf 106507) (lf 106507)) (node (lf 8633913991695749628042) (lf 1026922977675739194) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14027432133) (lf 855785094202769428) (lf 14027432133) (lf 14027432133)) (lf 7986667575)) (node (node (lf 11879456905) (lf 1035913683047727132) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 1144026463994839116) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 8191210140623480274976) (lf 119311307530389) (lf 119311307530389)) (lf 3162411)) (node (node (lf 15944730714125) (lf 8634103141776224976940) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 6272523563778688778248) (lf 1581121) (lf 1581121)) (node (lf 6510215200) (lf 118759067861040) (lf 6510215200) (lf 6510215200)) (lf 16107266160))) (node (node (node (lf 1335431) (lf 123154631426144) (lf 1335431) (lf 1335431)) (node (lf 99517413499013) (lf 1053954470104891446) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 7453250294686092181516) (lf 57729796874309) (lf 57729796874309)) (lf 129207784521898)) (node (node (lf 95118293082253) (lf 131955623329876) (lf 95118293082253) (lf 95118293082253)) (node (lf 96768634421388) (lf 105561170034752) (lf 96768634421388) (lf 96768634421388)) (node (lf 14966989007) (lf 5903651740395191353366) (lf 14966989007) (lf 14966989007)) (lf 17114579134)) (node (node (lf 12013756563) (lf 9371900838335818137628) (lf 12013756563) (lf 12013756563)) (node (lf 101167217803412) (lf 8634112170965712289876) (lf 101167217803412) (lf 101167217803412)) (node (lf 1794139) (lf 855774096133701668) (lf 1794139) (lf 1794139)) (lf 3293511)) (node (node (lf 2214846487) (lf 1144013269854765108) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 8191210127429340741640) (lf 4765294659) (lf 4765294659)) (node (lf 7181459523) (lf 108864000081990) (lf 7181459523) (lf 7181459523)) (lf 85771236081692))) (node (node (node (lf 4630683653) (lf 10469965852) (lf 4630683653) (lf 4630683653)) (node (lf 12416508069) (lf 131948912230454) (lf 12416508069) (lf 12416508069)) (node (lf 972888033719779464) (lf 7674737324360576057356) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129454063665)) (node (node (lf 81605370723245044590002182) (lf 126459138850916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8634103157169387765832) (lf 12819226791) (lf 12819226791)) (node (lf 132505178579145) (lf 999917874599149590) (lf 132505178579145) (lf 132505178579145)) (lf 3244301)) (node (node (lf 954848892909928580) (lf 7822230229749414133804) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 32438948806682) (lf 1144046255204073558) (lf 32438948806682) (lf 32438948806682)) (node (lf 1843413) (lf 891803992664358950) (lf 1843413) (lf 1843413)) (lf 3342703)) (node (node (lf 12819095703) (lf 8634031088580233429044) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 118756383457288) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731139018789) (lf 7674737351848366751806) (lf 57731139018789) (lf 57731139018789)) (lf 1053941278180196404))) (node (node (node (lf 581639) (lf 12080578612) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 126451891093558) (lf 58827831877675) (lf 58827831877675)) (node (lf 8634058123378647646346) (lf 7453178241490100633620) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2023651)) (node (node (lf 1187857) (lf 7822194192156302082076) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 1053954470104973388) (lf 132504104607917) (lf 132504104607917)) (node (lf 5704933443) (lf 7305793443383040573466) (lf 5704933443) (lf 5704933443)) (lf 3162395)) (node (node (lf 102815008792731) (lf 864785694508711980) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823216672815) (lf 1035953266674679908) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 855777395071238186) (lf 69825364451407) (lf 69825364451407)) (lf 14227767307)) (node (node (lf 864779649745649808) (lf 1026919679140855860) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377215173) (lf 7674512144379207122956) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 972888583340376132) (lf 127008828350631) (lf 127008828350631)) (lf 981886982677020730)))) (node (node (node (node (lf 286731) (lf 116557561659476) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 954873077803057206) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 927851487757353094) (lf 7305631306099873546252) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13282196226605860028488) (lf 122060287098974) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1155211) (lf 112163608428616) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 1053944575440011322) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 972885281584218132) (lf 1695823) (lf 1695823)) (lf 8121139304)) (node (node (lf 14027202705) (lf 7822284264148849655836) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 1053958868151484500) (lf 1482805) (lf 1482805)) (node (lf 14564368533) (lf 8191237162221244547104) (lf 14564368533) (lf 14564368533)) (lf 3211569)) (node (node (lf 15944663597068) (lf 1080958476622889004) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738289045536) (lf 972858892499451912) (lf 35738289045536) (lf 35738289045536)) (node (lf 123710025179297) (lf 999903583229689918) (lf 123710025179297) (lf 123710025179297)) (lf 1138808))) (node (node (node (lf 1597579) (lf 1053968765970890854) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 981901273039798326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 7010555458514021908492) (lf 114912455614661) (lf 114912455614661)) (lf 69826572574823)) (node (node (lf 112711552835717) (lf 16107044950) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 1026926276210622528) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 6494019608349008805910) (lf 1712209) (lf 1712209)) (lf 3227907)) (node (node (lf 29139004465171) (lf 8412724189696705167388) (lf 29139004465171) (lf 29139004465171)) (node (lf 65425170161687) (lf 9371999948313946046548) (lf 65425170161687) (lf 65425170161687)) (node (lf 51683154083866) (lf 999917875538673700) (lf 51683154083866) (lf 51683154083866)) (lf 3178833)) (node (node (lf 4228112411) (lf 900818889574252596) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 972885280778911752) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 114361558171728) (lf 15369789635) (lf 15369789635)) (lf 1035922481624170540))) (node (node (node (lf 11074084997) (lf 112161729380396) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 1035947767908483126) (lf 12416508041) (lf 12416508041)) (node (lf 58829174317131) (lf 118756651892748) (lf 58829174317131) (lf 58829174317131)) (lf 1974480)) (node (node (lf 1433745) (lf 139653278580836) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 8855473093253559795784) (lf 62126769446929) (lf 62126769446929)) (node (lf 123709085524113) (lf 7010483408616565243930) (lf 123709085524113) (lf 123709085524113)) (lf 3244303)) (node (node (lf 10256632915856606773254) (lf 864785690750533676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 104466155454634) (lf 8855473103149164445786) (lf 104466155454634) (lf 104466155454634)) (node (lf 1745053) (lf 7010555475006696325162) (lf 1745053) (lf 1745053)) (lf 1105931)) (node (node (lf 1318945) (lf 1008905279020646452) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 5534689831825006821388) (lf 55531042054213) (lf 55531042054213)) (node (lf 57181383196708) (lf 972888582937722942) (lf 57181383196708) (lf 57181383196708)) (lf 109955995058187))) (node (node (node (lf 1630343) (lf 704566) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 139646433427510) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535388921869) (lf 7453205263087864905748) (lf 44535388921869) (lf 44535388921869)) (lf 1859763)) (node (node (lf 5435957261) (lf 7527082315773431414812) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607889) (lf 981896877006602316) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107586579) (lf 118757591416858) (lf 6107586579) (lf 6107586579)) (lf 3178785)) (node (node (lf 102815008776339) (lf 918828890037256236) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405471) (lf 9371999957110039068772) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202833862815) (lf 999917875941326890) (lf 140202833862815) (lf 140202833862815)) (lf 14630838362)) (node (node (lf 1008911880453079184) (lf 9371981916323250487348) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182341) (lf 666609718046916620) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008761233574) (lf 999917877686157380) (lf 127008761233574) (lf 127008761233574)) (lf 1080966174479351866)))) (node (node (node (node (lf 548899) (lf 119854821228551) (lf 548899) (lf 548899)) (node (lf 15369281699) (lf 1053952271081603126) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177349128326) (lf 720652913172807692) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 60480320979018)) (node (node (lf 1155085) (lf 126457259802696) (lf 1155085) (lf 1155085)) (node (lf 26391299260428) (lf 7822338327135587500096) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449747535) (lf 8191246162823429537812) (lf 7449747535) (lf 7449747535)) (lf 69826438225983)) (node (node (lf 1812111379) (lf 8412634117704157593628) (lf 1812111379) (lf 1812111379)) (node (lf 3557064724) (lf 9371927890719907987540) (lf 3557064724) (lf 3557064724)) (node (lf 52232641372183) (lf 999917875270238240) (lf 52232641372183) (lf 52232641372183)) (lf 3162431)) (node (node (lf 86322065875085) (lf 900818886352879668) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691323553) (lf 972870987127537672) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101206689) (lf 909834889216999492) (lf 15101206689) (lf 15101206689)) (lf 864776899690758172))) (node (node (node (lf 7158066364012550996100) (lf 128652189565034) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1053958868151468086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614601) (lf 936849886958714892) (lf 114912455614601) (lf 114912455614601)) (lf 110621361578709332567834670)) (node (node (lf 7527046280383705464964) (lf 14630715482) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 1053947873974894656) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192777) (lf 7305793441184017317910) (lf 62128917192777) (lf 62128917192777)) (lf 3178761)) (node (node (lf 10182836931262867980292) (lf 1026906485001322524) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 531458844581478422) (lf 119854821228630) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 122610245066955) (lf 118759605190694) (lf 122610245066955) (lf 122610245066955)) (lf 3244383)) (node (node (lf 6375858207) (lf 8633995059783214399540) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 7674737322161552801800) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 12348932200) (lf 15504007331) (lf 15504007331)) (lf 94567329103916))) (node (node (node (lf 13221601413) (lf 125355869110316) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 123153356161078) (lf 12416589961) (lf 12416589961)) (node (lf 129206509478091) (lf 6272568606372032331796) (lf 129206509478091) (lf 129206509478091)) (lf 16174940336)) (node (node (lf 1695883) (lf 131957099724906) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 1080973869785677896) (lf 11879702701) (lf 11879702701)) (node (lf 8265082710607389065360) (lf 6272631660065350516762) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3178773)) (node (node (lf 86871553228934) (lf 94563771793452) (lf 86871553228934) (lf 86871553228934)) (node (lf 1564735) (lf 1144034160576233562) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 792727000287936554) (lf 53332690034775) (lf 53332690034775)) (lf 12080734260)) (node (node (lf 10625612834976808796176) (lf 98964100268084) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681079912863791333380) (lf 6124985642184786214924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 125909249589412) (lf 999917877283504190) (lf 125909249589412) (lf 125909249589412)) (lf 5771804683))) (node (node (node (lf 9740205138888510980100) (lf 983094) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 864793391090106426) (lf 129205167038635) (lf 129205167038635)) (node (lf 43985633099788) (lf 6272640663966070390804) (lf 43985633099788) (lf 43985633099788)) (lf 8523817079)) (node (node (lf 3288604689) (lf 8633886960198017777692) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 8634103159368411021388) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 7305676353091263610912) (lf 14698569923) (lf 14698569923)) (lf 3195173)) (node (node (lf 6862900449933387776138) (lf 8634031084182186917932) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866543) (lf 1053968764695822438) (lf 140200551866543) (lf 140200551866543)) (node (lf 1008928926708908190) (lf 972881984928333872) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 15033171979)) (node (node (lf 2885984291) (lf 954865381221548086) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 7305586270103599759372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129454243941) (lf 972891882009526342) (lf 62129454243941) (lf 62129454243941)) (lf 1144019867797536832)))) (node (node (node (node (lf 1204357) (lf 1035951068658057312) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 112155958018102) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 6272640659568023879692) (lf 40136939708425) (lf 40136939708425)) (lf 15772434634)) (node (node (lf 80999653353768227677749252) (lf 131955086458956) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634470564) (lf 954868682172563520) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449731143) (lf 936830093333495828) (lf 7449731143) (lf 7449731143)) (lf 69826371108926)) (node (node (lf 12013707411) (lf 8412670146501176623132) (lf 12013707411) (lf 12013707411)) (node (lf 101716973625493) (lf 8634103163766457532500) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034163412) (lf 7010555471708161441828) (lf 15034163412) (lf 15034163412)) (lf 3162439)) (node (node (lf 10537312397) (lf 981883680853508148) (lf 10537312397) (lf 10537312397)) (node (lf 106115624206496) (lf 101164197412872) (lf 106115624206496) (lf 106115624206496)) (node (lf 6913040483) (lf 936857586492899398) (lf 6913040483) (lf 6913040483)) (lf 981870490002604060))) (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 119852807929910) (lf 15503515811) (lf 15503515811)) (node (lf 119311039013001) (lf 7305766414088694906892) (lf 119311039013001) (lf 119311039013001)) (lf 1974385)) (node (node (lf 385041) (lf 128657893703776) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 954873080219074632) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595533) (lf 972886381230080022) (lf 132505178595533) (lf 132505178595533)) (lf 3293449)) (node (node (lf 99516339626117) (lf 1035913684256079900) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576050203) (lf 1053968763756265558) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843419) (lf 855775195645329446) (lf 1843419) (lf 1843419)) (lf 3162479)) (node (node (lf 14966595743) (lf 954862082821095476) (lf 14966595743) (lf 14966595743)) (node (lf 8338874188302428700867) (lf 972888579313844232) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 8191237178713918963774) (lf 1876069) (lf 1876069)) (lf 954862086377865268))) (node (node (node (lf 1105927) (lf 116560312827956) (lf 1105927) (lf 1105927)) (node (lf 101166211170440) (lf 125352379449398) (lf 101166211170440) (lf 101166211170440)) (node (lf 129207314768067) (lf 6272586620770541846548) (lf 129207314768067) (lf 129207314768067)) (lf 811091)) (node (node (lf 1433759) (lf 139654083887216) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 8855392030659290234956) (lf 12953460909) (lf 12953460909)) (node (lf 8855446076609772716176) (lf 7010528444612839030810) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3162391)) (node (node (lf 50031738724379) (lf 1144008871808253996) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956087) (lf 1053965466160939104) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001951) (lf 7231979454286396899370) (lf 53332690001951) (lf 53332690001951)) (lf 13422911560)) (node (node (lf 106113677893777) (lf 1008905280631341108) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571876035) (lf 7010429357724455305228) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616103) (lf 7674737355146901635140) (lf 61029942616103) (lf 61029942616103)) (lf 9329115190))) (node (node (node (lf 13490004101) (lf 125356808634426) (lf 13490004101) (lf 13490004101)) (node (lf 6862972516324592599178) (lf 954865383637680186) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432139) (lf 7453250299084138692628) (lf 14027432139) (lf 14027432139)) (lf 8523800679)) (node (node (lf 10805715085) (lf 918820090991263772) (lf 10805715085) (lf 10805715085)) (node (lf 3691405347) (lf 1035940072535146572) (lf 3691405347) (lf 3691405347)) (node (lf 5704925252) (lf 891813892027105312) (lf 5704925252) (lf 5704925252)) (lf 3227943)) (node (node (lf 8043618172539877081226) (lf 1053936877918928940) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019871287689374) (lf 1080992561483350122) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843297) (lf 891809490222497840) (lf 1843297) (lf 1843297)) (lf 15436144742)) (node (node (lf 11476983971) (lf 954868679756480566) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 6493947545257412608012) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 118760544206918) (lf 62129454243913) (lf 62129454243913)) (lf 981901276328181844))))) (node (node (node (node (node (lf 286725) (lf 1080980468130512980) (lf 286725) (lf 286725)) (node (lf 29140078338083) (lf 105561169854518) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007083520195) (lf 972862191302819852) (lf 127007083520195) (lf 127007083520195)) (node (lf 66528037642313) (lf 118761215295568) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 221195) (lf 131954281152576) (lf 221195) (lf 221195)) (node (lf 1417261) (lf 9371972912422530613306) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 909828289731313684) (lf 114912724033677) (lf 114912724033677)) (lf 17114783975)) (node (node (lf 14026940553) (lf 1144000075715231772) (lf 14026940553) (lf 14026940553)) (node (lf 12550824099) (lf 1008922871206690900) (lf 12550824099) (lf 12550824099)) (node (lf 14295916693) (lf 855771897110446112) (lf 14295916693) (lf 14295916693)) (lf 3195179)) (node (node (lf 18143888187405) (lf 1026915281094344748) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356162593) (lf 7231790284410349322248) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101321433) (lf 882809992917844030) (lf 15101321433) (lf 15101321433)) (lf 983047))) (node (node (node (lf 1597575) (lf 1035953267681312868) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 112158239719478) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 7674611223571009454092) (lf 44535120437257) (lf 44535120437257)) (lf 62129856929895)) (node (node (lf 112710479126669) (lf 14228062292) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 981890279936835648) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 6272586621870053474326) (lf 13893198023) (lf 13893198023)) (lf 3162371)) (node (node (lf 14161240211) (lf 1026906483659030556) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 8855473099850629562452) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 855774096536354852) (lf 52232909840411) (lf 52232909840411)) (lf 3342663)) (node (node (lf 4228128799) (lf 8412580087702768582708) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 855758702970912776) (lf 5033730115) (lf 5033730115)) (node (lf 7181459491) (lf 936859785516154954) (lf 7181459491) (lf 7181459491)) (lf 810742500255236140))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (node (lf 11208532105) (lf 8053768246) (lf 11208532105) (lf 11208532105)) (node (lf 972891882211819656) (lf 972886380558991372) (lf 972891882211819656) (lf 972891882211819656)) (lf 62129789796432)) (node (node (lf 1187979) (lf 128658162139236) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 8855464086054305038408) (lf 1450033) (lf 1450033)) (node (lf 114912724066449) (lf 118757322981398) (lf 114912724066449) (lf 114912724066449)) (lf 3260685)) (node (node (lf 954862087519248530) (lf 8633886968994110799916) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015911276715) (lf 139646433427542) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843405) (lf 972888581327110182) (lf 1843405) (lf 1843405)) (lf 3252619)) (node (node (lf 14966579351) (lf 8855392017465150701620) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 118756383506440) (lf 46734412161093) (lf 46734412161093)) (node (lf 57181383442500) (lf 972886383914434622) (lf 57181383442500) (lf 57181383442500)) (lf 1080962875944468532))) (node (node (node (lf 1122439) (lf 12482723894) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 1144040757645852726) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8634058124478159274122) (lf 972862191839690772) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023635)) (node (node (lf 1140957193) (lf 8412490002516081475612) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 1080976068271849548) (lf 12953460881) (lf 12953460881)) (node (lf 5704933395) (lf 7674737332057157451802) (lf 5704933395) (lf 5704933395)) (lf 3195163)) (node (node (lf 102814874558611) (lf 9371810775139363586092) (lf 102814874558611) (lf 102814874558611)) (node (lf 96114251527134608856825886) (lf 9371981942711529554020) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 69825364451359) (lf 7674737340853250474026) (lf 69825364451359) (lf 69825364451359)) (lf 14228217940)) (node (node (lf 1008894837821505680) (lf 9371972909123995729972) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 117111478853765) (lf 972858892767887372) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805189808295) (lf 972891881875308612) (lf 135805189808295) (lf 135805189808295)) (lf 1026922978950807610)))) (node (node (node (node (lf 548875) (lf 123154362794070) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 109956934729782) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 7453205258689818394636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925227) (lf 14496415848) (lf 1925227) (lf 1925227))) (node (node (lf 1269899) (lf 116561655005256) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 1080966173204283450) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 882786897804951572) (lf 5436465227) (lf 5436465227)) (lf 991350)) (node (node (lf 7674638256168252833928) (lf 8412580074508629049372) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3557179428) (lf 116556286312532) (lf 3557179428) (lf 3557179428)) (node (lf 119311307415701) (lf 7674737335355692335136) (lf 119311307415701) (lf 119311307415701)) (lf 3244337)) (node (node (lf 17594132365324) (lf 9372026947921477763116) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362469408) (lf 8191020976244990836744) (lf 4362469408) (lf 4362469408)) (node (lf 123710025113761) (lf 104465953521726) (lf 123710025113761) (lf 123710025113761)) (lf 17046790270))) (node (node (node (lf 1335443) (lf 126451891093511) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1008922871206674486) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 792710507210866700) (lf 119310502125765) (lf 119310502125765)) (lf 69826438324327)) (node (node (lf 112711552966797) (lf 983126) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 9371972915721065496640) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 118759605059606) (lf 53331750395977) (lf 53331750395977)) (lf 3252619)) (node (node (lf 46732801122323) (lf 8486529180390187106332) (lf 46732801122323) (lf 46732801122323)) (node (lf 279253416822489110) (lf 1080980466855444564) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 51683154018330) (lf 118758262505508) (lf 51683154018330) (lf 51683154018330)) (lf 3244369)) (node (node (lf 6375596059) (lf 7822338320538517733428) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 8191237149027105013768) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 122060287705182) (lf 15369789603) (lf 15369789603)) (lf 1053936880133685292))) (node (node (node (lf 13221568645) (lf 11543429164) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 119854821228598) (lf 12416589989) (lf 12416589989)) (node (lf 58829979623499) (lf 999876090070286348) (lf 58829979623499) (lf 58829979623499)) (lf 1974448)) (node (node (lf 1695889) (lf 128658296356966) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 1035937873511891016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132505178546321) (lf 7305631313796454940698) (lf 132505178546321) (lf 132505178546321)) (lf 3260687)) (node (node (lf 10256777031044682629126) (lf 900814488306368556) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104466155454618) (lf 1035947769116541018) (lf 104466155454618) (lf 104466155454618)) (node (lf 1679517) (lf 7305703380186586021930) (lf 1679517) (lf 1679517)) (lf 10469212171)) (node (node (lf 53330676293663) (lf 1026919677798563892) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 5682263784414951669772) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369781444) (lf 909831585313407038) (lf 15369781444) (lf 15369781444)) (lf 112155286749191))) (node (node (node (lf 1122313) (lf 15301640246) (lf 1122313) (lf 1122313)) (node (lf 129204361732267) (lf 7822284280641524072506) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 972865490374623252) (lf 42336231399437) (lf 42336231399437)) (lf 1728691)) (node (node (lf 2214731785) (lf 7822230220953321111580) (lf 2214731785) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 8634085144969901506636) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698586323) (lf 999883786651680794) (lf 14698586323) (lf 14698586323)) (lf 3244321)) (node (node (lf 120407194820755) (lf 9371864818334892130348) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117051) (lf 1080989262948466788) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612367) (lf 118758665158698) (lf 140202699612367) (lf 140202699612367)) (lf 14630469643)) (node (node (lf 1008911880453062800) (lf 1053941276905127988) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670172896167502018) (lf 5682272791614206427148) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108012517094375590) (lf 118760409989188) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1026926277485690944)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119854821228555) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 109959216431158) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 7010501415318493364236) (lf 1646665) (lf 1646665)) (lf 60480320978986)) (node (node (lf 42334217707533) (lf 131954818023496) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318390292645) (lf 918839885153534016) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 891794097059708948) (lf 5302214727) (lf 5302214727)) (lf 69826908110942)) (node (node (lf 1812127763) (lf 8633995046589074866204) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740197) (lf 8634085149367948017748) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709622493385) (lf 118757994070048) (lf 123709622493385) (lf 123709622493385)) (lf 3244351)) (node (node (lf 10537361557) (lf 918833285130797108) (lf 10537361557) (lf 10537361557)) (node (lf 106115288670369) (lf 891813890416492552) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709622460577) (lf 936856486981271620) (lf 123709622460577) (lf 123709622460577)) (lf 900805696709787676))) (node (node (node (lf 1089541) (lf 131950724448368) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 1080980466318344246) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119310502125705) (lf 118759604977676) (lf 119310502125705) (lf 119310502125705)) (lf 110620845065368920025317422)) (node (node (lf 7527046286980976582794) (lf 139652607492186) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 1080969471739166784) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 972885281718435862) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3211529)) (node (node (lf 10182981046450943836164) (lf 9371972895929856196636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953526453) (lf 123153356161110) (lf 12953526453) (lf 12953526453)) (node (lf 122610245066907) (lf 101166210678822) (lf 122610245066907) (lf 122610245066907)) (lf 3318163)) (node (node (lf 10805829787) (lf 8855355988668131672116) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 972886380290555912) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7305793463174249873470) (lf 15772442819) (lf 15772442819)) (lf 900818890849321012))) (node (node (node (lf 11074183301) (lf 131952938975276) (lf 11074183301) (lf 11074183301)) (node (lf 828759099600830600) (lf 1144037459110920246) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129206375243971) (lf 7010438369321756573716) (lf 129206375243971) (lf 129206375243971)) (lf 974947)) (node (node (lf 1302663) (lf 15704457322) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 1144024264971583560) (lf 12953460911) (lf 12953460911)) (node (lf 8855378520966094717072) (lf 6493992588950267789338) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3195157)) (node (node (lf 10134634630) (lf 1035922479140749356) (lf 10134634630) (lf 10134634630)) (node (lf 35738356244535) (lf 8634103170363527299168) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701915) (lf 936849888971980842) (lf 69825498701915) (lf 69825498701915)) (lf 1138742)) (node (node (lf 10625756950164884652048) (lf 981883682867068980) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 97926681115941660810297348) (lf 6272559594774731063308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369535652) (lf 118760007335998) (lf 15369535652) (lf 15369535652)) (lf 9328836662))) (node (node (node (lf 1188989884648439812) (lf 17046683702) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 129204361715875) (lf 900822188109135930) (lf 129204361715875) (lf 129204361715875)) (node (lf 42336164282380) (lf 6494019607249497178132) (lf 42336164282380) (lf 42336164282380)) (lf 8121147495)) (node (node (lf 5436088337) (lf 9371756723147742019612) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 8855464088253328293964) (lf 3557187619) (lf 3557187619)) (node (lf 14698569875) (lf 7305703374689027883040) (lf 14698569875) (lf 14698569875)) (lf 3227941)) (node (node (lf 8043492070650799079562) (lf 954857687056285740) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200551866527) (lf 1080990362460094566) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144037465621479582) (lf 855780693203468336) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 15033524320)) (node (node (lf 2886000675) (lf 1026922976333217846) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 6051225687487578062860) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66527500755045) (lf 8191291226307494019142) (lf 66527500755045) (lf 66527500755045)) (lf 109959216431111)))) (node (node (node (node (lf 1335429) (lf 123153356161031) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 981896874993221686) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874311) (lf 7305658327697637818380) (lf 57729796874311) (lf 57729796874311)) (lf 15772434602)) (node (node (lf 81000833945388945089052676) (lf 13691191372) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 792728653582860428) (lf 9371900858127027437632) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 999917874464931860) (lf 7449862223) (lf 7449862223)) (lf 17114775774)) (node (node (lf 14161191059) (lf 8486457122796149047324) (lf 14161191059) (lf 14161191059)) (node (lf 101167217918116) (lf 8855464092651374805076) (lf 101167217918116) (lf 101167217918116)) (node (lf 14564360392) (lf 792723701350400036) (lf 14564360392) (lf 14564360392)) (lf 3211591)) (node (node (lf 720662262378037388) (lf 1008905279020384308) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 869299194036617376) (lf 7231979435594699227144) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7181475939) (lf 118760544862278) (lf 7181475939) (lf 7181475939)) (lf 1026906486276390940))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (node (lf 15503581351) (lf 123151745466422) (lf 15503581351) (lf 15503581351)) (node (lf 972891882211819716) (lf 972881982512414732) (lf 972891882211819716) (lf 972891882211819716)) (lf 62129856913489)) (node (node (lf 647185) (lf 131956428636256) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 981894677983346760) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 8191246163922941165590) (lf 123709085573321) (lf 123709085573321)) (lf 3326217)) (node (node (lf 117110136348821) (lf 1053928082765594652) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088820293674) (lf 126451891093590) (lf 34088820293674) (lf 34088820293674)) (node (lf 1794261) (lf 7305793449980110340134) (lf 1794261) (lf 1794261)) (lf 3244399)) (node (node (lf 10671579287) (lf 8265096207105371308084) (lf 10671579287) (lf 10671579287)) (node (lf 1613893) (lf 972891877848776712) (lf 1613893) (lf 1613893)) (node (lf 57731139264581) (lf 882809987549134910) (lf 57731139264581) (lf 57731139264581)) (lf 981883684142137396))) (node (node (node (lf 73735) (lf 119858847760436) (lf 73735) (lf 73735)) (node (lf 101166882275464) (lf 1144039658134208566) (lf 101166882275464) (lf 101166882275464)) (node (lf 8043708269824413548682) (lf 6493947549655459119124) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 811059)) (node (node (lf 1695903) (lf 17046683768) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 954875279242330188) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 792718203792261146) (lf 1728595) (lf 1728595)) (lf 3227927)) (node (node (lf 85231410240267290920763402) (lf 7084387488397454164012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956063) (lf 1080987063925211232) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701855) (lf 7305766430581369323562) (lf 69825498701855) (lf 69825498701855)) (lf 13691314252)) (node (node (lf 123705863938193) (lf 8486529193584326639668) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 7231790286609372577804) (lf 117111747289283) (lf 117111747289283)) (node (lf 65427989127239) (lf 972886384317087812) (lf 65427989127239) (lf 65427989127239)) (lf 139647305891894))) (node (node (node (lf 13490069641) (lf 12483231802) (lf 13490069641) (lf 13490069641)) (node (lf 8633859947400709554314) (lf 9371900854828492554298) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724082829) (lf 828759098391920660) (lf 114912724082829) (lf 114912724082829)) (lf 8523800663)) (node (node (lf 11879456909) (lf 954848888547098652) (lf 11879456909) (lf 11879456909)) (node (lf 3691405331) (lf 1053954471044661324) (lf 3691405331) (lf 3691405331)) (node (lf 5704925204) (lf 118759605141536) (lf 5704925204) (lf 5704925204)) (lf 3260711)) (node (node (lf 1286173) (lf 94566053756972) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751483038) (lf 1144042956669255786) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332689952801) (lf 972891880533131312) (lf 53332689952801) (lf 53332689952801)) (lf 15435874315)) (node (node (lf 12013887651) (lf 105558888153142) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 828747003226963980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 999907975907491910) (lf 66527500755017) (lf 66527500755017)) (lf 1008922871206674439))))) (node (node (node (node (node (lf 548869) (lf 116556286296071) (lf 548869) (lf 548869)) (node (lf 29140078338053) (lf 1144019866924613686) (lf 29140078338053) (lf 29140078338053)) (node (lf 127007486189767) (lf 6272613637970259607564) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282160193960349040712) (lf 118761215344720) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 352267) (lf 12885884992) (lf 352267) (lf 352267)) (node (lf 26941055131685) (lf 1035930176930496570) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027432077) (lf 855765300040679444) (lf 14027432077) (lf 14027432077)) (lf 17047675110)) (node (node (lf 11879587985) (lf 7084387479601361141788) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 1026937269984608340) (lf 12550824083) (lf 12550824083)) (node (lf 117112149942421) (lf 7305793446681575456800) (lf 117112149942421) (lf 117112149942421)) (lf 3244331)) (node (node (lf 17594132414484) (lf 1035922480349102124) (lf 17594132414484) (lf 17594132414484)) (node (lf 4362584112) (lf 7305577260705321746440) (lf 4362584112) (lf 4362584112)) (node (lf 15101321425) (lf 936853188446388286) (lf 15101321425) (lf 15101321425)) (lf 1106040))) (node (node (node (lf 1204363) (lf 125353386246244) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 1144026463994478646) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 765688909446594572) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574827)) (node (node (lf 112711552868493) (lf 14630469718) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 1008911877701107776) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 7305631311597431685142) (lf 14966972619) (lf 14966972619)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 1053928081825906716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680279) (lf 1035944470581657684) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 7674737337554715590692) (lf 50033349713947) (lf 50033349713947)) (lf 3195211)) (node (node (lf 6375612447) (lf 8633941016587685855284) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 7305793433487435923464) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 111063023288394) (lf 15504023779) (lf 15504023779)) (lf 864785695783780396))) (node (node (node (lf 9463472261) (lf 11543167020) (lf 9463472261) (lf 9463472261)) (node (lf 12416589991) (lf 139646433148982) (lf 12416589991) (lf 12416589991)) (node (lf 972891882211803272) (lf 891789699013197836) (lf 972891882211803272) (lf 972891882211803272)) (lf 62129789796400)) (node (node (lf 1187975) (lf 131956697071716) (lf 1187975) (lf 1187975)) (node (lf 35737416605713) (lf 1026930674257133640) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178579089) (lf 6125039693076896153626) (lf 132505178579089) (lf 132505178579089)) (lf 3162383)) (node (node (lf 954862087049461892) (lf 810742498980167724) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105015911276699) (lf 1008926171352268890) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843357) (lf 999917875672891430) (lf 1843357) (lf 1843357)) (lf 3187075)) (node (node (lf 14966841503) (lf 954862085102796852) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 999873891047030792) (lf 55530505183301) (lf 55530505183301)) (node (lf 57181383442468) (lf 891817186803892286) (lf 57181383442468) (lf 57181383442468)) (lf 105562444922934))) (node (node (node (lf 1237127) (lf 12885426230) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 128650914381878) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 6272613642368306118676) (lf 1679437) (lf 1679437)) (lf 2023603)) (node (node (lf 2214731789) (lf 8633850931400998748188) (lf 2214731789) (lf 2214731789)) (node (lf 16174817457) (lf 112158239801420) (lf 16174817457) (lf 16174817457)) (node (lf 6107619411) (lf 891797395594592282) (lf 6107619411) (lf 6107619411)) (lf 3244315)) (node (node (lf 120407060603027) (lf 900814491527741484) (lf 120407060603027) (lf 120407060603027)) (node (lf 96114251522628260181950494) (lf 8855491123045232099428) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658223678075989245982) (lf 7674755355251759988778) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 1106006)) (node (node (lf 1008911880453079196) (lf 8634112153373526245428) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 125907571875973) (lf 8191020978444014092300) (lf 125907571875973) (lf 125907571875973)) (node (lf 135255434215622) (lf 8191291225207982391364) (lf 135255434215622) (lf 135255434215622)) (lf 1035930178205564986)))) (node (node (node (node (lf 286739) (lf 1035947770391609434) (lf 286739) (lf 286739)) (node (lf 10773348927598900822020) (lf 981894675969933366) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035937878814244998) (lf 972865489837752332) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61030076801099) (lf 122053173510238) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1400971) (lf 13422477384) (lf 1400971) (lf 1400971)) (node (lf 26391299309604) (lf 1144016568390189114) (lf 26391299309604) (lf 26391299309604)) (node (lf 5436465223) (lf 7674737328758622568468) (lf 5436465223) (lf 5436465223)) (lf 991336)) (node (node (lf 1204243) (lf 864776898415689756) (lf 1204243) (lf 1204243)) (node (lf 3557179412) (lf 8265123246295321624660) (lf 3557179412) (lf 3557179412)) (node (lf 14295802005) (lf 972886381901168672) (lf 14295802005) (lf 14295802005)) (lf 3309873)) (node (node (lf 88521223397525) (lf 1144008871808794668) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115691389105) (lf 666607518621007880) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101272273) (lf 104465953570878) (lf 15101272273) (lf 15101272273)) (lf 810733704162213916))) (node (node (node (lf 1597587) (lf 126452897874022) (lf 1597587) (lf 1597587)) (node (lf 56628540203047) (lf 1026937269984591926) (lf 56628540203047) (lf 56628540203047)) (node (lf 110514274869385) (lf 882806691430170636) (lf 110514274869385) (lf 110514274869385)) (lf 69826438324303)) (node (node (lf 6346382602072256233604) (lf 17046683734) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 1035933475465379904) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 101165136936982) (lf 62127843418185) (lf 62127843418185)) (lf 3260675)) (node (node (lf 46732801187861) (lf 8634103132980131954716) (lf 46732801187861) (lf 46732801187861)) (node (lf 531458844581576742) (lf 9372026969911710318676) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 50033282596890) (lf 6494019617145101828134) (lf 50033282596890) (lf 50033282596890)) (lf 3293521)) (node (node (lf 4228112407) (lf 8412634130898297126964) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 882780300735184904) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 14497022056) (lf 15772475619) (lf 15772475619)) (lf 1080958477897957420))) (node (node (node (lf 10000375941) (lf 119858310889516) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 1144034160575987766) (lf 11879620745) (lf 11879620745)) (node (lf 99740291233317385788735498) (lf 5682272796012252938260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16174940336)) (node (node (lf 1302667) (lf 131956831289446) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 8855491107652069310536) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 7453205266386399789082) (lf 132506252353681) (lf 132506252353681)) (lf 3293455)) (node (node (lf 84023517546408279781031942) (lf 918828887084285996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104466155389082) (lf 1053962167626055770) (lf 104466155389082) (lf 104466155389082)) (node (lf 1008926177527169180) (lf 7453277332776530870314) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 10470121500)) (node (node (lf 53330676293661) (lf 1053941275965440052) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412128261) (lf 5903624713299868942348) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369781412) (lf 972891881472655422) (lf 15369781412) (lf 15369781412)) (lf 112155286749195))) (node (node (node (lf 1188959098322862084) (lf 15435874358) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102815948431523) (lf 8412580091001303466042) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 6272631656766815633428) (lf 44535388872717) (lf 44535388872717)) (lf 135255098540210)) (node (node (lf 3288473609) (lf 8412526031313100505116) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 1008918474770874444) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 7305649331493499338784) (lf 14295916739) (lf 14295916739)) (lf 3277089)) (node (node (lf 120409073901723) (lf 954857684774584364) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117039) (lf 9372026978707803340900) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612319) (lf 118759605272624) (lf 140202699612319) (lf 140202699612319)) (lf 14630871130)) (node (node (lf 1335331) (lf 9371999930721760002100) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 6124994649384040972300) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135255433986214) (lf 999906876395864132) (lf 135255433986214) (lf 135255433986214)) (lf 1035933476740448320)))) (node (node (node (node (lf 1106053) (lf 119856096542810) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 1144024264971190326) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 7453223273088327909388) (lf 44535120453701) (lf 44535120453701)) (lf 58830449360938)) (node (node (lf 42333143932933) (lf 13422755912) (lf 42333143932933) (lf 42333143932933)) (node (lf 97318390292621) (lf 8412670166292385923136) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 972888580119150612) (lf 6375989323) (lf 6375989323)) (lf 69826908110910)) (node (node (lf 10134659219) (lf 8855355975473992138780) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 1008922872817385556) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159866671304) (lf 999887085186564128) (lf 123159866671304) (lf 123159866671304)) (lf 3350935)) (node (node (lf 88521223348365) (lf 954862082686631988) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272048) (lf 936849886690279432) (lf 106115624272048) (lf 106115624272048)) (node (lf 1013431976446263456) (lf 118760410644548) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 954848892238331932))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 116556286296118) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 999900281742016524) (lf 114912455598217) (lf 114912455598217)) (lf 110621361578709332567638062)) (node (node (lf 7527046286980775231620) (lf 125359358771296) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 1144019866925072448) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 882787997316579350) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3227913)) (node (node (lf 99516339626131) (lf 8634112140179386712092) (lf 99516339626131) (lf 99516339626131)) (node (lf 12886417588) (lf 1053967664244621398) (lf 12886417588) (lf 12886417588)) (node (lf 122610245001371) (lf 101166210727974) (lf 122610245001371) (lf 122610245001371)) (lf 3309929)) (node (node (lf 10805829783) (lf 918833288083767348) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 8191246156226359771144) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 7674728344649111994430) (lf 15772442787) (lf 15772442787)) (lf 918833289090400308))) (node (node (node (lf 13221666949) (lf 11543707692) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275492) (lf 1035953265466703926) (lf 101166882275492) (lf 101166882275492)) (node (lf 129207314784459) (lf 6051225691885624573972) (lf 129207314784459) (lf 129207314784459)) (lf 974931)) (node (node (lf 1433735) (lf 139653681234026) (lf 1433735) (lf 1433735)) (node (lf 16174686383) (lf 8265096220299510841420) (lf 16174686383) (lf 16174686383)) (node (lf 8855446076609906966672) (lf 6272640667264605274138) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3227925)) (node (node (lf 10604437638) (lf 1080958476085542956) (lf 10604437638) (lf 10604437638)) (node (lf 35738356244511) (lf 1026943868396666976) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034719) (lf 118759605223466) (lf 53332690034719) (lf 53332690034719)) (lf 12483387450)) (node (node (lf 10625756967207516225552) (lf 8412724202890844700724) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 112713432342723) (lf 6493920523659648335884) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 118760007385150) (lf 1892455) (lf 1892455)) (lf 125353654517814))) (node (node (node (lf 1188989885118226438) (lf 105565599039546) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 129205167055019) (lf 918836586618650682) (lf 129205167055019) (lf 129205167055019)) (node (lf 43985633050636) (lf 828755799856988180) (lf 43985633050636) (lf 43985633050636)) (lf 8121147479)) (node (node (lf 5436219409) (lf 837755296490635292) (lf 5436219409) (lf 5436219409)) (node (lf 3557187603) (lf 1026932873280389196) (lf 3557187603) (lf 3557187603)) (node (lf 981901281160872082) (lf 792721502327144480) (lf 981901281160872082) (lf 981901281160872082)) (lf 3162407)) (node (node (lf 8043618172539944263818) (lf 9371900847131911159852) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 9372026979807314968678) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1144037465621381278) (lf 7674737344151785357360) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 15301927012)) (node (node (lf 11208532131) (lf 1035930175722176566) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 6125012663782550487052) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 57731273498697) (lf 936857581124190278) (lf 57731273498697) (lf 57731273498697)) (lf 109959216431115)))) (node (node (node (node (lf 1597573) (lf 123154362990688) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 1008918473160097846) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 6494019602851450667020) (lf 44535120453641) (lf 44535120453641)) (lf 15772237994)) (node (node (lf 81000834017446539126980612) (lf 139651667968076) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 96768634470540) (lf 1026926274868330560) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027448523) (lf 118757188763668) (lf 14027448523) (lf 14027448523)) (lf 17114775742)) (node (node (lf 10403111059) (lf 8634031075386093895708) (lf 10403111059) (lf 10403111059)) (node (lf 101167217918100) (lf 1026937271326900308) (lf 101167217918100) (lf 101167217918100)) (node (lf 15034163400) (lf 7231979450987862016036) (lf 15034163400) (lf 15034163400)) (lf 3227975)) (node (node (lf 1302559) (lf 1026919677798301748) (lf 1302559) (lf 1302559)) (node (lf 106115221553312) (lf 7305766411889671651336) (lf 106115221553312) (lf 106115221553312)) (node (lf 6778806339) (lf 999907981276201030) (lf 6778806339) (lf 6778806339)) (lf 1035913685531148316))) (node (node (node (lf 1409392645) (lf 128653330300956) (lf 1409392645) (lf 1409392645)) (node (lf 1035923583015338118) (lf 125351037157430) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7969930299079227113608) (lf 855760901994168332) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856913457)) (node (node (lf 647199) (lf 15033368672) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1008916275747618888) (lf 11745452199) (lf 11745452199)) (node (lf 132505178595529) (lf 891795196571336726) (lf 132505178595529) (lf 132505178595529)) (lf 3178765)) (node (node (lf 117110136283269) (lf 1080949680529866780) (lf 117110136283269) (lf 117110136283269)) (node (lf 34088820293658) (lf 1144040757645852758) (lf 34088820293658) (lf 34088820293658)) (node (lf 1794253) (lf 7674737338654227218470) (lf 1794253) (lf 1794253)) (lf 3285391)) (node (node (lf 12819095707) (lf 8412670159695316156468) (lf 12819095707) (lf 12819095707)) (node (lf 42336097181763) (lf 936823496263729160) (lf 42336097181763) (lf 42336097181763)) (node (lf 57731139264549) (lf 882809987951788094) (lf 57731139264549) (lf 57731139264549)) (lf 1026919680415924276))) (node (node (node (lf 188423) (lf 128654940913716) (lf 188423) (lf 188423)) (node (lf 101166882259080) (lf 1053968763756265526) (lf 101166882259080) (lf 101166882259080)) (node (lf 8634004080183119200394) (lf 828747003763834900) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 679987)) (node (node (lf 1695919) (lf 6641602571436743295004) (lf 1695919) (lf 1695919)) (node (lf 16174686381) (lf 9371900864724097204300) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 118759605092378) (lf 5839167571) (lf 5839167571)) (lf 3277079)) (node (node (lf 85232590831888008332066826) (lf 9371783753541599313964) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 1144037459111116896) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 972881984525680682) (lf 52232909938767) (lf 52232909938767)) (lf 13691347020)) (node (node (lf 123708011454621) (lf 8634103146174271488052) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 7305577262904345001996) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 8191246189211708604484) (lf 57731273252903) (lf 57731273252903)) (lf 864793392365174842))) (node (node (node (lf 900799099506311300) (lf 139650460008506) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913991695816810634) (lf 981886981401952314) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13758980293) (lf 7010555462912068419604) (lf 13758980293) (lf 13758980293)) (lf 8523800631)) (node (node (lf 14026940557) (lf 85767678771228) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 9371999943915899535436) (lf 12550840499) (lf 12550840499)) (node (lf 46734747664404) (lf 7305766425083811184672) (lf 46734747664404) (lf 46734747664404)) (lf 3309863)) (node (node (lf 18143888236565) (lf 981879284820557868) (lf 18143888236565) (lf 18143888236565)) (node (lf 1144019871287591070) (lf 1144046255204139120) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6510329936) (lf 999917876343980080) (lf 6510329936) (lf 6510329936)) (lf 15436177510)) (node (node (lf 15235113123) (lf 1026926274868150326) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768226848774) (lf 7010456379322219577356) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642341) (lf 972891882277961802) (lf 66528037642341) (lf 66528037642341)) (lf 1008922871206674443))))))
set_option maxRecDepth 524288 in
private def p25444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x99e043826682bf02140af4161810a05821fec06307f9026e041809a87f7018c1fd440180c610021ffc06307fd08de0308236846b018411a414f80be053a0a6c05f0299052e02f814a813b020c04e46ab8e8a1aaa37ac7450de91b5e3a286d68e771d1c4ae46a58e8e1a9239cc7470e751c5e38b87428e6f1c5c39c47318e2e1cc239ac7350e811bce39a87368ddf1cfc37746a98e921aa2357c7490de5005635780148d571aac00a46a98d520052352c6a5002901be076805d00dd3a4e08a805f1d25136e04784da9cb7023c72d445d8122117205bc08b016d02ce04580b288bf024422f44638122118a11fc069047d0a0e047828284f7023c13d427d811e09f213fc08f04fd38960478e248503023c140440d80d6103203fc06500fd02c604580b0815f022c05740b5811602d20a9c06702a5388e0468e2282eb02340ba4173811a05ca0bcc08d02f1103e035840e882301ac2084e3d876238f20f6c04d03d9385e0348e1680df3b140374efd8b6a00ca77dc11702ab019c0aa4ea781de3a9a635cc6b030205fc5f04c6b981a060c63546dd855603cc1c282cc84d3021419d82b303ea09a438387450dba3b0e0d5806106523b0a77cc05d00dd104e03584128e2b3a7438a4ef78b1606ec2bb4ef59c9215da394c7170e511b8e3a386e29de7020c074828d0082026a778c11102953bbe01783f49ddb02340e08ee49c57013471546cd8cfe1982293c5270cc108ce030823281871b340614eeb82163ba625080e09dcf139c7134ee58216241e25180e091ef23dc1ad89069dc70b5c0704ee181be0e0236cc73f0db13b7e15e83809dbb190425a4edb8e361aca38ec6e50e39113e1d3844e8e3f1c7c06147278e921c9a363c08f05720382230c09108c101ce02e80c30d8e1d1c3598073000a3a0a74dc0c31d360532232c09108c93b6603482bb01c13b5e0d580851dad1bfe19486fe9daf04541948eac9dab183c3304ed38d061982768c6b70e0d3b3e077849506553b3639584b48da31b4406143678d260d9a4b2c0c30d8e1d1c35980728d5b01740a6444f8c22113a195c42100ba1ab2193c32b064e19824aec6c70185252e4ae896506c2252a741ce8304653b2602e8ec89d971adc386407780ba01da764c03b00dd3b1e02e8e7c9d43017401e842700e13a3e1c282d08dff017475087350dfe08c400780051d1d3a8602e86bb0dc23a8238fc71f04691c9608b81508dab1c5c39246c98d92030a099c03900ba03b40bf80710daa04ca762ceaf03a53b0e08a814a9d33139c2a9852a84cb021c1324299811603f414c8e988d9f1b3c0614ec18cfa3afe2ac86989d7b17d43454ebb832e0e7a75cc2f906c20cfa0cbc0fb032d1b5636a87490d693ade179833e8d6303e4358415180ce070c0a84eb585e60c32381c7470e053ace1c182d09d6307d42f082368df71d1437d4eaf8dda1ade3a286b69d4f01847534ead80be030c74d814e8e1703741c047058e0a1c2c1674e478092391a753c03900dd1b063a486c09cff39fc1674e9980a202ba73dc08700c207d475382670df21d24382471f9d321bea37bc0611d4d1ac60458047015d1a9e37b86ff0d4e1ac435987231cf51b2e36580c28d5b030c36386cb0d4e1ab4359871f1cf739ec0394eab8e8a1c7a754c6ff0e6a1c8a753c1f504653a960e1815780ce055a751c3a70a261002750c06f0006052a385c7490e153a7e048849f01c13a5e74b80c29d3b1d1436e4e9b8dba3a663a286ca9d2f1b34721814a8e1f1ac43874e7b800e0ff20cbc08b032e39ea36dc7470db53a5602f803b01da39f603780c31cfa1aca374c73f0dd13a2e74586f69d2706a40a54e918e8e1bda372c7490dc91c6e3a3871a82ef02340bb46df8dbe1cfc37e4e8f829601bc746c6db1d171d1c3594e898e921b5271dc0911c753a1e35886fe9d0b16743094e838dfe030c35886ce9d030b3473fc0c30e1239f63a386c69cf7013c0574e7981960e0273bc67b0d2d39d610f8af482f702340bd437b8ce61a2a1bcc37b01b60de2739c07d088139c633a85fd0d1139be0ad81869cdb19cc34c4e6b858a0e1a734c4df09f9399e33f86989ccb073c1c44e638956192a730c109073d397e17582d901c13976016802f0b71396e160827a89b70afc13e44d189a2033426d4e598cfe0d6c1974e5789be13ea72ac01b005e0fba729c34d06a2023c0fc82c104f939461b6834c9c9f15140f381e503720e5a718c3b11c612be604884a50762119257ac33506392bc65788af50be617fc57d4af5960217d457c4af195ee2bd42fc8af09c9b2ef420e8bb49c970b3c37b87470e111c4e3a387129c93033406e81e4881701ac2054e4780ca040403f4e458e42390e39f86de9c830bfc18e4e3f81a603640194e3d80d612942054e3b894e119271cc065021210ec03f4e37823a13da71ac1bb0ae507b60808065087201fa0f3c1ed0192079a719c4a309b138c604884a508b938be10f85d49c5302441d58e288aeb1284035842b075210322b8c57501ba15c2716c065094210cc2064e2b80ca041421b807e9c5311e424f845c9c4f11342944e2583f609ea265c44d0a5d12f625e84cb01c1388e09281749c4319e43464e1f89de13c40194e1d8d1a19641864e1b8592192270cc2f906aa0cf270bc1fb057e08fa70ac55309ce14a2709c2c9051d384625784b315dd) (q (ReplayFast.packedGroup 6 0x92c1af4b838116023c6a5828d18410d7e2eb81ab06be0d845c88c2317e2307c6138b8300be03bc614863f18292e462eb828d008232ac5c88d511a9e017c0728d531eae3054359860500e1305624c86390e6a1b3a5fdc3351d6a1d4a5f6c2850122022c00c808f0052098c5f6833b1856313c60a4bed84c60a140488019011e00a45fd8bed189f08ac78e87808fb30cd47f480cf018a009c00c81410fb20e541c881e50e9e313c62a8c5718b3150c6284c55804e00640a0808b02b60cec62c8bdb051231fa627c391072a1d5401380190282022c047808d18b6056c62a8c5917aa0a346274c5998b23142627cc4f18f231bc194824318e5316e5fc8ca519b2336c194828d19ae090c66947d98e9e1e2c19a8027003205043ee82630122023c30f87d898b314f43b74c57811602345e68289051631741268c568fe7022c04687f318111f6671087d898ab022c0478c1f030631d2615c28b050e30aa5fdc08b011a0a2c1438bfa982b30541448d1a8687098c1a14c538b3a171a603c2630fbb023c3ee8c070302060c6334c078fba022c0478bd502fe301a627cc53189e0e4462a4c518e9e1d4c0978764989f313c5e5818118a1314e629833b189d2fde2ce8263089a185a5fac08b004e00640468f4303392fb6045808f011a2fd4669828919a91fce3f98329189e328c0c28bec8fe7022c0468cc718b206145fb47dd8116023c0468bf91992061462d47c78fe61f741ac87c68fe70d541b087f28a6b125429a4ccb811e022c6654fe78122023c30f4ccb85b60a7a634c21705413026045808d17ff2ffc7f38c69030630225ffcbff19953fae2aa852a9fd3009c067815298c3138427e4bff98c206145ff4fe782fe06045ed4c0f8306303a7f2c05301653f8e3168e769fc3098c19e41fd83fa07fc3374fdf8cde07fc1a84fdd8aee032426b4fdb8216135a7ecc1151d353f5e04484970e753f5615981b30d953f4e0df834902e53f4608381b901c13f3e08381bb01c13f366cb84251b513f2e15c82951f9307e413d4fc7809601fa565c6030bfe2b2a562c5f90bfa17d45624fc58b3a17227e1cfbd01c202341a84fc188d611a45ee4fbf85920e1a684cd0907f503ee08480fb17c50cce247841f1a120ffa196c32d0cb20cca799c6110d89388e07280371c461634269817d1e6518de30886369f7b023c16080e09f77187457c4fb9822204545e64e9b80be3a6a768ced104c93ede1448fb583ea09927d9c05900653ec60f9828b04c9099e15381f3050e099a7d7c49b0bb20ff27d6c64105a13eae0de8fa9823e054a1fbc4a507ed3e9e0df834905820dda7d2c3491cb53e8e04c84769f4318547cfc35304c20d2a7cec6550d2918be0cc83988ac7158c31786949f37166c2e34f99842e0c720a4c11902e505160a4801b02893e5e31386969f2b0b041bf4f9381fe135a1fbc3b108190fb61f6801f07ed3e461d583ee9f1f19ac2e94f8d85fe0d427c5c65b09f53e2611283209f0f0b9c3264f85843e0c8a7c1c27306a13e062d4861a9eff0bbc187452d8aaa14b27bec6730d193dee173839e9ef313f47bbc6570d193dd62d685ab00653dce09e83209ee304bc0c54f6f843e0c727b6c2730c393dae2d485ce9ed309cc1a54f679cc611ca7b2c1f904f93d8e19a8e409ec302240438f5c9ebf19c43464189839e0622267c4a3099e03827aec59d0c2d3d6e270852e9eb301843918eab1d0e1b2c00582329eaf022424c873a9eab0ea4216840a9e5f014c0584e2382123cba29ac3a708423b6a0eec4a9036a388c29a81dd0ae53d4e0dd8109120d391602f85130e8e39140a74f51807a03bc21380709e9f16bc30d4edb87fa342676d8070981b30342378d089e9b011c0584e238a6a388a0d2c63d0bb218d2037c385034a01ba77ec1af0652052a362c28703e61b122dbc5b71df93d2e29185729e930af417643b3876a0ecc3374e8b9d1608ca761c3291d861b7c1184f47875a0fba7a2c4a108193d0e2a581469e8315140584f3f8aa6075279ec43500fd3cee35984910e753ce62c681ea9e6f16a42e64f35871e0dda799c46701393cc62cd85c89e5f16340f44f2d838e0dda795c36b01c13b9615e81c71dc93ca60a1814902360c72793c5af0c413c961d683f29e4700dc0c0806e9e4312a42094f1f8552176c31f86349e3b16a431046d78dae1b0a757ceaf03a93c5e2508f169e3712842054f1985e60cf278bc3a908153c5601883f0867f0be419f4e4b8552176c31f8e4b04653c4e289814e9d9b1cec76646d98db20052788c3a908253c3e19c83769e1b1adc0384f0b83d63c262a381e29e0f177c1d183fc9e0b12842094f038992194a382c4c30ca51b16153870504cd04860168121063e08aa35fc11503421afc36286e30dde05740e98f0186720e0c1bb4eff8d6e01da778ced11df13bae08481e49daf1adc77c4ecf8a8a07a21d6c3af075a19ba762cef91d1a3a4a758c2f106191c1e10586f50e0d3aa608484d29d4713841e284fa9d2b105428f4e8f9d520ff2741c0611d051c7e030871e9cf7022476746a780c61a9a727c1a31d290aae1558e8e889f0224227495d85663b5a3a4c0631d611d1e24b8ea28267044c09947458a9a393a3a1c1a31de11d060358eea8d5b068c356473f855e39ea03ac05d00e901c602e807082bb02140ae423180c208c204fc083013d) (ReplayFast.packedGroup 6 0x2e346f98d0f0afa1dc264cc0d5018e06640f24bb78042005c2a3854302852eb607782a90e763a6c35980031df12ea60358ba91922107c64c4ba980ca2e2a5c6c06b00ca367c5d64819883610846f64801976e367c6854585882a2e344008585103234a420f841b175237ac2c38de49bbf07d47414d9f8842107c7024d298b0a20640358c8d100216142c38d288def0abc37b4d2980d637e2685c06b191932260d786fe9033161440c8bb780d601945d6ce4d17852ea601280170a1e15141f74819900216142c38f228bdf2ed45d58419178516164008b8d082a01ac0328025002e17bc2c28589176e2f1c20c8819175920962868f048b0b17bc5c68065104a2ea45e3858510012ea620a8065004a005c20e841910322ea2412c5ef171a10540358065004a005c5d98825084620645d348258bde01940358bb88bdf17bc21387870ece203633b86888bdf2e3440085ef0b0a203240fc4291bc1203620a8025002e203440f841f1032379c2ca8d0a903f01ac01280171bbe20662868818901b01ac0338021002e03b440f8ddf1b3e32f428681a3028e050c18d817d101a34a240fc4150842207c2868dee903f37bc40dc025002e206678283ee901b3abc76448019d2a20642f7881f08422034400881a903f17bc40f8065104a206c2fe8bc2904b036406a88251e4520361fc880c903301ac032881919123fbc5da8ca19bba109c6fd4c899d2a01ac0328bb51032105406c80c700d637742128e8b1be520662f784151032145c40f806b1bf632242fe881a903317bc5c6881f194201ac28683e91032180c6fd4f8f8cb20c3a650c41501b2031c2698025002e0fbc286806b00ca2ed4646cdf3085237ea5c6c06b00ca2e345c38c8d191e324e2148c94991b2e342f7806b1926036406a8c951922162440f85fd104a206a5c6c41501b2031c5c6841f0836108464f8c9b191a32842c4882e971b01945c684151f1e147c5c54f8f80ca2e2c2c48f8f171117be20a80d9018e01942bd8fd90bde3fb45c48b8b09a6152428b4fed8af617bc20a806b00ca3fb428f8bb4a00301ac03485d90bd61dea5e4c41917512ec65e4841917613fb62f78fec9fff169c2e74fed882a3fb47fec0d9018e134c2a48f058042005c7824fed9fb201945de80651fb210547f68ba908322efa393c7270df13fee15986fe900320047044c8981b2035403588251bf117be2f78fd9082a0364063806b19123ff42138ffb1bba20bc6f94ffd882a01ac6fd8ffb8a161482644c41508361084644851f1bd9322621085ef1fb2105406c80c71fda20bc70245ef9fb2105406c80c70bde106c2108c9b191a20be24184d29003036406a88248bdf3f6420a80d901aa031c0358c8f1926325426984271922322440085ef104b35542bb4801882a17dc2fe882707d214822f7c82f0c0620941f48f79100117ae2f786630bd53fe606a80c703d53fd66ce84211b5d36466c88427083636826c8cd9108423662666c00d08011b5e0c286d6980330046668183181530060c2817f18013f667fa84291fb21054035851f1bf53fde22b861a9feb01ac7ec80651fe73a545da4ff183e2353a7f7c4150a2d3fb628685209fb3019420e841f1d2a2f0a6aac6851aa93e460d48fd88daf027436b81349f1f01ac0328b8f083a2e1a76dc013000a3b6a7a1c2f10fb52e160358b85083e10946444b8580d601945c3841717093c9e76486b3045e1cea791c06517813c3633d862b0d29053e11b86df029d3c162a681429ddf0d6c7334e8b8a92134a6aac06b00d217ba6a9c54d03c91d663bd875907f21d9a390c2251f1e0c721fdc6b90e42107c1fd800700e1353e1548e828d4f1a9c1194d4b83e234be15a82329a373c343964cdb808e03e403f4cd981ba03340f54cd78b5e179a66ac52502c10d9e0d982b706cd334e0d48115029d332e1dc866e999314dc7184cc7855e08da655c6770cf2290a652c86f0bea21b2295c15b0a55328e04c818c98ff1a1434e4c798cea1a2263ac4431e0a111a639c3cb18df16742e24c678cae13f262ec3c70c06171262dc5a70b99315e2e785cd00b23e4262ac30302720c82627c5550a5130ae31285a10c2502b6056829e98530f6c1f380329843006c7774bfd86b60e22419c053016d205e048808f1e4d1fe63fc83429017022c047822505411fe6045808f05b61f5610b829c8f67085c19147a39d1601c21a1c7570686151c3ea80810f661e8c2a2808b011a1fe404c853b1016205a1a1c7d501020d0c2a4853d102e1ecc419854b0f4520ce3fc808b011a0264405c15b17f91f6e34085a10cc10d0e3ea880b0f661f6c29f854d102e1e8c0ad83431fce20ca41ac6850d3d208e17c83611fc1202e40580d3018a3e1c26b480b81021f543d9882310162fc441a480b8ff2202c048802b0032023c2588c2110663c7441483f5079a3652610c2631aa9307e0d08f22983712c42bf47db8faa1f6a60ac3cd0b890d0e17c834297f7113470a4bf185ce194a3eace210d1a19dc3ea4bed843e173a040c08119961d425c8c1291ef11fce3ee8c0906761fca5c1c21b05391f66045808f05c60a7a1afc2f1061d02063ab878b1fd2022c047808d066a1f645fa839507222fb43aa8c5b066a2fd41ca839117da0344048808b0102023c0148bfb17060d7c5c8828d17e20ca460d4b9199560ca4697435f847e))) (q (ReplayFast.packedGroup 6 0x394a376cbc30dc7367c64646d7964e0f3457d46b58be618042ff8acc8b0f2b1c5628ac08b0b03e47a6455f91c223941e688e28a1316cc01944db86a20e020a8c1fb09b5047e08f815083ab16d422a861a82ff07dc11f411184e60a6a073c5e11a5d026e0c2809a81b3138427d4017802e105403580690bd61d6206bc5891e95035629b8174813b06140bf8c0480b706c401cc5130299005e0358585002e364402d858500d6005c01c841501b2031c6d084291b361654417405b8b0a01ac7fa801780721614035809d01ae35e406b875d007214242c2801700d6105406c80c701ce161a00bc111082a01ac6468c45002e03bc06c80d5018e01ac034805b1a821b5c6f882a91d4e0e4435986b50d82388c0ea8df8802f009400b84791c5214f41f741d583623f5a088c06b00ce32ea06bc4150a12161401c86ed01ad026e146809a81af027406b80d5018e01ac034805b03aa04443a5876107223fe40f1858b02fa1dc42148d3f1aee37d415480ef1d4e06c435986db0dc61cec0a6855f06ee057c3b5816919c91dc6035806900b6350c6fb8d7b1bfa0aa40788ea703623cea3b0c1d500d601a43b08d431bee35ec6e382a901e232223b0c06b00d210a469f8d771b860aa40778c8883ab01ac03381d48ebb00e42c2806b082a328424386ed81b2035406385950eba079236bc0ef00d601a40338cbb1a8237141548c88890f207c21284271bed0276035841501b2031c243809d0b0f32342c984d289f309342e7409d872a0272243c39501aa031c2a68ece81cf32342428ca0813b16447fc40398b0a142403580e719f6121c67a8039013a3444035841501b2031c2148d0f1a1a163c269409d80d6161c688403980d6019c653811100d233c401c841500b6009400b8c0b0106039436b86ed0d860274233824d19de3b240f886b50d523a241df81351a0e13e41f746ed80d6302c07286ec8daf01ac60580e500ce329c0348cf1007205f460086d719fe06bc7fd46d7804203540b9833900d63f4c67986d70516093467746d780d201ac67881f5055e03947788264890f1424035806701ce329c088806919e2161406a80211d4e0aa435987030db63bf467f848702fa1b5c6058c011fa605cc67983391f6d1b5e284858501ce01ac243817d00ce329c088806919e23a9c35986db1dfa1aec38782a901de031c00b80af050a1afe1c482cc8b0f10a42138d0d090a341a243c06b00ce329c088806919e23a9c35a8e890d8203bc01c8415026a13e42438d0d0b0e341c2138d108b0f01ac012801707de119c242809d1815121e03584291a21075665c8429197d039e07386bf0b0a10a4243850901da00e40ea85868d7f15ec7ec458780d6019c65f40e7890e039c2c2850900ce01ac65c81a3022203b401c841510023be45c586b50af63a2409a84f90a31121e07385850a1203b406a80c700d601a40338021002e05f40c2817f090e34fc65c8c4319ca068c0578173050a0ce42c38299052e349c6b28ec903e20abc7684587804203540b9833900ce01ac65c80691a7e35dc2c38ea70dfe1acc6e187031fa63ed46b244878a1205f42c28429090e06140358c47018e005c05880d5004214fc0ba458780d6008415482b3055e35c47e98d4c890f05fc0358ce683ab068c5c540e783aa068c033806b034e32f42c285090b0e019c03580ed0072105406c80c709a6119c65f842719663be424286b517e61b0407341d58b0a14240768039082a036406a80c700d600840ea84d308ce1b5c243854d0a7e120c0ba8c010d7e109c3b086c301ce311a3b0c0ed0ddb00e476b46bf81ae03540358067188232cc67180e702221afc3618db51d3a3bf2243c0d9018e105424384d28daf0364063841509a61614035850900d21b5c60e84851a7a109c6a146d780ce01ac0348ca90222036406384d308ce03b401c86d709f2145c6a041d58b0a1424076803903aa3b5c37641d58af6161407681d501aa05f4010806b0a121d84600853b02e91d860be80c7002e3d02073c18501ce02723aec54d09a5060e01f8183026916162c285430a8a1d8420a806b00ca009400b875d07de0f145d3458580ca01ac7f94509882a0364063806b00ca1dc428485850eee2e142698b890ef62e1a5c4c06517122ebc8008bb09713105406c80c709a6019420c877b171d2e16284858500d601945c48b85174d2e2640d8baf082e2efa5c2cbb308462ee23bbc5850a121dc401080170b1e150c2a381430eed206e20e8bc88eef01945c28b888b0b1dc4645858f191610543bb84270b0a1dc40358c9501b2031c40d4c8b8eee109c212858500d637da5c5ceaf1df120963598ef8813f0a3404f481f903e376a40dc4d30ef7142c78247778a12206c3c385fd0c061dec62d8776903714242c2806b1bc116162c285090836108440d85130ecd206e0338cb68a131dc440d8415004a005c28483ee90371dc44128b8b1036322c21084831935322e032848317112e2e40d8065083e10745c7481b80d601945c5881b191e324c5c3481b8ee2105440d4bb784c638625d4c62b06b639da5c5c7710b1e2e2a40dc50d10352e2e20a80d9018e20ba3b8c415004a008400b87710a8a151c2a183ef02862e2a5c6c6770d191dc63b8841501b2031c2698483171a2e2e03580651716324420d8c8a971b10547fe87718b0a01ac5d48bb71932) (q (ReplayFast.packedGroup 6 0x2a4a470c6a306a619765548386812f00942af809711c21972475c2091e612386224854118fe23ac4998b0b11e62382475c8eb161623d447048eb925a2404340868c8cbb150422488eb161623ba04bc0250abe025c2248cbd025e1974585835f14491976097835f14b5025e224894518fe0ce42248097136e2c2c4f140978cba025c710899e8cbb26c463c89ae8abf15042af865d124623b4224891f163224746a185eb045a3e1c485892f11f9197654b80250abe19744b98ad90132270c22489151635197654b855f004a1972473c051016d19762248d430cba250c2248975163e082456e809911cd250e4a189ad124b02647b3465d8cba3df4492492f85e23962492cadf12ee2c8404c89158412239e23989250525237e16286508cbb250c4d689c9137e02642ce8e850c5a270423a847318ba0ef425589a90ca217ac12484408abf1504012865d11be157c48a88e712d22a5c497496984120f3449acf8b0b91157e54b855e922719d4346455f804a150432e88df122624d42af46cd85e21b3249ac449123224ac499455f889223842af8b069227150449a48f5922623ce47d88f184123ac246fcd43089223d446f88f312d233bc22f849f16562c644784969889223cc47588ef12570f347ae847505161dc232eca97004a197459b812f089225a44c18099158a24aa4c1ca2315e525ee1db8cca92d325a44c183cd09fe137c4bd4b3788922a5c4a24b2b9ffe2c8e2f582410ca1277e1018ffe8cbb19744ef812f0a623dfc1a8465d8cba2a5e6778a9696331684316861296170f34583ce6308e12796123864c8cbb277c6a18339089214c41a7835106a6199c33589e50cba025e04b8f5c93cb27947f185e713b91c1e264864a8cbb26e42f3865c812f0f3474282b108ea1dc404c809703e61c1c7d84aff8dea082a492c2c51249288e4b48a2304120bc418849df804a27bc22f80311a0e09f24d9c099052125164a289df13660f34576c09908e92b8e17889ce95530b143264219858a0a6a012c53f0a82009410c4aa1861e197c27f421985be0a6c14f86530432276607f80b0926b1a3432b86730d1e387427d85c3126924de71089a28cbb26bc4d8862d1d09009629f865d05be09bc49b845f004a00bc1dc89d918ad2a5e22f89ef893e192a4f3cca70ba527660488c290b9a17541dc82270065273e101830c939b097c4d2c585054524de24f864e925739a459b492786da1a8429886671ca11976486865c8127024c15149258956194a486c2e30c99197613085410892197463f890d124a3d744938b2918f22c8a493cf5d124e24f465c8a66924f31fc7ae8f7918f224da492cc7f121a24944e68b1a924b24945c48b18924b2e244968cb914ad24366a0890d1eba31e44f3490d93be2e244ee465d84c2112432e8a97121a3d745958b0b0a762c542ac8d0e921b2c84583867d0d1a2c7a32ec9a50a7e1504224853b04c219747ae8925025e24347348aa0924b249c6ac8914921b3d74097890d079a1402486cae315da353457f465d8cba2aa459b8b6b16aa3534497465d921a098432e892b124a24d42ac8eef1201273659b8cbf125d269e5b8835b14b526961308541089214ec4d289d911e6269c4f78d4d139d26967ae89cd1349356626f89d7879a13ea4e6cf5d11de275c4e689e51a9b073c2ac85809a870ec4252845e9a83278c7ae89ec9a7f086c14d4acd959a1a8269ec34b037e05d245bc1cf116d33c60e78cf09a5f19f42b086989a5303741bf483f839e20fa693c5ff0c022b42688c02d02f5131626280e09a1f3bbc5194d0d8cfe0d6c34b4d0b8cf21a225c7cb8f0c2d17c634285f099df0ee46774d078572193265dc1ff1975338e1778ce299ff0d6c5334cfb87c2316a67ac3bd18b533ce08484d8996f138465b4cf18aa61602677c3ab0b99339e7c7868899cb0f8464d4ce382b20d3249bc12f126d06360e7818c99ab166c2f985c4992b138427f475985b63252376c7590dd933462708c4e953303dc7664a97952e2a6254fcfcd17312a5e7ae8a9685c30b84151490d953e32fc4864cc785b60a8a65fc12f1cd132f60978f78997707e42e74cb9825e0d7a65bc12f09f9197609786170cba0c3a659c62b1ced32a6097830e994f166430b4ca1825e0c4a64dc21b0ba9326610d85ce992b086c1514c93839e061a648c1fb057e0a0a647c12f039e31b2646c4310bd5322e0e78ab483d306d40f44c8985ba0a8a090c6730cf2268a08bc117024131e62fa8c78813703cc04d43fb81e20fea623c0f71f5931160308fd49887128c7ee433381e20cca620c1b11c89069624d81a4983b0acc761475d89561d720c1c1130305027e020809e9037108440d481990323282607c1ad19a92b2e2fa8aca892b0af47e842ab81e60aaa227c495089d1d2615887488e8f018c3a340d583820352605c5f31f35301619a8f848e87017c3a14c0185fe0d2a5f9c2bf1c492f261298650976317843534b8f8cb614ba5c5c03108bd2e262d08616970f080c1de85990ba12e162548f54959b199c1a54ac5879a11d2560c36d0d3d239633585ec905f3a34038481f85fe0d32400c0ff01691b7614386dc8d4f3b6c353477b83ea331a3bbcda71b6618446ac4771879a3f1204ec09d181e33423b5c8c711360f3445147618c0217ec3028b628ebb107c24347598dc639323a5c351052a) (ReplayFast.packedGroup 6 0xd321eac2c90c8d0f4e1de84fa879f080c2d243c985720d2a1e0c0cd0aed0efe313867f0d290e961b68c5c802b150400a4207894e117a00ac015040e11c44ea42078a96005410389c70a9a26dc4ed84e113da274c71342078a9a005409683c91c4226820aecf5b02b223cc098c3bd01b104b65c689ca812b12fc32540158a9a00542a58095169e2c44526897705e213ec3ed83bd079e2d3204ac20709c2036427e812d02620e941df809512d6113470a897c812b13841de83d302fa0ce41ea87db012a132c1e08e27010a155c0ae86e718b620b43554095812a2bea1eac4e116d50f4e17782f1137e250c51243bf877a13842a5817d06722bbc410881d130237f41e08e2702b206b44df815d05de0c3424b86e6874b081c27080d9077a299c1788eb1161616642d386610d022dca103c54b162e2ca456e844d1381005600a8e21040b1a3433b8a3a812b169c4e740158a9a025400a84e1082a388406c83bd09fa04b40988205040e05646ed89bf05de273a103c4e109961a3470e8acf135d08161de85bb129e08140ac8ddb16163872102c7cd0f9e3d6c1d283d30e321a941028e1c822738847be8a54802b152c00a8113040e113470a8e211451081e7108a328227152c23b40158a9610540be85bb06721ffc3fe8971162a2b5c2268a2d05e219e4187830d040e081400a865b09d213ac30b86a505161c641ea8474802b389c33084cb035a168c0898014812b153404a854b077e112e4db89ab138e3a8c4ea43bf812a15341df844b08e338844cd444b87923a8c7108992879338844ca43bf812a152c0c1ce21132d02562a6817d0a9602540c183bf0d220f243e48abd149a2d3c409881512fe2bac1e284ad09f6140472b85830afe11c427184e50262069c22585670d561cca3e4c17d0f92138419c84fd01b204b409883c5078228543fb87f512ce2b4471384cb0aae057437386ab8d56081475847c989c22bf451282f101b21f6c1de8afb079f169c5b343c987920f3c7108a0f078a1b667bb84fa879f0f24270833901b238841e783c507821f2c3e48a13129a13f42658e27025a155c0ae86e71c3a125e10286aa87930f247108a1c8793388406c8a09077a39c462d8a20877f28445778da7168e2d6c6f08e270aa231fa0c1c54b1c46125c51b8b1115762ca4403897510122b7417884ad089a11c423983c9077e0c3c186820505162e3c08986d90305125e23b84971c4228aa2d2c3bd0ba9125e7108a33141611342568e7108e233d451844779c42286204ac54b15be169450b8a1f157a29345a78813102a25fc5758b53078a12b417884fb0a0211dc2bf84710cb6138c2728131012a125c2ae830d040a0a2c35586150c621b2a50fcdf5143e3a8c56a8def15a1287e57e8b03144a14b433f855505e2149c3078694942f388450b8f7d149d285e71080d9143e0f1450b8def1425287e5138a0906f61554211857e8b4b152c56f817d067228445298aef157e2d7c410881d1b4e2d1c5ad8dfd05e20f1433f8e270cc2113423a8d9f035a16942d1803f025a00560ae86e9002928467108a1f14223a8c5244adf9c462b7c5898f7d16212b7e56f8b2915ba2c845984adf95be38845198b2114712b7e7be8ade9c472c5c7108a2c937f376c4df4dfd95de369c5a384cb16b537d66f58f5b160611345be4def889a33426f5c4e11fd5379e11085d49a0f16b42d58d069bc3294c5ac8da71e862d6a6edc66b0b5a2a5a6d3cb4709c22c5a6cfc4ff162d36462f08d4e9af70c141a54a938ce62a4a65dca9719760d424d0c9a113362fec4cc4d79843e0c826bbcd650d1935c62d086250c29359633c86771331274e2a989d29a9b0e64126839a9a830d341a7808f0609343e046808f069d341e182803302ca2a5a665cd011b9e15f46e94305860a0c1c0194ca78d1a19e433b89fc98bb0d343338ac0989f0db41cc4c37803a02ca5b5ca4d148a289453385531c4d2d9e5858eb096ab0ae413e4b3f8cee19e451e4b3b81be15ca59bc3ab08bd2c86226852c963716843168fa11ced24be130892e937f394c2e8494382b2132a479c5cd11e6175232bc943061914b62aa852d189e056432d86570c2e1a6413089be961b09142f549cf939e174a585c2030ba12c1e258809908e52b3e1018ac38b4e1742511ceb114cd248e49185ff0c0a2b0a491cb670c062b3a0c7c18f02e900960128a230a92248a4b0c96112fd2bce5268aa506b62d4a56cc8f114a52b162d9866e8c9f03f43274aa98ac2155459a4a9786a20d34160827c952719d433b8b3e944714f4012418981320622109c5ad0426173a10ac5ad042a173a4f7ce3d0bd527261ad838693870dfc1a549c19c2a2c324dfc353069d26c62738b0c935f19d433b8b3a935b0d4c1c349a98a8e05d41a8498389c225de26f8b3292e7398c2bf45bd8b7a19824b4c15904c20d424b0c2091d6229324a2c2091c39250e177834a925f05641a7492784fa0d2a492c099186d0096012891f124727bc230491f88f6192a48ec6670cd6179a48dc6f30e45009629f8024922b0d4c735490b85ce0e5a47ac67f06b63afa479c66b1ca523be17480e091db082465048e387961402470c313061e197c32c84ff0b861a222afc2e91dc5025e261864a804b00942a08a97012e157c47188fd123623c4476455f804a157c54b8097124e11244708961124a)))) (q (q (ReplayFast.packedGroup 6 0x28e05182e08443088410f85cf0cd60c8409e854d132d08862a682208bdf20642f749679b5a144c6ce493785ae194233dc6650cce049a110c22104360b7c2ea85cf054619ac33180530a963d1a07cc0f90165134e2d583df0b99112e1f58de68443152c32682e7044217541018c5b13c626dc2a3854109a6112c549867a90cb0d6443244d392ce387449b444b93d21a3433d4309893e134a110c64d13c6150472a822107de00c42d583090b9e3d1c101867113d23df44d0844a93d31a344b3422185ae3e1c00e8221009a3ffc11f833704b5278e2a58547136e00524c6c98d156d276e0dc819c93ab134c32845ad8b5a173a4e3c03302ca35024d5c287070d265e4e385ab0b9d20b65f989ee9053023404783508cf720a4416899713560d6433d49d39a2209ea4e7cd571ade0a2461a49af812226ba4e5c1c7069925261ad83591291271e2e785d50cd608a41f749c1857209ea2abc0c90aad26fe0fc8280937b0bfc18f49b78b52315c7c049b1837e05ea3dbcb330f6e2d024d7c3ab0065259e5988ad516063a8c5a9467b92ce155441686990cb219ec7f08b7292cf25ac4bf896712e926ae4ed8eb515010ede1db845c93430c3475a82f113f1266e5548b330ab22d1a4cbc9d51d6a29fa4b3cea312cd14b6064852c92ef25dc4c749938a263e424c6ca8f06aa29aa4bec359071124be7a2865090b7216c4974979875225424bbcb7d04c62a3a4b9c41d08522e524b8c5cf0cd60c724b4c5cf0cd616ac2d6832112c304dc019495186020c0c019494d95261a324a3ce0d1baa1a4c704494380c22eb2497ca7306c22812495c3590d3123ce62a8321060200ca477ca8b0c5a2a1a454c13d0645229e6c48d6f070a33f243fc35510fd1b9e37388b10ac222a2435c8b50aa622ba42fc6870cdd2176536836113f5216e1ad835913f120b653d8a7f14ee3a8c53a411b8236047433745658ce61592414ca95154a2a6c7518a90904f12b41e28de4904309cc40ec5a90c39204e1b48f2a900f12a422247ff8bea17fc4f447fd8a8e00523fbc0cb01920dfa3fac3a9081d1f3e12e8fc704ad1f362fb8b748f6f11345734733866a3dea267cc7f106a1ccc1b984ce8e6731fc41a85690ca20dcc47744eb89d61a2a318c2fd0639185634686730cee2d0a307c68d0d1e19dc33c85ff1485149e1e685268b830f2c39945658cfa19fc522456387961804637452d819a15e2293c3cb1571142627089b083072d340aec5f30c4a0572096cf7d119500560c180150a5e152c09643a59cbe0e7a196c5b10a1105a60b4834c8307152c0c142fd8422087401942fb91e22632163c37f058617aa0c1c3a5002a060c5b88b57163e2da416382ef14b619fc2a08b4909c214b476a8614858f060c00a83a516e22d5c58f8b69058e2d2429686150c1e149c59c42c782d20d341a98ec11671060e0c18981058e2b644ed42c785fe1edc16385c11ec6394c0ac854d1bf90b1e3db8b5b0b3a26041d28b5f05fe2a9c2a08b471b4e2c6c52988210cfe0d6c7778d0d0cc2158c1c38d2f0aca18c417d82fd058e353c74d832c8f6f0e9445287b711ba0bfc3e68f631ca605646f547cd8f6e22cc2e0c2ff0b811ede42b83a5114a15043db8a6b14ce29342ce852d0a4e29123dbc8d50a821f3c40f81590f6e1fd41ad87cc8feb37ac55247cf8a820d4c3e647b796a61edc2a68b028f9b237433f86990aaa22ca2e0c1691ca62bd21d2c3a5025a0054297ce21171a28fa1d2c12d002a2d5c58f852f074a05640b48b491d322ce2297c0150a5e278c4c28b690a822d2427085c114b60bc43ed883516c517065558829104e0d4c52d8fbf05e22db43ed84f716c514be00a8b570a5e2d2459c82ff1cd23a6409481591ca60c82297c2ff02d2394c59c8321025239a227bcc7f0c9a3b9432544eb8caa171a0aecc530c8e0a1c2d2412d82ba13ac3e684f7025a2e344bc88f1147904b60ae84eb0f9a04b427bcb5b166a276c52984df0b3a1f2a275c18309d638741048e21171a254a275c15d1aee060e0c1815d0a8213ac4b084f701b216742e08a2289ef258427084f71d621f2c104897c89ef15345b544eb928e27544f687b70a9a26da102c2e9099a19420c1c15d040a060c70e82091c422542102c975138e08247588a3682bb15040ae82050a9a13ac5ad8b4713021edc57744eb967e1a32102c54102ba0bfc58a8b05161e139c2a6852f15ad05762a0854d09ee13ac0ae81591c42081474c886a89d722cc275889c89ef150445284f702b238843e744f785fe3d7c27b47cf94563a64514452f889a14bc4b48f5c8f9b26f44b888f114591f2e1788ed28f9311347ae45278cfa3b0474c852706a6338a3dbc44d12551a6e25885828c2b15547ce85550d3637ac30a8353125d1cce30085ca8e33336c12c46e78aaa156445346ab9fbe2a5a2d2c59d0c29168e1768258898b129c2b944b98972131227bca9706a200b427b4599849e11022b3c3b3082513de01884f703f913ae1e680d889d30f3463740158a8200520aec2ff1ca613a200ac54d09d6005442f84eb002a152c0ae885a8aaf0374269415d90ba05743dc87b701b20ef42e68de71a0d0576226815c89d70bfc65d81951af113a65c8832089c7065472944cb843e174224bc0c908e111de24f8460845304ec1148320802b0c2c00a44758ab225ca238c3511f2a) (q (ReplayFast.packedGroup 6 0x9c00c817d02b605040a1880b0a92062c3af80990ea11d6e26088288eb3022c046819d0f421ebc3ee44c1898202043ac878b011602340ce81291bea04f43ad808b011a067409e8765025231823adcf790ff51d660408bf5098313043a9c30f0ea5130604084c11bea1d1c07287590ef21d6a3bfc0810e8e03943bcc7571bea0344067837718120d543aa475b8f162e343cc475981ca1e4c3ee87470fbe1d646d3880b0fe2098c3d347598e8e1f7c047877f0f061d6410682630fe11d6639987a6898313043ac875b1fce1d1c3bf87510ebe1de43b7878117ee1d5a3c1c78b0fda17d43f7477f8116023c634475b8eb2130418780810f16009c00c808f02821efc1a785f5041a1f023acc4c1061e020401380191b4e1d640a0834e8eb3369c260880b0ede1d3c3a887470eb21d5c13187808eb31d1c3af80910116023c046809918462fe4226815b0fd10d3e3de878f0f721f0c226834e89831304187878b0a921eec6288f788983022c26085450a9200640138143010202343ac875b0f351d66048808b09120064013854902860ef42a28081011a1d643adc51b01391d6606c87968983130c3ad878b098602042fe86030ef215140458027003202342a481430a4202742aa879e813b027459f430f861602040138019061e14f4260817d02820d3c2a4878b011e1dbc3af844d0f02369c3ac434f8122022c0468c6b069e333c0c28c0289830c2c0408bf50e9d0c3e1858019004e051c2608081011602340ce8c510f161de418782f111c21f423acc779041a17d43bf44c181020c2c00c8027028e022c046819d18a20c3c32f82f10626080c2ea83bd09fe1f421a7c091011602346358c6281031f643c180810f1617fc30287790eb6033c0628deb0982354a0efc78b0f8a17fc30285f90f7e1ed467d87c081031d6406780c51e121d640ef88310102389462c40818032009c712875903be05046fe8da70122023c046808118be31dc64287a907260d3c641833b0fc61f8422687e88f53022c5ec8091190a023c63b8da718fa1fcc14487ad0f52113442548318fb220a63c188310f151d663c58759105220c62ff877890531f643c14759819e03140f5882901161d62414c0cf018a0794048808f106220a400a866b0c4520c606780c5068607aa3ecc0cf018a389c0f581e50fb20d0c3ec8829002a19ac4184e279c4e1f641a18d0f0726164c3294e27819e03147844e25819e03140728f0a9c4732ac3464dfd819e03142a0853b03c902061c880809beb14f401380190a82050a6f7c747068537ae048808b07c212223fcc2df0c99182e0ad833e8717073c1c540e58e8e1fe201bc0370c16039439b86bc890f10842434b83839e0e32472c2031d691fce045808f17051f9606880cf06860dda3ebc66711c91e76045808d033a1f5c3ce87f30fc937a65e885c317b9379e1b086989063024404786208103023c046834f01011d1e047808d1f191c763a3871d181d1ebe3d7883104c61faa6f0c68519ad2b163428ac4852f0a5c15e8351037e03826edcd4104de35ea6a0c03302e235026d3c08f01223c726cfc2730222355e1508d3581fa02c2699c217053504ae17b812b061d34be45f84b1113932ee3138cba9a2304047e349e18bea233a4eec7ff13ba17e44f04d098a6e38d2382c2df0e0912162428f2e9a0f17e44634cf590c608244644ce3965a17cc5934b1d8be62322435cb1d0bea2c92373c6e710d6230265dc67f06c21a5a657cd35195e0ca46c64c6d866a242a632c29b122a300262ec3551c320e1c10cc26104312c5e58b869f047a3cb2629c11b0065311e2d78b1697db0db41cb44eb841213aa5d8c01d1e292eb62538f4e939707044e54b178d0a17a2496cb171d9103e62ff892c808f011c07c4b9586c20be419e459f84e60d3c1a5866b02460354310420d8b5e187204fc28d0026001c37c86c10d5e027c106859f078617125c8ccb311b92e3e15982349563177c56a4a71956229c41b08a0096d7126c5d840e581ca01c25b3c4a108212d1e40c86a096870f1c2e24b3f97ca31940c08c6c966f0c6c1cf4b3580560fc2599c1fd04f52c860fe8e5a962f3b2c1664b1582161352589c42b1e2d283633c867714192c3e06480dd09a92c2e24f8b36960b026442b4ae780362b9a57dc1c502ad2b9e01783f095bf055c0aa80c9003601fa56cc4a50762104a56bc5db1a961c0439b860695ab3d641fe8acf801a004c7414abd911223040e7884495531274249857e9523204c60086c7072d29fe24684b494db01641154a558bfe13aa527c4a708b929362d785e894930b6c088436383660d8c07b84911d01291602c89ae88fb11f47c94a3f84ee09ac00a4a3d81ee3b724b2c05d12c9241e0828065038e241a51dc3b115f23eec2d784129467023c15f80e0945709fc13d81ff0c35288e0d88f128f0f1e1c3b34a1f9a660ca46c44a1d81de01c23c3cb8d0f0d285e2d78f6c93db126c0f889ec942b112430d4a1382b63a62508c41b1bd1283e17c8355065d282e33785030641026e1f18c5a807f00fc04d4a09855a311a04fc0e9013d27ee0308f2693f3017c74b49ed8bc23a3c07343fb884a00f4038401187f6107c72186ad0022000c68449e985be085c12f49e380ae39540a149b784363ffa4d0c04900fd265e0f0881986e20dbc07045558b4e2fb2170c5551ccd) (ReplayFast.packedGroup 6 0x17445eb863f05561c343d486b71d922f422e8c24717b10e8e31f82d0856302140cf83a31d8d02ee4c9880517bd016e06e80db170202ec15882b7055a2f545ed8bd703f6070c0df81c717963ee45f3824117a200ec77c86b30d761b6c379823f00b6175c5ef8be50bc63d545ee85d11bd2109c4488607086218f45f14805810a3b1c01e8be51eaa2f72401c05d056a176c3fdce830e131cec0028824823f01ac04080e11f7a0a9416182bd17aa2f4c5eb808703ea053c11980ef1a9e1c0408f871708523c7c5f186110e122f822aec2b5091612a425084a50c722f9c5f18be1085203c433e855d096d0e8e01d87d8868b2f741d183448fe709243d68bd68f7307b4349c24b17b107b634981ed17c91a4e5f28beb0fe62f745f48bd30f721a4c20a842317c6165428f47b997d204040258fc71c7210d45f187b917bd1fce5f4863f0f691a4e5e88de915ad08de20a8427081a0ea45ee414f8bb62faa07bc2bf17aa021c15d8bd717d6017c15280df01b603dc24986410da21b2438b86e50c6a18e430886910d262f845f385790a4614dc5e68fb906760582007c1af00be0ca40a786cb1d5a1bec0078236829f0024005814e8fe3021c0fa8d4e8fdf08dc36f8cd28fdb190454c47e98af6075a3f3c2a7050e24b478082648fc7144c0d247e180ee2e023eecf3517b11f665ec824317a11f460d58bd08f8b019408180e08f87124c5f547c1875a3eca0d0c19f034606845e58fa917991efe20e8be88f7b177c5f447a1836206b43d08bca872b0e545ec47bb81e201c23dccbe503da2f741d18beb001a18f45eb824f06891ed65eb87af84a62f623d6c00d17d11eae20f841717022f940f68bdc8e970a1c16743458bb22f746f484191f5e246c3034295868a1a4406682c1052a1d2c176860d0c7618cc5f547a3810e377a39ecbd51f4e2f3239bc0f7056a107c5b5472f88f22c2a396c08117d1047e05c85db0dee1c0438b86090c1a18445f0811f15f118261a9863f0bb602041548f1f0c66124c24e869117c62f9c0e38609000a07d45ea82c1120e2e0403886bb0e1e3acc1bf46098c7e176c15482330e021cdc73686088e4718fc2ed82a90e22021c042800b17aa2f34725823306920b04142870104fe1c5c30686348e230aa40308e830d9e39fc0f781f50e6a0a145ea86351f4a396c3068345152d057e2ed86ff02bd047e0cf80bf023e12ac38480fb179e06840d387108e131294035863f0bb60aa47de8bd503ea1bdc72587011d220a1c38b86b317a218d43068d4308f22f747a88b81035709445ec411f817e2f8c0068bdf0e1206ac08f8bda835706cc0d5871197ce14dc5e647098762129431f8e3108ca119c30684b51e3e1cd4397411f833e047c5e681a902ae2f2a08fc53717ce06c408f8bca8dff000400587a28cfb022424680728ab7123471e8be0874f1bfc5e541a582a62f2a031c6910aed00361d38a090bb21074156864101ee123c031800d07fa1c8c75586f30e6a1cb43038609034a18e425b8f610cfa1b2a006c641055a03dc2ec841d091e018c006855b07fe1c8c75586f30e6a1cb436586090c7212dc33ec35d0aba39b22adc00d0c820ab407b85d9083a123c03187090e5a1cf436584b70c72156c33e835d0d311c260098007001a190415680f7074e0b3c14285d9083a123c03186b70df601c41198b8117a609145e8828717aa054430681a50e2e1ce4368872b096e07342ad8580874f176420e82ad0c8203dc247870d0e121c4475587390e623ebc1ff81a50c7228f425b83a1074e1564306846717c2081c5f3433397ae0ab407b841f16d62f4c19987a984862f62199cbd717d2176420f864101ee2f4401d807106661aec3798b8d0c111e9e24d8bea8f4b067c0ab47a19f562f323cfc0810c7a18fc5f18bd7057a1d023cdc79b1756107c6f2479b882e106c5de479985f23f823cbc2df1a651e463c887950f2e31e44c6479794e22a241aa8a648f2b2974556835515091e4642d879118f21e4e3c989ff06c229ba3c9c35b06b227d23c8ca7106b60d644fb478f929625244ad835512bd1e0e3a8887f11111dfe0bf825e8ea31d4443a477990b626320e9c0ed03a51d9665288728ebf03c468d86e88eb71b5c5b147598ad21a72374c46914fd057e15a8072829b06a472186e90dde053479f815e8c6f0ac431b416f82de207a3a9c351037e0d2a3a8c86510cd14a627085288983048c0b9434f820a2682187ca3914fa0d5454e41df883e105c5d74147884637ca0a0cc5707d904c626b844681031e2c045808d01020c3c260875b1b4e04c40a081470f7a1f143e18df50bf206743e0878f0b4e1f7464c82630f49051e098875b09821e2c0a38df50eca20442fc8fff101d051e3ad880b02820ce46d384c10102051c3c5414182621d4c3a387e30a8203943c8877f0fbd04c604080270032148c09881df17ea0502098c1310eb613043c587470fd617e42aa87e68263148c098875103bf0204045808d033a1d6c6d384c1061e077c1a7475182620ce43ad808110161e2c2608da7028f1d642fc8555011602340ce879f1056301c3d5413189820c3c3c581290ea204c43e287a1027a3de440241318ea21d6c187878b004e006430285f90ebe051c3b28fff0baa04c44014765843e1d6a3afc75f0f82026c3da475f827a1e543cf821f07c62b0a3a8c1290eb6))) (q (q (ReplayFast.packedGroup 6 0xbc2078be5085a10d45ee83fb1701018e1598bcb00be067c0178063091612a425284a117ce2f845f18beb0362022407886d10e622f940ee840f082a10b45ee8be90c7a1ba20eec06309522f9c1598bcb091606c42508be301e2043c0cf84a517c20224756805f0da21cc4367873517d6033400d85d7080e01fc5c08be9085218f425b85590c71018e017840b082a018c72186b9045e2e040ee8bd30dc22f5c07780768de710ac5f48ea117b91b8600786f3057600460088bea83bb08bc5c080631c861ae43708e87082a067c38081dd17ae02f437941dd882a067c0ee80708e0328740eec0050461018e20a82b31796003c3df8bdb0f8a02e405f81b103462f9c5e787b9170207745e9806301f60cde19b8bea80c71bcc5eb819f005e003c20985d7046a2fac38086410e621c5c25b86390af6018a0eec2c303b91f161598bcb021e052a3dfc2b31796043c0d7814a8de70acc5e5810f0de60aec15e82b917d62f4c5ed8bd517d2176c3bd8e870dc23bf23d7c6df0ef51bce1598bcb033e043c0108027001e03843a087c501c6041c5f18b81179e068c0a589f91c86000435c80710abb10a45f441dd804e008400780e105662f2c01781b1034606a45f38bcf179a0774091855c8afb17445e9455d83da104a292c4a9094a2f9c2928be0892b0ca4118449181de17847f887d082bf057c5f4448d80ee105420543fd801e0cde08f8be885a32f842eb8ad8856f176c5f442b3801e055a0f6c5e30bca19ba0cfc19f17d506f65f181051702108403b419f837a067a0e2c021004e041477441bd855a181a0dbcbe7181e2f820cfcbd300b70ad45f540458d3a198c30d40298bb60ad411987010e621c5c2ae4023805a003c0d285d7004608ec5e94023804603c40f78029001e0ad4022808701122f545f082b903f212945e887c5170208cc74886b31d91011615a849301e207bc74140238052008c0d881a3035e2f9c5e78bdb0952125201cc2b50a2617843f740118926126c24c8be317be2f840488740800f1c0474886d50d660ff40038074801f00e45c08011082a003c02d8bde802301145f180f1002212445f3819f038a2e020cfc04517c600442468be1001e2f7c5f280f5886a38f2008cbe500222e040078bdf086a016e06e80c90816007c03f4011808a2f8c078805b17a60044042800100122f340de81bf17962f6c4178efc802303d45e7804517c603c4008805b17a6067c0e2807317ce0acc154857d00ee1ae4377838703ad03d60228be301e2004402d8bd3033e07b40da81b917022f345ed8085056601ca078c0f101ea2042008c5d7001e2f7c0088b81036e08be21a8be4836f003c5ef80dd082100462eb800f17be067c06e822f036e10341fb83a917c22f740448010845f016c5e982b3045e2f6c41886f2836f175c5f2800f17be067c2168bdd007a25940448824802300f44b2400f80b62f4c0078bcb03862f6c159804517c606dc5e780f500222e04107c41f091e1ef43534011801e2f2c56f804517c6123c0078bcb037a2f34042819f00b62f4c03081b7179e03d40e18bdb05661b2c755801117c9003e0228be3091e016c5e9819f056e2f3c07a800f0a262f9c0e381c117b62f347dc82b3065202144fc4011882a10e45f48f0717b9003e0228be3056e2f3c07a848f00b62f4c030819f001e2f6c0df8bcd010a0b4400886cb1d561efc1ff401180b62f4c1548bd7008a2f8c15b8bcf091e03d4008820e85a3016c3de8bd2801f01145f182b7179e123c07a805b17a60acc3de800e856f01145f1848f00b62f4c0f681b5037606e45c08bcd17ce2f6c078851312b901160228bd70072083e3d78b80808b00e45c0804508762f92022c0dd0192011426c8545161d011601c8b8117d206ac0228e2b1bd2175444840c188222f7a022c63b00722e047158be91bd2016c5e98bd103e20b1412b803917021ee45e780f305522fa40648bdd008a10645ef807f003e38b42eb82330df21bec357870d041e0b441858383066d00e65f4805b17a600e40768bcf036e06d40dc8bcb179a2f6c19482b7183a1b8472180051d0e1ae440285d7171d00e6060805b17a6067c4018bdf0bbe108456a82b317b600e4418ce8d00ed200e4188be10112016c5e980c1033e200c5f5483180b62f4c060819f1c7a10545f5815f856a057a415c1fd050503060608bea838b016c5e9819f038a071c5e58ffb17b5030605e80c100b62f4c0cf849d17ce07140e383a717b520a62188be4904b2b645f042b188520ac202dc60700b603be07980ef10232f3c3dc8b8080b72f641258b8117d2204435d870f104a2f6c02d8bcb036e2f3c1c283a317d520960e18bcb00b7016c5f54039833e070c0df81c717963ee401c8be687470ab41d1481197d2181c06e80ef1ea201dc5ee8421101f2f947aa8bde900b3be403a80f1084e10845f18bdd0aea2f7a15bc1b7036a0ada379c1c3037e0ade3798bca856312444b240bb8936124c24c8bdf17c62f842188e3c80b702ec0dc805b179d02ee34982b1010a2f340da80bb179d0ac65c08bdb056e02ec5e781b503762f345f3849d100a00ec5e88241056203bc5eb480583762f9c24e82b700be067c73e80ef0c0f17445eb40bb8c0e2fa202dc693038e2f9c24e81bf179a02140cf80dd170203b405d805b17d11bce7498bcc8c0f2fac5c080ed17b6) (ReplayFast.packedGroup 6 0x47c5ed807317aa0ae45eb80ef02be06bc3d28bca80bf2f4c02d8b8108562f7401e8be9082a2fac2ed805f00c62f5c15c8bd500e71bdc74886b300e9018e5f48bd30bb62e0416280ef1ea218fc12c86b30d76080c748870f0dee0a44167405f88562f7401e8be901021054250806b0956003c07087410972038c07d8bd71a8601c45e7863f0c1a1acc35d87390e1e18241558bda80733fec5e9402180c62f7c3d3810f17a601cc5f3806317be003c5f2802101e203bc06b8be317ae037c2c484b5057215cc5f58bd50bc21dec39381608043018c5ef82b317962f940878bd300e62f9c01c8bcd0042009c02f81a3035e2f3c5ed87b90b162e045f581251ea62f8c39b8bd71f9e0e4c66c41258b16032c06f8ef71c6a0dbc0b381e880bf043c5e9806317be04945ed805f057a0b045eb8bd517d6021c0fa8d9080bf017c0de8bea80bf043c5e9812517b6018c5ef87bd021e2f4c01c8bcd05662f2c02f819f005a1e8c7418bd503e20d247d28fa717a23f2c14283831d022f5a092c2b31796043c5e9832917d604940878bd300c62f7c0cf85e10e3e06f60318bdf021e2f4c2f0807317ce00e45e6802f0042009c007808701121df45ea8be1094e14dc23280e10a5a18642f84125821e2f4c0398be700722f340318bdf005e003c06f8125010e02245ea8be10a6e11945f585790c3217842f8877c824b043c5e982b31796017c0cf86cb0df62fac0318bdf033e178411a410f80e62f9c08782bf17aa2fac043819f05762f5c07782b31796017c1618bdb035e1b4439481610e761bac06f800f024a2f3c1c281af0fd215ca0b0c039179a018c5ef85230a6e113c5f04125821e0afc5ea8087033e0aec5eb80ef05662f2c02f82c317b606bc368872917d6037c0398be700722f340318bdf17ca162c0928e3517c2148c227410f97d6043c0b08b8100c62f7c2e8833282c3018c3f98bde824b129c684410f80e62f9c06b8039179a018c5ef82b31796017c0cf8021004e003c5f18f5309462f3c07081a317ca16242b9853717c2022439d86b3037a2fa206bc021004e003c07180f101c2128c5f1407380e62f4c1598bcb0362018c5ef8513033e17445eb8bd901de092c12180d717022f4401d80710d7a08bc4b286d50bae333206bc24b17d210845c0407381ae2f3c0b08bd700c62f7c5f585e105662f2c0cf8bd900e603b414a40738362144c03940d782c22f5c0318bdf17d6178408782b31796003c0f180d7024a0ca43ee8bda821f018c5ef82b31796043c15c82bd17aa2f6c19487af1445078e5f5816117ae00e45e6806317be0acc5e5810f067205940f182bd17b60ca41b387151445078e0b08bd7020e018c5ef8beb0bc20acc5e5800f01ae04941948bdb17b20e3c0f1429584a62e020eec5e100e5058607780d785662f2c0d8806317be144c0cf87bd00e73d64567840080732fac0398bd305662f2c0d4806317be067c2f0849b052a00e45eb80ef03ba0ca43808bda80730a5406f806317be01cc5e982b3179606a4087800f05720af45ea8bdb03ea0cec19480390e9207745f38be50df203c43728be301ae058214ac06317be01cc5e985e105662f2c0878021004e003c14a80e301e203bc09280e117c62f5c19484a3093e2f6c5ec8be717c20e3c787871c852b018c5ef849b00e62f4c1598bcb0352021402f819f0d9e3a1c14a8bd70922039c3848b80852b0acc5e5807317a62f640318bdf093606a40cf808500be1b3c74385e1049a352c5e841dd80c62f7c24d82b3179606a40cf808500e62f4c2f0871e824b018c5ef82b31796043c0108027001e038c07880e117c6128c24f8be718822f82039c02d00e604940778bd7036f0aec11f4125824a0acc5e581a9010a018c5ef819f17d62f641258be917021764195412580c61e9c5ef407382b20acc031867b123a179c334812680c70acc5e5805f033e018c0ee85d70dc201cc5e98beb17d204945e6808503520a54367870f0e6a06dc5ed85d117ae18fc1d181c586b618e20dbc2b31796017c37081dd00e62f4c0928bcd0352067c04282950d9e1cd436486e517d22fac11e85e50bae043c017801b0042009c007879f038a0ce418281ed09ea058431c86350a4a183457c86910af206da14ac1dd00e62f4c11e8021004e003c07180f101c212845f141c587021a4434e863909521c5c07080e30da10496091812503d901ce0e28b8103ba175c03182b3179600bc194807317b62f6405c81b1034606a45f38bcf179a12a41c88fa717aa1bdc74886b3091901ce017802705662f2c031832917b6067c0ee85d70dc207145c08701001e2f643df8bd7071e0ddc3a08be301e20dfc02f87a317aa3e9c5e680851d0601cc36781f1082a1cd45e8829508151efe07786e105662f2c03183290f8a2f6a380c2bd05822f5c5ea80ef0f45071603182b317961c04349800f03ba1b841598bcb0f722f3c0d187bf038a2f8c0788bd904a62f5c3e2cbe90e471c8c5f547bf8bae0af411e82c117ae2f4c5ea80ef0fe11c065ed83290d271a4c5e946e18dc21f0c5f146e1805e122c414840a896b0acc5e58021004e003c25a41dd805e077420944b59dca042c5ed8ed906522f4a233c03d01e21d7c25a8be108ce3322117c19f1c2e2f54043896483bb12845f180f105662f2c02f848b09522f9c0d8819f094a2f84044873b0d66)) (q (ReplayFast.packedGroup 6 0x2f2c0d7800301c63b2400386b30d761ce43878beb17d218fc0e28a08801b03d45c08085179a02245f0800900020acc5e581af0006038c010800f070a01bc764817d0d661ae40b980d50e261b6c377833917ce1ab40eb855906c9001e0a58e8d1d91000e0068bdf0006001c25487a117cd001e0068bdf01ea2e0400182b3179606bc5ed8013001e0cda001c01717c6004c0068bdf0006001c5e982a901ea2e04077802317ba00f421289650dfe02241684023802600345ef8003000e2f4c15480f5170203bc02e83a900461b2c0448be117d6018c2eb86ff082a38f2031c00717a60adc3be4023801a2f7c031840b00c6005c5f18013001a2f7c001800717a603bc2528beb17c21904044840f0bae008c3888bda80c703d45c08003082a02e2014c1a3179d008e0098003000e2f4c15480ef0042003c0af871e802f001c007800317d6005c5ed8bd3055203d45c080ef0042054c03a4017801a2f7c250801301ea0ff45c04013801a2f7c0358003000e2f4c15480f5170203bc007848b056601d45ed8fbd17aa1f0c5f1801317d615d45ee803d1df21acc5f48e910bb61bda009c00f001a2f7c0358beb09322f842458003000e2f4c15480ef01ea2e04159807517b63ef45ea85d70dee38f474886b30de50036010800f002602fc0a9800c802703d45c0800301de001c5e982a90f7a067c5f4400d97d6004c2eb80f51702000c0038bd3179600345f182a901de003c5b5849b03ba005c3d1851317ca2f545f38589094615dc7de88348027000c0038bd3055203d45c080ef00ba2fac2f0849b0efa1fea006c003000e2f4c15480f5170203bc107400780060b1407a8b8117d6008c5f1800706662f7a003c029000e2fac001802317c60b0c5ed82bf17aa0a9407780f517022fa42148013047a2f441fb800c8053001c5f5800300462f8c3208493057e2f5404382c317b60a94068806901de03d45c08021001e10540098bd103ee1eb45ef8be900522f9c05e85d702a62f2c0d780f6805303d45c0805d004206cc158873b006a1cac0924013810e017401d828703e601c435986bb0e061c3c133826500260b341ab86290e75008e00382bf17aa2fac00180ef01ea2e045f4863f0f522f4436280130c1a18443868be10d6e1cbc7a88bdc801b07dc00180f51702001c15f8bd517d60a9406f80d100d200845f0861100c63d445ee805900660ea41d78bdf0c4610842ec823d1591001e034800f000e2f8c74f8be1004600345ef4023800e2f8c034800f0942008a006c00717c601a4007800d17ce128c011c72d01c100365f4800301ea2e045f585d9055a1e8473d400780d2000c162800f17d202040708007023e00345ef400781ea2e045f4800301de0084007802317be12a42528beb17ce2f8411d8153000e043a011c003001b00345f54013854e1d2a003c1b11795000e5eb8be90afa053c07a8b810006019c034806b000e2f4c5ef842117b209345e8803b00e21acc0098bea80072fac04080f51702003c0b0802317a617ac01486c701c22f5400182bd010e1bdc5ed86fb1d221acc03b80f51702109c5ee8be5170a02ec6228be6804705845f5808101ea2e04010800f1db2008c5ef824117a2059c0a980068047122c15d80810042003c3a08409080e2f8c0788035004638fa078c0f517020aec040800f0e822f8c214863d01e21eec35e8731096e15ec28f8be482c305842be416781ea2e04210803b09160084007853500e22f8435984a70e362f9c3f183fe82c32fac04080f51702003c15a80290d8e03845ea80030dee3a44359816117be126c0cf416181ea2e0411b816080530ad404080f51702003c06f848b02ce067c5ef8741095212945f18be717c218f4214867d005206b40d981f5179a2f6c5ea83491f9607c45e8419f88421a9a0b3c0f517020acc003416181ea1f82092c03307520ec45ee8be108461ba207ac7b503562fa45f5808100ca03d45f18105001e049425080e117a21a4c5f4863f054a03bc3dc8bcf0bb607c41198e4b0df60a1c3868bd505560b045ed415f86520692092cbeb17be03d45f18be90c7e06ac715834481eb1a4c010800f034a0aa40778be90f722f3c0d180f517be123c20e8ab081eb1ee45e781a3055201845f4864301de03d45f284350ab61b3c38782ab0e462f6a07acbe5011203d45f0411f97ae190c07784a517d62f8411f81f703f62f447998bd4821f10a402e8089055a122c3f689651f8200d41d48e3e817b02f45f240d78c862fa205ecb850aba2f7456c803d17c22fa42e88bd70c861d7a009ce910e36039c0098fae817303bc77f4075979606bc1d340738b52174a036cfd31799001e5e5808101de2f5c0788be3001e01b4001874117be10840768bcf01c6001c79c81eb17ce144c3b384bd111d001e0778bd701da0e545e74003970203bc5eb80bd05760ae45f58bd317aa176c37b800317be1084003400397020acc5e580ef17ae0aec5e982bd17b60ca45f585db05722f5437b8e910d661bf472180f117c602e40a5800300ea10542138f1717b9018e007806914662f5435d870f0d661ce402e808101c23b641618bd717d62f6c077863f09323d5c1d1835d0c6d017e5f5805f17c201ac5e98b8108562f745f48081082a1284255800f0932018c07080e301f6057c0d08bce80c72fa45e985db09322e0401e800f0196) (ReplayFast.packedGroup 6 0x33e067874706f90ca667b8c2d030233720f4c67703d10b46202891c859f19bc27a84f3006505c64f88cbd165d049e0b884f5024d0b360df8347098108de06480dd09b1088e11b822312110afe2348612857b0db41a5406580ca012462942bb8cc6187215bc9bd06f10ace4c5898f1966261a158ce070c7e35f2155cb7916fe17cc5b842a78be626120cec19d0a8226c2095c10b09b1027e095809e844f089c10a8c28854b199c33585e8853b2eb42b9429584e20802149c0191669099e0ad8eb88437086c16f85d50ca6071415142658b0a0a72113c5cd1eea089c2ea4237844623da11ac0031b5d088e111891106c223e2119c9330c0224fa118c8a5108604bc431422f9a761cfc6b0422386b20d54482420f839e25f20d7c1af117507ee45e8885039e21020fbcb5d191624fa0fac7930f2907be333866d105507ae3358667192217a2091c12302f107a633c8673148d078e2b2868314d5077e4cd8b5283bb10740ef41db894a28ea0e0c1c11069075e24f847c83a710ec1a741c581fe12120e0cd5509ed06f629d89a8822f006c08b41b58efe097202cc53700b106ce219834e80771e6c01d8ddc810f198c3358086836331fc0718834835f20fc44141ad87d2326a0d5c2e503b60e7a0d2c5591bcd068e2238f11088906860dd8ef4833f2bfc361418f8c5619120c5c5f70b362d0a0bdc24d0c9900ee01d8df282e70b6c69f4167823e385c1a541618a8a0fb2095c12b16ea18b45bd412b8c4e18ac5b9409f96f22dfc3128b7c80c307c4030828d0082020c37c809f0d821abc3548ef30256082a0afc15301c215bc5a341538ada1a720a7c0990525052e28d84c90a39049613c8200823f0b0c11f410f837e0dfa086c59b182903ee172839e806f109c2e1803681ef1a143ac40f587c21752035c06b12f103c61d9840a81df0074016814281c70b0c79640d780ae3c9206ac6850d41031e718843f0183127c22e40bf844a23ca05ec11902e902ee02789d88173013c05840878766103a03bc8d70a7a150c2a4889f0dce22d477388ae80eb180c3474071957a079c67e406f93362d7a001c0030ec201bc30185fd16c101be3b08b6d0b761d843e6406d8062075414040698ae2071c41a406784e60a82031c13b0009017e16b864c80bb2544190405b85ba0962004c009185a30641438c2680b30704262403b8f3610945da4039821638ca01ac303026e3e22014c1570cf5008e0e38576804309cc3104017844604fc1904013836a274c4de8119031d00464cd8694801f1d443c1835b06c221da006c3290e861b7c5c7400b80923cf2004c0091aa20a2c68e4009851a0a2468c4007837e276a001c58715961ad45694001800e2f4c2e880030001001e02d800080072f5c1568bea8003000c00080070f8603ea003c00101ea001c001810d00162f845e787a717be002402f8e3c801712645f540098fb203d45c0800717ae000c07180cb001e3b2435986bb0e061c3c0048bd50dba00345ed40098d761c3c3598739000e2f5c00180e31c2e175c5f58be90c7e0e8c16782ab07060a145ed87f702a21a443068632800f000400180cb001e0042002c2ff064100061598bcb001600a4001800b00461acc38182b3179606a45e6800700022f4c002800917ae038c06580f517020084007801317aa00343ec40139fa6076c7d3400d83e61f9a005c00700022f4c002800917ae000c07180f51702017473e8035007a00ec0068bdc800b00840078087011202145ea8be1179a0d24298817a8003001c1598bcb0006038c06580f517020084007800517a207c400086b30d721c0c3778bd900262f5c3f38bd500160e0c1c88bcf0346074c727817d010a01b2005c0f51702003c0028bd103e2000c07180cb000e00043598e9104621c0c0098bd70fce2f5411982b31796002c7d389fb03522f32002c00705662f2c00180e301ea2e0402e80170706000435986b900721bbc5e781a303a61cec042818a8003000c07180f517023be40118001000900e61c88bd8802f004c5eb800705662f2c00180f51702002c00281a3179e03ec01186b30d7a3a44398801717be1cdc5f5401780060acc5e581a3179e03ec0d88be703522f3406680c7018a03d45c08021002e00e45ee80d708cd00e602c83a9006607bc11985d71e21005e00182b31796068c5e780fb03622f9c07a8b81084a005c5ee402380060acc5e581a3179e03ec0d88be701c603d45c083fb00ee2f743d58bdf002f2e145f2400580262f5c1598bcb0006038c06680f51702017439d86cb1cfa250c35986fb000a01dc119841507f2175c0604013800e2f641c780090017021c042873c80130acc5e58003020e2f3c0d1810b17c6038c06680f51702017439d8e7d0d6600f403b8bdd083e203a003c2b31796000c07180f517022f6c0d780390c0e000c07180f517020acc5e58bdb035e00e41598bcb17b606bc07a8b8100ba000c07180070e761acc0048bdd001600d401d800d97a207dc00180cb018e031407a8b81004208fc2eb8033135e0ea45f08bdf1cf62fa2005c2b317962f6c0d780f51702017400180e3000e39f2004c0f5170200f4004400797b60acc5e580010016001c5e880090d663a4424a87a917a5002600180e301ea3be45c04007858a03d4101825900062f6c0068bcf01f6021c5ea8e170bae03d45c080090566))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c14141ef9f32085c12a8cdb00fe1f5406581ee875b0eb4363c05707e9034634280d08cab085c36387d481a30cb432a40cf81a2033a35ec21d00ae0c8a278c63705fa0c8a06bc2ff1e4a035c10e8004826733ac64f8d1502662f0a277c37506e613121fdc3350cda13c427783fa8d77026c34746a983d21a2a2fec47708790d2616d825e85630d2415842c7858e0d2a1bec23b0d51026e35d85f91c4221bc710809b06fa1c043468b8d1aca1af4514437d9c421aec2fc886f0136388438085a709960ef436c8b8d1451026e1be854b01350df6380837d0bf91c265b785f516ed1c0e0e38ede8ab70cd42ad46fb93c2231a360c335042e0b6c1b08f9903d60a6a2adc68501ee156a04dc09b1aed03e638185f901f1026e04d85430d811aa61378200813735dc37d86bb0bf217f404d87010a920f8c64d86a881371c042fe809b0df51c0635d85ff0a5d1bee6bb86c18d7617e437d87011c4228c436089028e03388438083bd0e1223f472b88fe8e1332f443447018e021bea381c9390bea24c2354c53d0d52240c5288a2112aa297c525844d160d1c0631a8ac28dff29642fa8a608aa3154477346a985e21aa418646c18d8204bc65083bd1cd2080c5618a408dfb17fc09646fb8d7617fc37d44a389460ce237dce21145e267c65e89008d771aec71146f9946a17fc51746f789821a72379c3e30ba91bbe343811a8dab10cc58646b3888a111c20283f489eb0b7c3cb8e17042e1aca25fc4bf0ca105b627a856f02da14e235dc6bb0ceb1a34183c6750da906fe33583010606148c2e64127860e049a0a4c2cd037e052418f43e587ca0f6429246eb8dd6087410886e88dd70c74191813b0a491ba61f08525063d1b967108f7d140d043e17f8e410dca043c72946e585fe39047b2834a8dc3036c13e86de8b6f0c042db46df86d6300236ec4070ae51b465c68a46808f200402345fd8bfa1b4448988928db71e5c10b82df1c2e1c6415146d58cee19e452045fd8da238842fe886e8da3125430286bb1c451b3e0408e2f180a39d4365c3df060218da243c48710362e9c2118bb28d9325cc5cb84211b351b1e66d825e8d7b387410186bc8003051400046bd8d7a2b0a360c4fb0a02137c09789988d7b0ef436c455b8d3e0d942ad80fa8d77182404081c08d730bf400246b7819608f43e746b5865a17a2359c9a504b11abe08d81428d5b3aa432944bb8976194a354c2030ba91a9e72b89d08cb31a347be86588d273f6c73084d6817f18dc05f46598cb219d418689ea8d071b9c6d644c7907a073c45c4207840e009225dc4c709760382023c833008e111a33ec55f04b119ce16f81108cab12d433743c181920f02327c5430a7a15c2276c4ed0cdd133625f84cd01c118de09f8636814b029407046458b1e192a31ec40701c118e608c81788723137c1c84637827200ca31ac2031c39016e03e805a83c3078407d463385fe2bd419a821d1ca626f4318c11902850d8617f83351f310b861b082e08c5306e473c81e48c27098c2d2460983d21a32303ccd7094a3d3a2c5cfab103d0fa60e78ca286570cac34f429d98fe181c41a40598d3e1a8c333866300b20d32034cc7f00d20a72195c32b07d1004e2c580128bc322442f088950bfe225a303c1c716760dda2f8c2d305ba03822f0c897141a1a2a236c3930d3d11ae1fe862288d311b42f0846b08d230ba2f0cd9308de30c2236cc331b4a11b46ca45d1827a26f22dec25b04ae040c03f410983ca042432945b781de0c82009c36d066a004c5f68c4f02de0b940f2443b8876222a0b4c36d02d2004a2c5c53b00270db440f82bd05fe0cd45f68c4f1f320b5400944cf98fe15ac267458781fa02d21b2c78706c90b3e3c382ce844f1e1c113415f8f0e057a2afc7870abd02fe3c380be80bb1e1c02e432d8f0e0cb22bec7871d3d15ee3c387c08af31e1c52242978f0e0a5a2bbc7871bb515d63c38d408adb1e1c6bd455d8f0e20622adc787132d14de3c38a908a6b1e1c4e345338f0e25a2298c787135d149e3c38812899f1e1c26745258f0e254225cc78709710e963c383a485fb1e1c17e43058f0e0c12291c787185113de3c386c689e71e1c7e744d98f0e3ef2262c7871f8513063c38ee4897b1e1c77640e18f0e038225bc787097900ce3c38032896b1e1c70f449b84e60fa434e4495912e124e5c6888e8923200432780b4891f0b245c1448d8d1219542e244859cb6187223ec28305821a7a233c91f0089113e130861c887f32ac34540f1854a17ac25480f086570b04515832b16410fa630f83e90c3901163c3864b0c9a3f9c022861b1dca198c34f443b982a195434544359bc210267188f4e86571994195869c880302dc419805100e50ffe55d8527158d0ff63c385b687f71e1c318405980b2186a1fcce3d1e9d0fa62da8a4e87c31e1c09d8960857b0bfc15e43b78a96146a1d3c2171ee50e8e10f8f6a872b0d544d58e18872316f427d438f943e32b20b4c2ff02d10e162a3851a8703163c28d437f8cda0c7a1bec3e31c5d0d9e1f18f3686cb206434f41dd83ba2efc5088df686bb027c6ec41dd8eba07745dc42bf8c4a0afc32243579bb237343088d60869318f43218d82868f2a343008a74868b248c5b48d2716f50cee04c800086731a741c041478832051a19bcded1bf6105c70243338cde0cae29984a7076d) (q (ReplayFast.packedGroup 6 0xe42a68429007207bc10f8429007207bc2a58f871ed60cd42a386bd07de1aec44b44298072153401c85471f0e13441eec495069310a41a48423084a2f0a1a4cbbd084e38120fecad3157212c455f41ef8a9615341f641979c02382c3088d6a80730cd401c4101820207f435586df0179040617f8a970dc202f201cc039032e1b041728101073d065e01c81970a921ccc17385430b4d065e0f780390692158435e819718aa0c74720832304be0394180806b0a4a12544e0850d05aa0b941ee86430dd9065e07280390ac208442b181970d7a0d240f781070b6a121c35b86c90a1e26f2364cfc90c41158e35e80910756041a0cbc2410422158435e803901ca041c01783a90ac6065c17f80130d5b1a1c2bd4197807207bc2b082d505ca039410886bd020e0ea41ee802f092a3f2c0cb8643961e034a2b1c7d70a1e0c7a2b0c34903de00e42b0831d0646097c12d80e50cda0c0424a813f05aa0b94083823f0c8638f422c845509aa07722b0c2110ac2121c2b0825d042208740f7834900721adc07283fb020e190c71e845908aa1d442b146438b5e0eec0f685e505fe2ccc3114561842208740f7803905ca15840488e3d020e116422a84d50ac7077424a4561842208741a481ef007203941fd81070b6a0eec7a7874913820bfc009885e8693085c1a444af8ae212b43738e02895b12b445e84af113107be01c854303dd14de5be893d1516099c5a743a584fa0a0406580db01be14da1cec56311b10d1645688b30ac223721a1c2991d7507be01c83450646143c1a28039073a15240f78e410686147c24a85ef17e2155c250873907490e7601c8345063a0c04191813f03de39041a181070c8614341d483dd073a1252321c51f00721524268873e868b00e41a285490e660b9c2d3ce490d590d1601c83450a3e087c38e80030e6e2f0c24a87f50dc50d1601c851f043e0874108871d068a039408383a90dda17821a2c03903de147c38e8345042208741bf831904ba03941fd8643020e169c0f683ba868b084410f82d5048209f46d782a5063e143c1a285eb1c7a1b2424a8427085107be0f78038873b134437641e583ca0e7239bc7370929169e29e854908c212ce724839e820f149408344ad895a12cc44d437f86fe144201cc3350072169c18e83230cce19ac02486ae8ccb09243eb45a780720cd41fcc24f1a220e7a11ac665077500e611a80390e6631b40dc87390ca500e611a833504be0fe401c8203043e087438c85a71126225460588908ea313440f084d48e330fb40ea83f28b4f00e41fc87190b4e147401d47199c7a021c30d45a78b4e08d419a839f0b2a0fe45b3812a8b4f0fe45b385190bdd0fe611a833504be00e42d3821d0e320fe42f0471987e60eac7a743f98e32147401c83f900751c662d3851d066a1c642a281e107da1354250812b09291c6611a83350e320e7a11ac33500720b6c11a85b70caa0c74720866b13821d2428e874b8bde12523a4ce3d0c4508d61738335043e147411a8241007227bc7a745df846e15f47a7446b88d6176c2ef8da288d734c42ec8d3681a713542be80d308d51d0e7088b01165a209c5ae458b9d4a162a3a0c61d0c3e02441fe44299bda37942148baa8e7f2a7c24a473d80ae1aba39dc05707e500e67c380388877225c448843b11191ce62c98eea8d9f00c4205430988f60c2201cc039066a14743678dae8e43234c39088cc8d9f026c36740398072147404d83351b5d1cde6f68bc30bde10945b38e0487df0fbc268873587521bb2398c02f003e050a396cf2906451cae17f8005152e015c31841e58196036c0f247298e8e0bfc1674727881600ea058c0b1019620aa364cb93178a18445dd448784ba047c1cb41dd890e0772314c39f0c520e5a360cfc700fe04fc19141978d921b02057c19701f602ba158c2b11c1a36043208e048e471bb438ec54909a11b065cd8dab083e3682350c66b0775190e33585b10b66041e31b831e8073225c19a803911b2147438f86c10b4e18cc08345638c022322083c107114900e619a803883773a9457d86a0807300e40dd80e50ab506ee28e8235043e3014794801f00ae0124207812b8e3a365a083c1070ac621b2083c563119632ec43d4039866a00e446c851911ba189c6d840398a32236432180390732041c0f281bb0d4500e628c88d906e2055c65688ad112e22fc2598da9025600e425089668c870e7c6b78e49025636a43218dae8a57098c4ba4509924229ec58885090a5504ae0958cf3073d1c2e06f870a8047071c77080228e43302c462471f813e36c238ecb990836367238dc0cd08211b3e5688b7b068a17ec36785a716e51c667248cf28e2f142c18f47138d921c4a112c721044a195632a83228a6717cc08644d398ce1a2a1efc3df0a49009671d802484532a4c345421b84361b6a113c2290a65086e10d8035901600d411340bf9016134c10a85d507d602fa38ac83b116e2202183c3070d15078e33b81e2829b3fa43ce4115822a053214bc08b052d14de3a385368aeb343c2ba45779a1e15da2b6cd0f0ad91c4e6cc8da1082e36aa2d3c3350b4e087c2658c050cab015c79443619df60554181831e83df0cd43d9813f06c20b6c0f78c910ca90b1e3a982c68e23029c64445ed877619942f6470f84760802380c75313850a0e6e38ba5083636f212ac2a30542) (ReplayFast.packedGroup 6 0x8a214cc5911a99077e008803915ea199c33585430a8e1abc03d829905b6077a14cc33504bd08a635d802283bf0cd40088e4100722bd433583010a86199c2a386af00f60b544e08129052600442a1820d0d7604264568e69114904062c784408047210c45988730c1621f2008cf87066a077c0088335020226f401c8183042e0c7c6f7821d0a4a084472d82d1004619ac336821f059a08a41d885390c4618a414c810901360aac37388d91e1a2342114c335020226f431483350072060c10e8101137a0c7c33582171bde149410880111cb61c2c16082cd004619b412782cf0a3608a422284430e5e14e2167c54907ca3f6c22042c1832e188c1d586290d261662008c3350022077e2a5851b0ac1004619a810106c200e418f8183042e37bc10e8525043e08440d4801105a208fc0ef41e58a7e1b020efc38f0eca36ba03bc4050bcd004619a8101137a060c1088217035209ec01c831f1bde0874292866b0a3615241f2853d072e3534172824f1c92135c22083b1080a188403b81df0136027c00841a985aa07920cccb7d16062cc43b88b70814b0f5c25c843d15b2100c0528488832f115431041098706093c1c985710dce31345e38d17183e33b2080c33502023dec0cc83350202242c7bd81b905ce0422080c3350202065c0cc839e834316d4311411b83522bf2080c19701ca060c18c8211043e087419a81010286047408c811b0d0e13c416786291cba0d4430c853903422cda08dc183043a04040a18119032e0c6410f8217066a00e428d84f10c52207c1b58e5302320d4416085af0a7e046c610866489e3040419a851b0ae213c40378dac8ccb17f403e86d5098a101c21e45fd84ba179422144f18202060c10f83350a3636bc37e86148203065c07281830632084410b833507f604e427885fd0a7a1a1c314866f0b6a04022fec13901ca060c108833509e2142c01c840507b22c3422145378bfe19920cbc197066a14dc2b0c5410d8114de1db8196894b2d346308b26832f060c17280e50422087419a856105fa041c08e81190bfa065c40f8527094a12a429c82298a361a0a0cbc1831f9617f4072856105fa046408e8335043e084410e810705ca093c09482030072146c6d7819704522b6479085388453101c29f81db89ae1aca0cbc51b03b6065c1068c75077a08a20cbc571013614dc03781968d6f2bc435b86df0cca26140a789328dbf17cc2ff893b029e261a35bc94d127e053c4c5436b86d6207a332c5f91c42295a2b1c56316e117f60c180e50ac20cd410f8211043a041c12780390bfa110c222864389060fd22fec18304220cd410e80e50ac2041c28d422984522534155850119c6158a114c2290a02172c58f45618306093c0728319043a00e4017814307f60f642b082498492110a2b0c183043a10de017850b0285092620283b510bd077e2b88307013e01bc7074183866a00e4191831d01ca199c33583010d6e01940c182e718da095c168811e83070cd4191831d0cce039435b803900fa060c0ef8365073e066425941df83060cd419184370492066c663406f933601bc0ef85531689092619a824888a337e46a389ed1a5510de21b8541066a39040c1825717e600e421b854b063a1adc03d80e5037e0c0c22887410dbd114619a8323063a199c335830101ca01941688038886f0cd40c182499c8218a2008c5650021060e19a8323063a199c335830101ca1adc032803900fa06fc181866d1c82092416a82db04f619942b0854b0c861a7c1b28725094e146c6d785410136100c2458415136211441dd83d7086e3f9457880eb0f6e060c157cb2d1ab22db20c1c1a9089a25fc0c18b4883532ca45b9853316d103ae6a28d6919d231246f88cc11bfe0abc0d480eb156111461d584510bf9190e01c85610a960cd418e86b70646199c335830101ca019433286430a3636bc04d871e8dbf146c2b886e10a361b7a321c335063a19ac1808e4105aa0b6c13d861c84d335246b68cc519d609a46ea4561866a0c7418083230cce19ac07286b700ca00e403d807d0cda3ca41f2856106ca100c32183ba8ac30cd407280390d6e01ec18e83231e520b6c333866b060201943328e4105aa09ec0df85610a7a187437145fd95b217f2371c5710dbe1b8604d809f0556266c70546df9c1a0c1c04f456180720cd418e866701ca1adc03d83231e520f9416d866b060201943328e4105aa09ec03e81bf0cda002c1dd84490c3a158404d809f055623547428b1916c5158601c8335063a1adc19186670cd60c0407280650cca390416a82db04f6187418385608ccb101433246b7866a1adc12f46c98b022d62360c5710d051af64c58b7b151a29a44118b7e8d6f0b9416a8335063a199c072803905261adc1b2840712391ade19a82d51c820c7418082db04f619ac30e86bb115a21f446e8873117e078c0d246ab908e2124428884f05c22162253c66b0cce1a7425386228c87129c34e45a79f8e01fc0248322896312c41a4456392662d24541826714b5158604f8db28a6f14dc53343f983ba0fe43764293863a096c180823e80d70a4c03544b18e6a0fca212c19506990fe628689e287df373c2128db887bb13441f683dc81f72f0c68a8c4b183e33aa01cc039066a0fbc1fc832280730cd41f780390276391c07d807e87df00e42a3803907de10a62a5851887df))) (q (q (ReplayFast.packedGroup 6 0x215c46488d102ba2352052c33500ee199c18f80110d0a039401c80eb0a96146c31780fb06de0dc4052411d85ce242c25f855c81f70cd4075854b0a36060c057821f1b5e026c09940eb805e0cd400880770cce0c7c0c1821d01ca00e407d81431f0e0f6421b8549088e03ac221407780220cd40c180af0422087410f80e500721a7c1b7837100ee00cc08386e90a4a146c07d831f0d5e047472e81490972111420381ed0aba0b9412e414998421acc22184cd01d71284349407780220cd4072869f06e20dbc0c18217015e08441d282bd043a00e401780770a9606ac28d83650916100c251843d07ae0ebc298857b1fca0c640ce83930bce047c25f83350356060c10b80390a96146c21e8fe506c202bc10883a5043e10542a081911b5e026c57880eb0f6e273c15782a7130d02764558e57114501de008833501ca1a7c1b8836f030600e407d81a30a3601dc1eb84b9088d01de19a8183043a00bc0d18143063e19ac01c80110a36039410b80af04220e9415e80fb0d3e052420a830b016e027403b8486826722b445288c91ab2227204ec46d0266027404d884283470cd401c801101ca060c05780fb0d3e0dc41fd83d903460c7c2a4853d0cd606a425985730d3906a617283650806110423b83ba834700e41ec8319076605fe285844282d3116430d40af81ca004419a81830422085c05786eb035605fc3338169063d05fe560869f06ca396c16640af8306087410f821101ca004401c8335002605fc33386630d0a0c7c057851b028600bc07d848718ea3f2c1fa847f0c4103ee03e824f096615741cb40af8306085c0088335043a05fc333831f015e004c07d821f042200e40728f87020e0f642a486850346396c0d08ad908b215743498e7283472bc41cc83971c92093c3498441076211a20bfc0110026060c10e821f042e084419a803901ca3e1c34f82991cb605fc28d81a90d5e0c7c25382b30d261acc0d141a98d3e0dc41b785b50b5e31d40da83f505ca12e41b2844509521a720bfc21704220cd400880e50d3e396c1b7821d020e0fec2da81970cde129c29e855d086a0b940da40fb8306085c10880e500220cd407d8667063e05fc375816982d206ac3178e5b059a15720bfc33501f6199c18f80110d0a060c10e821704220d8430680130352146c0a1811902fe396c15d41a9859e060c10b8011066a087407d8667063e004c094821f042203947c381070a7a23643428203058206a472d81cb03420e7c22c82e50ab90b061018399039606a61608a83126639bc5a4417f835209ec0bf8268859f03ec338868a81f7060c10b821101ca004419a8ac10d3e396c07d86eb03560d94166c459034103ee008833501ca1a7c1b8836f0306085c1088ac11cb6087401c814905320b3c28d82cd09720acc18f86af015e16bc07d81a2859b00e400882cf0a360b3419a80e503060a64560869f0292085c10e80b701f615741728011066a060c10b8ac10d3e084472d821d016e146c4e78856859f0cd40088ac10306085c16680e50d3e0dc41088e5b043a087c1018f87020e0fec2da866f094e14f42ae857305ca31fc46c839f03962324160c2c11f362cf45ac855316990b3619a8039002203940c1829915821a7c0a48371042e084472d821d059e146c16a853f05660c7c05780fb05990b5601c8011059e146c19a80e503060a64560869f0292085c10e8f87016e10fc07d855d0d260b9415840fb8706392407d42cf80220cd4072869f06e2060c10b82111582396c10e810707f616d433784a70a7a0b362b98c7f060d0b062c086c918162d5a159c66b032e149214cc07d049e12cc1b242299f2e0b0c5ad85591681077e38485f90bfe2d92008c1df00720b9c781801083bf0cd40ef87b300220c8c10e89bd063e151c01c8c0501ca0d84292854505a214ec160822906a6008a114c203072e090446c8397058a1adc6578a631816296a0ecc1e1072e353416a81d901c1077e00885470022077c0728543043a087c10b833503c200e40a183430452093c1cb839f06a606e416683690a4e151425b853b1842164421e84a9080e0b3c14c82b2859f07a41588f7d16de3af45bb42cd8022077c2a1821f066a08a4127839f043a050c01781e1059a1d141fa42cd83be004419a8229049e0e7c2c982cd03be00442a183350452093c1cb839f0e1600e410e8143005e104c2c8843c859b004419a81df0452093c1cb82170422396c1a9820d0d7614ec01142c38aca1a62114c1df043a00442a181430232085c18c820304520d442a282610586210c42b89b311390b0e19a81df043e004407285430632085c11486330a8a00e410e814302320d4413b836b096e30840f0834d0a4e110420382c195261a2429b86fa8533210c1a28925113908a60ef821d002208442a181430232085c19a831904520e5c1cf8e5b0372136c161825c8453077c10e801101ca150c0a1802f042e0cd410f820300720b547e5829904520b3429d82c0859b0b543818d4d0b1a201c27942c1805e0b040ec84b7088e15141fa42c1858a00bc2cb85450182187c390877701362bc446c86df119108a619a801100720b5407281e1058207641cc81c70a7608a2160c0e1096e101c222422980220cd41cc859706a6151406082288533077c10e80110a86050c14c83530e1614ec0088fcb005e151422e82298c3e) (ReplayFast.packedGroup 6 0x4401c807500461324329808d858a3df4046402380220394101821f001e06a446c8857110e210c01182c9029e14fc44e41a99c462954096417991b22e44468415d8aca1a5a08ec6bb02b9043e0ef82aa81cb00440098039063a19ac396807b05de16dc072825f13821872046c00f070e222203bcabd0b02230203ac077043a085c101801300ea043c17f89bd0c620d341a8826106a61934162811d011a237208ec28f10a23b04426410f823a06a203ac10f05fe01dc10e8013137a050c00881d902d60d341a9821f03ce146c6d78cfd00ea1c520a6c5f311b104c62ff86fa821f004403b821f021e003c1bc81e7023a34046ea807583f617fc03a410f801e043a03bc013063a195403b411d8026146a087c37903ce043a03bc66b09960044720837903ce146c0078d211b7234046ea803d8b861c52009c543002608741088039007a047403b824f0c99043e38a8cf881db35846ba8289187d01de134831f01da1d1c03b40ed8c6e12d41ec8248811b388443a403d8022079c009821d043e085c1088039023a00f403e824501da0c7c09c808d0e8e18dc25a854907b214f405280db01ba043c26b83fd087a19bc2028686811b0044009821d04220de404684b5010236343e38756811b00441bc80390026085c10f81e7023a00f412280ed063e093c358821d042204c404680811b1a088c3c787c706521fac16487de8263152429e8103027205e41fe818081db080c17f831906f20dfc1de83e50102172c0a6403d823a004c1088039002209a418f8139007a1d1c31b854907b214f405280c901ba04c201ec13903ce0de403b863707b214f431c81550ae2003c3738dbb19c2340c5d18cb1157a03b401e8e671d8909a617f831900ee0f941bf411d823a1c5a0bcc6370b6a17ac42f412b8776127c22d84d70192029208ec013042e004417f831903ce152429e812306f2003c0bc410585be2732069c8bf039e221a009c543002501e6347877880ef14f403b4075917e22b446e81e31d7d00e60088039023a169c06480790fee0414069872d043e05840ec8495025607d403a877884bb105c6de41e5883a10646db41d985fe26f40dcc63108e104ae6c38d8d08463612083c107073904760ec82ff137a390410e821f04223e6401c8011023a034c0a187310e7604647298471069a03744e581b90b2e102c2a2853b01823d3c0b3812b112611ac21d41e190ae22747d1884283b304740d4c01106f206a20dacdcb1abe18446eb41a9801e36220d1cf1b0bdd06765948fe114f506466dc8ba1084e37520c0ce310c3505e64738bff10863df4422415d813e363a08ec0d30a39041e3028603118d034e2a18038819f1aec07d409d80063752038cb0f09aa037c13d80d2807300440f380390e8e033c0388df500ef1d543ba878d0eae0b843b74071811602340078bff0e9d00e600880390d76041c7cc82ff00e214640838f99042e01dc4f487b3013a14f42a484d102b901c61bc8d8910b601c2083c01100721aec08382ff1c8226f4729812902b2210c08bc8bf1926221a083c0110072040e35d887d10e60be4072c6bb001e215c43e8fe111a9027633586cb0ba50196065823e8073004401c8f99042e1ecc17f807713d202747948655003e013c15082a304da0b7428c8495001e0de4072840f0e26019429f84d081cb177c1f78ba0813b00e47cc82ff023901de2d38cdb02060a8a01cc09d0a32079403b821d016e087c108809d0e3200440f385210072041c072852500660c7c08c8117186a33f466f81811071045e29081e7022e11c406480dd0aae3f1c393411786f205242078117069e04aa0a4c20d105a3d3a072c02f0b6a050c4de82b70c36116c07241178962093c122892f114e0e3c19b89ff0bee280201cc4950022079c03b821f013a087426881070072050c08c83190a421834258821f042200442d3824f048a032c06487f7029211c413d4039937a0adc0078038820f045c0aa409d813a01dc10e8211020e15242da802f096a004408e82ff0cde1a1c7a7853d07622c8c2ab80a4823b004429e811c813b01dc108821d020e12d410f8011013a0bfc0bc4183819214f405241798a7a00bc052823702bb147c2f08549095d027610e821f002202720a4c51f114e0e3c1348a05140617fc4ff409d8a7a00bc0a48549016e02720a4c3790b6a079c18c853d0cde15c4338800f0dce340c34c8abc823b0de428f80e5801e0192057c0db01920bb2052c17508e10276007837903ce05e43558bff106e20e4420883b095a0b24300864880ef0044191831d1c8219ac1bc80131e521954024861b092a148471e800f1b722e8420d8dc480cb15c43738dd28073134424a8521095a373a009c0111c8214f41bc800f0ae21b9c6c5401180ee151c03b854500ee004419a80e50ab6078401c811d015e019410f82170026150c05286710a76027407dc8d5116621f4464889d17ee215a057c011066a039403b81e10026019410880a50cc6085c24280ae813b1a2c29b809c81d7260c27e40af83b215a43514065815e004419a80e500ee156c1918af50cce19ac180869f00ca0dbc149409d8ed60272057c01100260cd4072807703c200bc00f854302860c7c33380a58d3e0d941b783710ad20ce203bc0af01ca004419a81830422085c10f821d00ee1a1405281070a363e1c6d7809b11b2)) (q (ReplayFast.packedGroup 6 0xa340f8819e809b147c0c181d901da05d41908c550cda19ac1808511009a0656298861a82eb060c1bc80ed00060d3c2a481750ef200646e84175800605d20c1c0ed05fe001462a8049030601fa0bac1e71a2a0dec55e40ed846e0bfc002804900fe18c424b40d381a6210a035c013002200bc129825100d6152c076849506f2336c290810703be34b46c08c4b05460a343c7406b8022004c0178251049603b411b817506421f5c28f866d0a221524026806a82eb03b40f3849506f201241a7807f0a3e0f040ba8779199622fa0bac379020e07a41148dd481db0bfc002804900fe03242388195023203240ba853d0c6100e61ab80ec805f147c00880390a3e00bc2a4824517622b9c12483a90e461782124c7470c6e1ae2122c4d106921782017c011005e08de290803980721252017c52107ba004417f8245043a00bc24184b10bc100be29083dd0a9a14fc2f085ef069208dc78d802f0149091629083dd0a9a001439881fd0bc217bc78d8348848302f423842358e8602346f2422f850608bc5ce84211b6908be2138419173d08a6346877883d73c940f583ec83b31aec1bc81d883fb1cc439d41e587d60f7a072c379025203940f2828303a63752076c0ed045d07be30183470c022dfc534826716a107ae1f9866300d9077e2908dd483b31de40ef41d587fa023c3a0401983fa384446c40138026151c00c41b5845229da0ccc3b31c7e159a0bcc17910e623741ad8886823b234431588dc80cb06dc2de80650b4d027e46c88c9114a17042f0409191aa21f4464861310ad01d60ae88dc80730de400781071ba9006600980190e8e0bfc2e889bd0dd63e6400a85b50a82186c224897b0ce210941a986e700721a644578e15116900e64508529116100ae06f8d28804713f44524019802600441bc80230dd6023c00c8027012202043a0800f06ae1e02011c02b0072027c011821705be1e5c6488256804700e401183db1c5d008e009801106f200e4015809f00620a040f581b50d76081403a8023077a0eac1d483d71fca066408e81d50b3617142e485d91b82357461d8611051626220ccc3791bb2358c6e4897703b2177434b4023802600440158039013e1aec2a5837903d600c414081b5040a0e8400f854d06f201d405981ef023a06640ea859b04520f342e28d5b0b9230e4101802284532a54512896b176e2bf20f7cdbf1ac61b5c73b8976836b1aec2a584050482146c0da41eb805600e404f80110d761de204fc01f005e00c43a0809f1f32085c16f826d05a208fc12b409f9382193201cc02b013e00e47cc879703d61b6a01cc0130056088404f81ef007107660ea8a86836b06d446a403980620a0400886bb06f2152c71784950ef201d428b8db90072357a04fc5b5013e186c7cc82490db507564c38b7316f2208c531419996522c9c3168b3080730f2c01c411d91de2a3a087cc6f16e5027e00f802f0062075414c874108b209ec4e080cb13a900e6594852b14f500ae153801106f2004c01582ab076a00e430d811d0022003a01cc02b076a0ea4009854b055600441bc840509a2186c35d84950a2e1de43a18dce8057004c12e81d9021e066401780310056148c2a580110d760de43bc809f0072085c0db84391bad066612e802f00620764015810f0a460ebc009854b00221aec16885e70ef23e6418e86710d7a080c1148198821f004c0878245063a08d412e854b043e097a11ac5b1046a179a0ecc01106f2004c12e86bb04d20a242a58779013e0762144c91d1ede07ba134c10f0026152c122831d043e09a212fc0110d76027c3bc803106f209146df8f990eb60a0435e8d63196625da122c66d0d4107662908dd6821f004c1d5854b07721124008825d0d760de43bc82af0996090404f81d91b7e376410b875b021e349458c85c316d109061d5854b077217ac16885e7063a146c12282410bf9076635d80398ef2076401c425d8b6a097c30d41e584ba07946da84231b8509766e3825d1ba1097e1d5845900260acc144825f08790ade61f8dd108de36f2159c54b09a2125428b8146855f152c26582698a2e09a2155c09107621baa03aca8316e2296c03a898480db01b40cb42a78a9a004a134c4d103de09a20cdc19b05450a662da861a852716c42f64289876e004a134c43d028e125212fc4d700fa110a0a3c337028e379420e8ddc84b72e946e8841f1b8d093e0018dd884930ec448e41f59aae0a6a0efc00306b903960fa88e303bd023604680e5163d07ce6908db90b8637520cecfc50339008e35d897701061de41bc830b063a347c17785bf00820a2c0f980230f622564105867f0de2198427286a482931c1c0a441d98d76027c3bc81d91cee2df4598810f09d22c0a111c86b1659077e187885d06b20d6c4f941b784be06dc12d41d98d76027c5bc8aaf1a1a298a0cecb2915fa35645a040399506296c5b482f9007103961e283cb15ed02361e383cb15b901d64118b6880732a0c7f08984804706744ba4013802200e4009807500460bfc72089bd1f32080c10e8631069a0d441a982610e0e023446c88571c26221a046ce41043e080c17f8f9901ca388c3478a55011a232a072c85514aa214a046c15d0c7e0a3a011c0750026004401182170f661cb402780e5011a0a8a0d4c21f12e1008e03a802301cb21f443988dd1086099c29d88b28047) (ReplayFast.packedGroup 6 0x2c0048bf3046500a62d7800b005201b402082a500e32fcc30e406d800600441bc8013043a09441268243001e1acc2f58b131baa35cc6eb8db90c7e1daa020c009064100a600585af0c3a00a45f982368053205c00580090b5e01b47fb861d17e629341908fc905fa036c0bb80288017004c00480050b5e1d1c2c5800b0486000c01fc5eb080a0bf40938180806f24d4464400d800a1d1c2d785eb0bd2101417e867b02d6187413b84b6801701c40098009000a162c121824d0bae00442a281e70a7e15c43738c9d198638246898d471afe01dc0fd800d0c7e0572004c009027a0e14004800b00260c6c01b8253033500de00180090016205c0098317063608a41f084050b5e110c1d5861a8017002c004813d0709008e1c3834114e5002e03e800900260c5c18d80030022002c0208253049600dc011841506f20ac4007803e808304dc09d813d0d66010411d807903b2110a03cc405102e0f82020c01104b217ac0858405102e01e41f0400b80fa002409d813d00260c5c18d80030e8e01041f084050a82002c12586b3088638a414c400b800600243a3801306360c5c020800b07c101f62a68008807f375c6ea8d211a7207cc56b400b880a17aa004c0130012092c129800300fa002c01b803e8017002c2f5403f8c120ac446c4037836617aa011c42f0bd5002600983170636000c004803f004604e409f8549010e00dc1ec842b03be205c1148636810f142c0114037888610142038543006d01e62d7823b040209d42d140379fb6135c12c80c5047618da011c03f0e62008c02b8642804700fc1c0803f0022004c004807901760c6c09483790c121de446e8db9187a2e846ea8d2102ba00dc31f802280f316bc23d861a807f00fc287803f000601862858446807f018401f40718a8a146a030c73100ae0fd42d7847f0c3500fe0018441088e146c2a2853b0811008e1c38023156d002600983170636000c3a38009008200fc021c3d90c6d01062d78106807f00241de81290b5e1cf4338868d005f14044524009800600240178101088500be0048013062e285c18d8011005e07bc12c81ed0a86182401f40238aca008c1c3865f15362aac1c88aa2807f04a401ec4dd004500e63fb8f48805f000c50b8009080a111c28a853b00260c5c18d80111c6e07b412c80af0481002650b874700260c5c18d85af0006004400481ef04b208ec01784430a3604e428186370a9204aa017c00909561d1c2d78405080e10c40f686371c6e3fdc62184d70fee00bc01c8609048a07a445283cd03c100e60f38db91a0200f4690402f8d1e251c46e40098e8e16bc2208447080a146c281863703da0492001c02f0a8e004401c80030d7605e2001c0130072000c008830b0012010466d825304a2092c0028379007e1fd40078dc71a4630fc6ba8d3b03e20184073824e807f0de403c8d23190e30fc6ba8d3b1b7a010c14680e903e20aa410586f50d861c3401f86be8083004401c8009092a000c0178041042e001419083790cd601c43c8825b0b1e0272038c3f70c350106008801300720024020802f00e2087418a80870a8607aa043c013062a084401c802f0e8e151457386ac80e31254001800506f2003c64387f504b602740e28595187e34140c2883d108631e441d40418bc200e4017804116ce163c2f740418a86067a004c0130072004418d8317001201241a7807f018a032406685e1008207f42838c5507fa217a020c0030822051c0208c5507fa1a1c505404183720392004c013062e0c6c01c802f002201c41238e170012013c6998545016d002670b8003053e00242f0808703fa015c62a850d0fea1bb404f8bb10082059c3c7809c813f11e40ea8620810f385c2a2808707f201041a5878f045d021e70b80870e9101c6009831b005e0964038804f0a8a34d2038c01300720c6c12c8317005e004403882a104e2027c0fe805718aa07540ca409f854209c424a8545013e163c0ee851d18aa04fc343819880e317840d081fd00ae31542a48bb107e20ea41fc81ef021601c20d0c545013e06842c783f883431c6c1fb82ed01be0ae40d0840c813f17bc1a484a1162900e601785470026027c128824b007208ce152832080730044009802f013e094c128824b0466178466d8049062e01fc06580cd0fee0a8c01c4245944a2a541ad8b0282c30adc6e88d751bb2190458040398bd61aec2eb82450ef209fc71e853b02c200e2122c34b0d9e09f2119ccdb054608cc19082378cce2932119c0491c8e0c5c1a7807f019208cc11b81eb0a1a165c29e852c846f125406685430a3a1cc42058146846711c42a18630813f00bc2a3809e845316bc11d829483df042c7a483c905d907a64d38aaa83c733fc559419181be00ac4934161846607bc2b1409f805e150c04f41078476049204fc107013e120c1f6409f8022027c1bc81910bc1041e2f0819f02c200ba04fc1e3000a080c083809e83c7178439881fd03c6068e28e81a283c707f40cf85e0820f125408386a88323003c28e819083bf17ac0ecc5af04762fcc2988622833f14741a4418391aa03b42d288c882eb22b40f188dd10fa221c1a2892a81db235446c862711b901ae46c8fbf110d013646483cb114901063fb802b09a900be009801100d6000c0178cdb04a60944125804d085205f41858d2d189636046a480411de6)))) (q (q (ReplayFast.packedGroup 6 0x4a016c00d0006002c36d4013801a085c002800305be0a8c027807100a6002c39881430b721bba006c00d00261ff2011cc610a020f345754013801a000c009817b00160bfc3a3800500c604dc02083fd00ba186a006c02d001a087c2ea8f6b0de616dc395400d80160bfc008800d0046150c35d88dd00da234458d8a67035e2ff2011c0110026003435d802d05fe000c011800504060934729865102b2130c2648033007222943b88ab3131224f40c48b5a804700b400582ff0006004c008831b01de059c0c88022801b004c001817b000a00bc00580110a7a0032017c00502520044001802d0e0e002c04b894d114a00e40178033848a2bbc48c8e65152900b600582ff0e8e000c009801100f200b410f8f6b042601ea016c013000601e4026802d02f6000c00582ff0e8e004403d85430b6d00b6009800302f6004c008804d000601e400582ff0e8e01ec2db803f04b20b5c38081ff006200b400e80330d0e13b2019c6bb006500fe70b803e80f7059c0c880750cf90136009800300f2002c02685450a86193432583ed0c8a093400287311e8a1d2a03cc25117920d3c002404d8006004c0bd800b05fe1d1c002804d18aa04fc3a083fd04f2186c31b805d8d0e25ea026c005001607f43988521081e17bc4a688968067029406e8465006500de54b80750179002e17f800300ba1aec0058037042e0b7c2a38541000a0a8c0c9834d00de0d4c16188dc806f002c02e87fc8017000c01b800b042e0b7c00282a3040a194426180b8801700dc00185550e0e000c009817b0022017435d803700060bfc00585eb009a101c2028747000a008c62a8637027e1ad4196870f0ce209842a4853d00de1aec46e869903c609143e48af2809b2d5c52d8b71155623d459c4023800a0bfc3a385b7152e01d4318855f004500de00187f9009a150c01b4077926a03645a4407581b609f43a9404d80220bfc02e800b0006004c01b817b13de004402e86bb05fe001462a813f0a7a00ce28f81e7006602942b8806f0192351c7008e0b1a2634ac661807f056a022424c8e4f178100de00882ff00ba002c2f586bb112e01d410188a5043e013401b407585fe00142db87310322102a02ec00305fe1d1c0098011041a3d3c13c805d0e0e05ec002860900ea18dc202897b08b617ac33882470ca212ac46e806f110e1a642bf835b14a501d600980031e9e083413b805d02f601d43048005002208143a38731110e193416282470bd6101c070864b098603044d6816e80eb004c0018f4f00ba05ec002870705fe3dcc020851b080a0eac2f5824b0885017600980031e9e27944f7400380ea1aec00188d8806b087c07a80351936326410a83e70cd2198c12a80b103e9000e03a86bb11ba01dc03a86bb0006017435d88d080e309bc0384077802201d435d88868007155400140758746000a038c21705fe004438082d3053501b65598b1b155d01765d4887280830bfc3a3801300220c6c09d813707c20ff4020405385fe004410b827302220b4c3804041824a09e401fc2390e01003617f8747027204fc05283fd0ea609e400640038022000c4a6817880673eac23881c3069900be1e6802e801b12d442f400984a60992001c01100121aec00187790065000e00480030a82151c35d806f007e2372001c00d042e0bfc02e8013000a1d1c00180410c6e010c20285eb049605fa020c2ff002200240208053058d01762d9837c8083003410b80050026010412385e50bc61abc02782a2808300240018407001a085c00282ff0e8e0104029c2610d76060a020c3510ea618c42f88022807f235446c83bf10e500e638a8a5b16e22ff45554029965225d453d8a37176e2a6a006c009001a1aec014400d8026003418a82430636002400187471ca63eac2f5840505fa049c35d88dd0aca03b41a28694806703b403a400d802200240068102805303b4048402380f60962006c0090ffa0044001800905fe002c00280230a160032011c0ef152e18c403d825916aa00e41a5400d8022002417f800b0bd6000c004801105fe002c0068747000a04e409f832d0d76101431b820104c2060a006c00505fe0044077872b152e18c403d844703de0962005c23d02a21c02004c0130016002400682170642000c40b83030602199c10b85af0bd20b44123803301520a8a006c00b0a96002c1c28013001a09441088003004600a42218c210af23d3a014c0230006002c20284070a8211747a740238a9a002a006c0090052002c2a5800b070a004400980030012002c3a38005042208742a682510d66162c12185eb001a101420381db0fee14d2005c009000600440058217102e285c19083790cce0c0c303802307ca15242a181550a7a193c0f38123039217c41518d330b0a09b407080ff01421104202805c8047002c0088a170046146c29d860902e9008e009800b042e002419083030602199c40b85af000617a47a782d1048e092c01982a300a602ac22380c70a76075a005c0130016152401182430bd614f420440238012008c014c5af00e208ca011c0030012002c2a48013000a090c2c585af000a1d1c01f400b8022002c00980090b5e000c40b80290a361514020824d048617ac2f48c8d080a10b417e861d0ce2239c1bc800f04c23f2406d81570cf6056434688dd02c2008c34b863f06822a32020c5af0c3a) (q (ReplayFast.packedGroup 6 0xa601d821f0406003401b8011004e23242a580288077003400b8027115204cc00b8049063a06fc01d4049801a1e2a01dc027002e0c8c09d8043063900de1d180370a96009a01cc11d11b1009e01c853b0022003400b802705fe3e6401d89bc807301242a78039004e005c72082ff1f3226f410e821f001a0044318834d06a61c1c031806f11b100e601380171c8226f4094821f0406003401c8049801a005c01382ff1f32004405089bc807300fc03b8039163d00fe04683fe8073172432d859b09fe2c9a014c19d036a0f34014402d87da125428b84d10469009e01c8017001a00440168027007e00ec10b8104807f003400b80110076089401f403b825201f2013c53d004d00e6013800d0a7a00ec099402d8a76009e01c8027001a00b201dc0171f0900e600685430072009c00b804901de03ec10b803b0e5901260068039004e005c3d980fa8073005c0d44027804e19ac30e82610022003401c888680870c04032403b809206da013c027074600de0068132804f009c00b8f990022027a013c017063d008e0778036802f005c011813d001a04cc00680170f16008c18b831b044d008e011800d043e04cc2a580168047003400b83210cd6152c2e78132802f0034013803b0046005c03c8317042e000c10a8c99017e38bc0b386630b56015c7a3805b0aee07d41ba815309b1005e0068027002e00ec02181330a7a008a021c217017e00d44f18e2e8047003400b8023005b227445688b3117e2fec46a4023802e00ec094802709ea00340168543004500fe46c889d11a2229429988c88047236446484a50be6008a016c003001a009c00b803b062e085c0088215193202fc717866300ae3d1c01f806d0c62016c1a680b906a60a8c1628387110d005e01d802709ea085c00680111ed623643c5802d01220134099831709ea085c00b813903ea0ff41388e170c6e05a4021805b0172135c151825300c1013624a84d10a3e3844702402d809a3dac2a1802d00c501e629e813280db11f4004803f04b20b4c34f83770ad61a7201fc11f0d3d00ee0138217000a00340088078804f000c0368027012a0c6c18b8087015e02942db873102ce1b1c01f8075152e0464318804904b22d540de851b18ea12540d1803a807f1934022853b0c96094c1748ad9007e0c22057c087012a0c5c18d800300da02942db8731006e0114054c0c10c9502960088095013f04a4006809e812b01b4043817b0009021e006802700da004400180870a7601ea043c00f019d009e001806d043e3dac2e785d50b56017c04380570a1e278c0a18095040a009c22f80e102da1c1c2a74087843e173c335832080db003403680870265018e0318ab4810f01b405280ef1df60c5c18d800d010e00447b588d910ae21cc443889d11a222b445288d5108601c416485a109be1f6c04c8167070e0c9c1928bee814b00340368133001a004410f8f6b000a01c2036c011001a01b4050c129013f150c03ec88710ae227442183e9117d01b62a1807d00d90276002812705f901b6008800d010e01b446c800d01232c74468406d83ce01b4580898b127e07dc04c8c12810f239c2c386b1016a02dc12c80cb003a08fa03ec003043e17540028d790cce07943f2869e8047046c2ce807d0eb6008c15f8adc80ff15ac1bb407d99aa043a01dc73113c6103c01d407b910e22fc42180531cc901e643e8013110d01c643e885710e6221c5db88d480df3efc42b406d910e215c6978e1a80c72aac5578a950a662a6a02ec61d0c3e16d422e405390fa0d54439404d9b3e013c033400d801a087c020cf6b0d7500fe220814b088500ce34285af036217a2007c00f0cc6187430d864d0c96270401880c0801f0cac34e400d8006003c35d8fe70019003e307852e801b070433a400b8486311a001c00f001a087c0018f6b0aaa002c01a86da801f0044005800d043e3dac081400d80220034005800e805b21f4009cc5d10e50036001865d001a151c0098011121e002c5398ab7140a0034133853b1549004e00886e4801b004c008800b001a1aec3bc802d16b62a0452987991302085c62e402d8022002c00686bb0ef2004c01986bb1cca210a009c0110016003435d80031566281455b8a730026258c3cb82611729004e3bc8a050f3229ca006c0110016003c00688bf022600360058609000600343cb82610022004c46e802d02fa21f40208872805b21f410788428027281455b8b9514e50036008800b001e00b4008800b001a00fc0198b5f1502294c5538b5716b226042cd867f0d2e283c1ca8012806705f4019887310fa2374020c2f90cfe0e2434b8699070e07440e68aa9055a1e243c280c30662045419f4033940a2adc33f8032807f08341308bf3149a19c401f8a8114a63864553403f806600e64398e1910f900ce5028ab714e60694551402d929a00b4006800b041a3d3c5f985eb0a8238c2016c54d001b1834008800b000618ec0068779119221f443982f9067a098410688d10b361a04197888707120e1c55e80f30d8a1a5c009c5db0b8d00364a6820d17e63d7c526400b8006002c006821b0022003402986bb0016000c3cb8e17042e0b7c151800500e20bfc3a380130a8e15041f08193074211c44e5802d082a096432881d3086601bc2288e0a80270034001800b002613d2017cab3127a324c5ad40138a92) (ReplayFast.packedGroup 6 0x8e2d7802280df026c2dd8603092a025c22b8f4f0261013e2fa85ff0ffe2d2c49c8cb7164900ee03285490d1e17fc7be804f1f0e05c201ac03b06f6342c4828035147101b62278b9480cb019431a800880bf0484346404f9f0e2502004c041001214ba01ec44904c21882006cf69122a0442004c03d001200342ff889a801b0024685804e801300f40048e210bfe21c2004cd0b007a017c006848d078e12541e6837b0d7601b43688c79001201bc0e780710b5e01d429e802280eb1a6c51a40718d362982037ca2d14a214f421a406d901a27f2027cb8d143500f6710800d009e17d40408f7d007a0704368403d80be2804528803d120501960018d7680c72e344cc404f801a013c2758d0b0c9a0b7c4068952809f017c685800313222674474803d8c9a0b145c1400d807a000c031800d0bfe26d42ff8917009e150c56d404f997e2b92006c063009e01b403784eb1a16253c006837b00c901be031806d19ce342c47d812f143101b603180031a162652006c05f001a1aea031c04f0006018c02085430bfe32ac35d806d1efa01bc37c8b2f05e220d46238353045a0cba037c3cd108232e472b8a4280db27141e686a6801b006c00640638a8612341e6868b0cee19e4514404f8006010418385ff0dfe277407c8cb90a86088a01ec03d0c061c1c249403d8d76000c0318673009e0dec1838817038200f44dc404f8d7619cc001837b060e205c24881c1009e342c4d140659a16289a031c7f90d760524183405f8082017c29740618b36018202fc05f0d1e026c2ff800f1c45017e020805f0259013e685895b009e2412030c2090b8d017e34785ff1efa3e1c46d405b8bfe185202bc5ff10c1013e1048099183101362da8196809303f414b400f808a193417182d905d6192c2be83710d3e1a8c33384bd0ade3944007404384e6167c566401b84e6367c00d853d1eda19ac69e8f82807b13ac4b6403b82421a2a01ac12f09a500be1b685a9189e13e41cd402d9166113444e402984e60aec24d40238d0a31fc34f85e7038e1b7200bc36f1069004613084491e39003601a86ba8013203447f40059e6e026a001c0030a82008a001c00300121d1c00b81c10006001401180170a7a14ec28d80110052002402189b705fe3e6410b8747001a00f4016803b00923004135802e80930dcc017403d802e00340048003000a008c342853d05fe04a401e866e8053005c4db853d01de1cc4004805700520dcc2ba404386ea05ba016c53f00590046008800d000a008c29e853b01de04a400482ff00922a5c0ac811700850126008800d002e0014011853b025216bc7fb807c80470014094800d0046009a01dc24b0bc6110a017c05b0c7a17aa014c00905fe3e6410b80170d0a1d1c06b8057075a18c4388834d06ea131425c84070bd6092c2224023802e00243a382ff0006001409f813901a214145624005802e000c342800905fe1d1c4de80050b16084410b800b0486394c014802302ca0bf42bd83b312f60a4a014c009000a08741088747002e1ca42d8809c8047004400680231086221c45f88ad19e222ca011c00d0012001400b8003042e00443a384cf106a0d4c46c806f110d0026001802f0a8200ec0118009001a004401482170f663ca402782a31086221c45f8053058a0e2a014c011001a00a201dc53d005f000c011801700220a72011c5450012003401782170f6604a4011853b1152009a01ac20d18fe20d4136807e8047005c01789b70a860034004800300221ecc10b80f70e5a23243c5804f05460b142f8856b01aa0d4c1c38034801300242a6800d113a0024011854b114a005c18a8541130613ec4eb83bd15862322011c0090a82003400b80030076229401188c900920c84101800b033a0f3444e4049801a012201dc54b001100d654a8aa31ab22a6a017c00d0022000c014c029002d008e2aa80168013004400b8003001219ac63f8685162d0026008800d00f6003400180170022008c00482170051008e3428c7f106a15ac071837701e2132449b40098a8a14ec008800d002e000c0118029005e1a14190854301de11f40048731075a06ec07b88d91c6e1e2c01a803b0886111c0f68c7f0d3e130412c403b9192117c01f8495081632d46ee8de30c0223543db8c730a26142201ac003002e1a142a18011001a008c01483210e6238dc3c5802f01de11f400483ad01ee147401a844103da31fc12c856b0be100d600180170b1231fa017c6850b5e31fc1998f4e805300cc03840239ffe005e01480170076005c01a80290a7e15242a682ff005e008c17f8747137a0014108824d00ea017c25d402f800600a42338016805300d417f800d005e00a410b83a7000a1504024c129004d00a601a802f00521ff2017c00d0022221c014804d002e15140088035042e001409482ff001a3194130804907120d4c1a68159005e061c49d8d71127d00a6014854d002d00a601a82ff002e00a4026821700ce3e0c00280ab0c61013600b85450022003442b8843110e236424788be809307dc2638d71035d00d600b854d0069010e4908e69125100ee38286da806f0b1404940358022005c006854500f500a62a48016804f03ac4524017802e00a417f8f991c8226f4013803709c500a601380170052085c4548037001a00ec01a81328077009c00b80290f6604ec7cc82170085))) (q (q (ReplayFast.packedGroup 6 0x1c46c8027117e001446a844d1c2a22b2009c00711b2001403b80030706215c00d889d005a004c010884300ba2bb423983bd095600a40138025117e034c0f38c0d031a02dc22582308053215c001805711be053a010c013000a1ff2009c00500ee006c01688d500060164038805b00263ad45c488c904063ffc468401b800a235442b800300b2006c3fe807105e6014c7f0401b8006016400d88c9108601a4026401b800a215c001805900261ff442188ed0099004e42b800300b2018c0384007801a001c464863b000a235403b88b3113a00b474280ed0c4a2344456855118fd003601580030025001e0018059000e00342a6884300260c4c10180370a8a22fa009c54d00f50036003800511aa01dc0168c2b00c9001e00288d5000e01c402d8e1910e5001e42b82c90c76000c02c8383000e2274006806b00a20a3a006c00511aa080c7ff80f511a2125431285fb07a9001e42b800511aa01dc459844d185623444ef800300b218ec1c18028800b000c02c8383001a004c038800511b2001c00d8f6b04060c34177882110ae01ac7cf8e128037234444e800311b2232402a8c0b021a080c02b88a50a96006a003c077001a004c038800511b200ec46480070b5e38c47b58f1d0042080c1308e1310ad00ee2d7800300b201dc006800511b2004c03883830b76001c718802110ae015c014c06b00a2384a003c0230bae000c02c8de111ba019c4394005802601c403b800d000601640028f4f142e38c442b800700be2322003cc5b1c522caa002c8d1002601c40018059000a19cc101804a800b00a400680070046215c0018059113a01dc1c187851192015c0c588eb061a0c4c44b83c3079a0f4417b82f50d4a229436980050a8604d42a58047068a15c445f8099039e079c608400790ae22742d48f6b0b9a080c1de881d007a001c4214029800601640068077002601c4014887300763ac2009c00300b201e475a80570406004a006c00d00e2153402980771166210c0ad80031d6e016203dc549046101d6038800300e900362a6800d009b1524452400d9086000c02c804d119223b442b8ca9001a3282026c00300b204bc02640778a7a229429d88bf0706000c02c851b0a8201da03cc00300de016203bc84303ce05146474065936e234202fc20900973ac4439403b84063dac02b403580ca22b2011c0350d1a008a01ac0230cee19e43e9402599de0092011c023010a022429d8543102a3d6c404402380461dcc042876d1d321da2011c003004615043a640238a7a01643b1808501063dc2004c023194e00d401d868f010217d42ff8009171a2b8457281c11efa2ba2004c5f5171a017c004807714f228a44b783550006012c4dd405f80be01de1e686d880bf1aec0048b8d1612285c4b740098006251402f894500060a14347809b0bfe00ec004886080eb3ad402c40739d6a01c202ac055119e230c2ff88d080e321f45c6887880cf0d6c4e483890596019a012c025040d01be4728f6a80d304bc65083cf1541019e1788d0d1dde3ac472c849d034e3fc201ec9b3007a2bb2031c2091d69003e1b18646800b1524031800500ce23542a588430a2a22b445f847511ba193400782c51706221a033c0050a2a22b445f854900cb14f430688b3005a3852031c0050a2a22fc46c88ad0a7a22cc2a98c1b0a922272015c87300060d7c02c40058a961a3c002802b0a5d009629f8024800b0f8c00240599aee218a013c53b0006151c02c85430462009a016c02d11a9016635d854500b1017644e8b05108501663838f810b5217342a18140800308c4000405580aa341c46440558bea053201bc1cf071a00dc0c6404d95420134650405184c20d4c32b404b9d6a080c1c382191e31011627082f10d9a0c445c38c94807f28546684031802a09fa003c54d007e1c1c022803100aa014402c8541007e017451f801f011e02a432584cd02c6001c1a6866b0c3501162a3803f00ba3cdc1ed854101523e0201fc54700ba153401f82210b5201142a58c56807f01742a6800303f2080c0188a6d003e012c2a0854b01523d3c022803f0a2e0d247a285ee807f000c32c8abb007e24d4563405d802a26fa02ccfcb0c9900c60fc8003045500267f380450c9a192c085849f0062002430e86630dee1a7a004c2b909ee15bc351854106ea3f240044031808a192c24f864d0216030402e8031057213dc13d837500b1016e42b826310f9015e67a8856809f34bc46c40498092215a026c3bd040601ca024c89d028a08c405a833b1085008e01585471f0e1a3c015809b0c061254026805b0a82008a01dc54d005500d62a5802a8067151c015c00300661aec032802b00c600ec01a8ae3009100d601d8063006a013c2ff88f110a900ee01a804f00ad00ae01a804f007600cc35d806500c6019c0348ae3005501a62ff8f7d05f5019e01a85ff009e019a031c0350b76013c2ff80330d76018c37f8945142e255a033cf7d13e1013e01a860300ca025c24a404d8b7604c2019ce21006a180c2dd84930bfe019401d86bb0c12025c01986fe809309cc03380ab014e013404583050ada13bc229861e805709cc0888067009a022c05583050ada00ac024400d85de080c0064035806a1aec032853f0a8a01a4183403580ca152401a403b80060194347803b0a8a1524032809b0c06125404b806f009e) (ReplayFast.packedGroup 5 0x1600282610002001c46a8f5d1ae201944644005800a221c000800b04060b6c14d400b8002002c0028173110d002e00288870002232416d800711aa229400180590ee2227418980ad04610006007800711aa000c02c88570002004402d828b0015004600388d500062294009801100ae185c32d85a111a20f4c56140118006016400880728027001c0018059001e080c005820300e9000642b800711aa0004101801300b60a42009c2030023001c0018059001e002e00a823106250006000854d000e00040058011002615042314013800e007c05980cd0a821182008c007001e004446a801500b6004c2a084768027003c002888717e2013c6124011802a00c414080df1715002e00388d5001e000400a805b0006002c60b8c2300ae16b4140400b800e003c000800b113a235400a805b002212ac2394011801e00144438d6717e2013a005c01500620a040658c368003215c00380030462051400080110016012405b8587019a007c22f8c71050e3202005c0030462004c240800b0baa015a008c0030002215c008801309020a4400388d50006279c02b401380060514118800f18e2015c07a8521192d004600181450462001c02480b70196033400e801f04fa117c63d400f8a86151c421800300b2229465c88728017000c1898058800f002c464800300b2001c0378070800f002c464800711b20014443800d113a003c01781cb0022151c34d88be80230014443800f001623240038003104200bc0e5800d00ba100400083670a8600642c188be801f002c46488730006016446e800f0a8e14ec2a188b3114a08c4022400f917e003c421800b1192003444e800711b220847b5885700ba080c58380110521003e45f88dd001623242d48541116600fc009400b800a221c00180590b76003c46e800b10e6005c038836d0086015c758401790e6002c42188ad0006016400b8cb91149005e2a1853d117e284c459400b8b76001c2a6889d0016234402a810d0027152c452400b80160014443800f11ba1e2c63f86850d3e06ac5d6855c8017003c46e8005110e001c46c878b0026215c2a588a50a9a22741e6800b19aa2342005c0170d0a002c21a80a302bd004e439800311e20162007c8730046001c46c86910b76001400180590f0a004c2d788d100aa00e47868cb3031e01840074013802601b40384013800616ec00288870026080c52480568037001448688868027000c7588058800f00147c38886800b01dc459800511aa001c464859d0006016445684e70f9621ca003c013000e236400180590706009c45f801b113a153442181e7035a22940a28ce50a42323a00dc0771166)) (q (ReplayFast.packedGroup 1 0x10410180030009001e0198008800b387402c4001801e22fc006800711aa00d4001800104620422000c001000e15342a0802c80030004002801b11b1) (ReplayFast.packedGroup 0 0x2000c003852e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25444 : (runProg 6 (evenMask 217) (s25444,get4 s25444 0) p25444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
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
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h107 h110 h116 h119 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s25444 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z859,(R Z5438 u91 91),Z859,Z859⟩,⟨Z1791,Z6925,Z1791,Z1791⟩,⟨Z2678,(R Z7837 u44 44),Z2678,Z2678⟩⟩,⟨⟨Z194,(R (R Z4832 u12 12) u76 76),Z194,Z194⟩,⟨Z1074,(R Z5570 u124 124),Z1074,Z1074⟩,⟨Z1957,Z7122,Z1957,Z1957⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z365 71),(R Z4960 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),(R Z5750 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z7457 u44 44),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3506⟩,⟨⟨Z654,(R Z5296 u124 124),Z654,Z654⟩,⟨(R Z1605 u91 91),Z6713,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R Z7728 u44 44) u116 116),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4667 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R Z5459 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,Z6973,Z1828,Z1828⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z285,(R (R Z4861 u12 12) u76 76),Z285,Z285⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5621 u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u71 Z2010 71),(R Z7170 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z427 65),(R Z5019 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5778,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z7535 u44 44),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3647⟩,⟨⟨(R u7 Z707 7),(R Z5323 u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R Z6852 u44 44),Z1659,Z1659⟩,⟨(R u57 Z2518 57),(R (R Z7752 u28 28) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4112⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4748 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z997 84),(R (R Z5476 u91 91) u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1867 u116 116),Z7009,(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z2888⟩,⟨⟨(R u7 Z316 7),(R (R Z4888 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5693,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2067,(R Z7279 u44 44),Z2067,Z2067⟩,Z3373⟩,⟨⟨(R Z487 u76 76),Z5055,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5812 u107 107) u124 124),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7614 u44 44),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3824⟩,⟨⟨(R u71 Z746 71),Z5377,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1717,(R Z6878 u44 44),Z1717,Z1717⟩,⟨Z2570,Z7776,Z2570,Z2570⟩,Z4296⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4796 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5500 u91 91),Z1023,Z1023⟩,⟨Z1921,Z7059,Z1921,Z1921⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z333 71),Z4926,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R Z5720 u107 107),Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z7367,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3428⟩,⟨⟨Z625,Z5237,Z625,Z625⟩,⟨Z1566,Z5854,Z1566,Z1566⟩,⟨Z2413,(R Z7658 u116 116),Z2413,Z2413⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z804,Z5405,Z804,Z804⟩,⟨Z1750,Z6895,Z1750,Z1750⟩,⟨Z2632,(R Z7801 u116 116),Z2632,Z2632⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4583 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R Z5443 u91 91),Z882,Z882⟩,⟨Z1803,Z6937,Z1803,Z1803⟩,⟨(R Z2691 u20 20),(R (R Z7849 u44 44) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4837 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z5580,Z1079,Z1079⟩,⟨(R Z1973 u118 118),Z7145,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z369 71),Z4978,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1282 u91 91),(R Z5756 u107 107),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2173 110),Z7462,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3545⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5308 u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6743,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2485,(R (R Z7737 u28 28) u44 44),Z2485,Z2485⟩,(R (R (R Z4043 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4688 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z910,(R (R Z5464 u91 91) u107 107),Z910,Z910⟩,⟨Z1837,(R Z6981 u119 119),Z1837,Z1837⟩,Z2828⟩,⟨⟨Z290,(R (R (R Z4869 u12 12) u76 76) u107 107),Z290,Z290⟩,⟨(R u7 Z1135 7),Z5639,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2021 71),Z7220,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319⟩,⟨⟨Z440,(R (R Z5027 u107 107) u124 124),Z440,Z440⟩,⟨Z1358,(R Z5784 u124 124),Z1358,Z1358⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7549,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3670⟩,⟨⟨(R u7 Z716 7),Z5353,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z6858,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),(R (R Z7759 u28 28) u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4770 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R Z5481 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z7023 u44 44),Z1871,Z1871⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4892 u12 12) u76 76) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1197,Z5698,Z1197,Z1197⟩,⟨Z2073,Z7295,Z2073,Z2073⟩,Z3384⟩,⟨⟨(R Z492 u76 76),(R Z5208 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1487,(R Z5826 u124 124),Z1487,Z1487⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z7628 u44 44) u116 116),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3868⟩,⟨⟨Z754,Z5381,Z754,Z754⟩,⟨Z1725,(R (R Z6883 u116 116) u119 119),Z1725,Z1725⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7781 u119 119),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4321 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R (R Z5506 u91 91) u124 124),Z1049,Z1049⟩,⟨Z1925,Z7073,Z1925,Z1925⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z337 7),(R Z4937 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1227 84),(R Z5724 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2100 57),(R Z7384 u44 44),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3446⟩,⟨⟨Z635,Z5264,Z635,Z635⟩,⟨Z1581,(R Z5858 u124 124),Z1581,Z1581⟩,⟨Z2435,(R Z7674 u44 44),Z2435,Z2435⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨Z808,Z5409,Z808,Z808⟩,⟨Z1755,(R Z6899 u116 116),Z1755,Z1755⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z7810 u116 116),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4640,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R Z5447 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1816 u107 107),Z6943,(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2735⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4843 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5596 u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),(R Z7154 u44 44),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3211⟩,⟨⟨(R u1 Z389 1),Z4990,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5766 u124 124),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2186 u122 122),(R Z7472 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3551⟩,⟨⟨(R u110 Z682 110),(R Z5314 u91 91),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1638,Z6818,Z1638,Z1638⟩,⟨(R u110 Z2493 110),(R Z7741 u28 28),(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4712,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u20 20),(R Z5468 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1849,(R Z6995 u28 28),Z1849,Z1849⟩,Z2840⟩,⟨⟨Z295,(R (R Z4876 u12 12) u76 76),Z295,Z295⟩,⟨(R u7 Z1145 7),Z5646,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,Z7262,Z2044,Z2044⟩,Z3326⟩,⟨⟨Z460,Z5044,Z460,Z460⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5788 u124 124),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u110 Z2330 110),(R Z7590 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3696⟩,⟨⟨(R u7 Z723 7),Z5368,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z6862 u119 119),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R (R (R Z7765 u28 28) u44 44) u119 119),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4245 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4777 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R Z5489 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1898,Z7038,Z1898,Z1898⟩,(R (R (R Z2929 u116 116) u119 119) u128 128)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4896 u12 12) u76 76) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),(R Z5703 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2077,(R Z7303 u44 44),Z2077,Z2077⟩,Z3390⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5212 u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5835 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2401,(R Z7641 u116 116),Z2401,Z2401⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z778,(R Z5387 u107 107),Z778,Z778⟩,⟨Z1731,Z6887,Z1731,Z1731⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7789 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,(R Z4332 u91 91)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4810 u12 12) u76 76) u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1056,Z5516,Z1056,Z1056⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7089,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3018⟩,⟨⟨(R u7 Z341 7),Z4947,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),Z5738,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z7416,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3488⟩,⟨⟨Z644,Z5270,Z644,Z644⟩,⟨Z1589,(R Z5862 u124 124),Z1589,Z1589⟩,⟨(R Z2448 u107 107),Z7698,(R Z2448 u107 107),(R Z2448 u107 107)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),Z5416,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,Z6905,Z1761,Z1761⟩,⟨(R Z2665 u119 119),(R Z7819 u44 44),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4650,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z5454 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1821,(R Z6957 u116 116),Z1821,Z1821⟩,Z2764⟩,⟨⟨Z267,(R (R Z4852 u12 12) u76 76),Z267,Z267⟩,⟨Z1114,Z5613,Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z7163 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z418 65),(R Z5010 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5774,Z1322,Z1322⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7510 u116 116),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3632⟩,⟨⟨(R u110 Z691 110),(R (R Z5318 u91 91) u107 107),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z6844 u28 28) u44 44),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2507,(R (R Z7746 u28 28) u116 116),Z2507,Z2507⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4739 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z944 84),(R Z5472 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1859,Z7001,Z1859,Z1859⟩,Z2850⟩,⟨⟨(R u7 Z304 7),(R (R Z4884 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z5661 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2057,Z7273,Z2057,Z2057⟩,Z3355⟩,⟨⟨Z476,Z5048,Z476,Z476⟩,⟨Z1447,(R (R Z5805 u107 107) u124 124),Z1447,Z1447⟩,⟨(R Z2347 u125 125),(R Z7601 u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3800⟩,⟨⟨(R u71 Z739 71),Z5372,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),(R Z6867 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,(R Z7772 u44 44),Z2556,Z2556⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4783 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5496 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1909,Z7055,Z1909,Z1909⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4901 u12 12) u76 76) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1217,Z5713,Z1217,Z1217⟩,⟨Z2081,Z7332,Z2081,Z2081⟩,Z3417⟩,⟨⟨Z599,(R (R Z5220 u91 91) u124 124),Z599,Z599⟩,⟨Z1557,(R Z5845 u124 124),Z1557,Z1557⟩,⟨Z2407,(R (R Z7650 u28 28) u116 116),Z2407,Z2407⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z794,Z5399,Z794,Z794⟩,⟨Z1740,(R Z6891 u28 28),Z1740,Z1740⟩,⟨Z2619,(R (R Z7796 u116 116) u119 119),Z2619,Z2619⟩,(R Z4356 u91 91)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1067,(R Z5542 u107 107),Z1067,Z1067⟩,⟨Z1951,Z7109,Z1951,Z1951⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z361 71),(R Z4953 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),Z5744,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,(R Z7444 u28 28),Z2136,Z2136⟩,Z3500⟩,⟨⟨Z650,(R Z5278 u107 107),Z650,Z650⟩,⟨(R Z1601 u91 91),(R Z5868 u124 124),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2453 u107 107),(R Z7714 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5429 u91 91) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z6920,Z1773,Z1773⟩,⟨Z2671,(R Z7827 u44 44),Z2671,Z2671⟩,(R Z4548 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4572,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5440 u91 91),Z864,Z864⟩,⟨Z1792,Z6926,Z1792,Z1792⟩,⟨Z2680,(R Z7843 u44 44),Z2680,Z2680⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4834 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1075,(R Z5575 u124 124),Z1075,Z1075⟩,⟨(R u110 Z1961 110),(R Z7128 u28 28),(R u110 Z1961 110),(R u110 Z1961 110)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z366 71),(R Z4961 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),(R Z5752 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2166,Z7458,Z2166,Z2166⟩,Z3517⟩,⟨⟨Z657,Z5299,Z657,Z657⟩,⟨Z1606,Z6719,Z1606,Z1606⟩,⟨(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R Z7729 u44 44) u119 119),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u44 44) u46 46) u64 64) u176 176)⟩,(R (R Z4040 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4668 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z5460 u91 91),Z907,Z907⟩,⟨Z1830,Z6976,Z1830,Z1830⟩,(R (R Z2771 u119 119) u125 125)⟩,⟨⟨Z287,(R (R Z4865 u12 12) u76 76),Z287,Z287⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5623 u107 107) u124 124),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2012 71),Z7173,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R Z3261 u119 119) u125 125) u128 128)⟩,⟨⟨(R u65 Z430 65),Z5020,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5779,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2295,(R Z7537 u116 116),Z2295,Z2295⟩,Z3649⟩,⟨⟨(R u7 Z710 7),(R Z5326 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),Z6853,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2524 57),(R (R Z7753 u28 28) u119 119),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4749 u12 12) u76 76) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),(R (R Z5478 u91 91) u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1868 u116 116),Z7017,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z2897⟩,⟨⟨(R u7 Z317 7),(R (R Z4889 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z5694,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2068,(R Z7287 u44 44),Z2068,Z2068⟩,Z3375⟩,⟨⟨(R Z488 u76 76),Z5198,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5815 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2386 110) 126),(R Z7616 u116 116),(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3825⟩,⟨⟨(R u71 Z748 71),Z5378,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,(R (R Z6879 u44 44) u116 116),Z1718,Z1718⟩,⟨Z2576,Z7777,Z2576,Z2576⟩,Z4300⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4797 u12 12) u76 76) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,(R (R Z5501 u91 91) u124 124),Z1032,Z1032⟩,⟨Z1922,Z7062,Z1922,Z1922⟩,(R u121 Z2955 121)⟩,⟨⟨Z334,Z4927,Z334,Z334⟩,⟨Z1223,(R Z5721 u107 107),Z1223,Z1223⟩,⟨(R u57 Z2091 57),Z7370,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3441⟩,⟨⟨Z628,(R Z5245 u124 124),Z628,Z628⟩,⟨Z1571,(R Z5855 u124 124),Z1571,Z1571⟩,⟨Z2415,(R Z7659 u119 119),Z2415,Z2415⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨(R Z805 u76 76),(R Z5406 u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1752,Z6896,Z1752,Z1752⟩,⟨Z2655,(R Z7804 u44 44),Z2655,Z2655⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4584 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z5444 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1813 u107 107),Z6939,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2692 u20 20),(R (R Z7850 u44 44) u119 119),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4838 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5582 u124 124),Z1082,Z1082⟩,⟨Z1977,(R Z7148 u44 44),Z1977,Z1977⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z370 71),Z4981,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,(R Z5757 u107 107),Z1288,Z1288⟩,⟨(R u110 Z2175 110),Z7465,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3546⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5310 u124 124),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6744 u44 44),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2487,(R Z7738 u28 28),Z2487,Z2487⟩,(R (R (R Z4044 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R Z5465 u91 91),Z915,Z915⟩,⟨Z1845,Z6983,Z1845,Z1845⟩,Z2830⟩,⟨⟨Z292,(R (R (R Z4873 u12 12) u76 76) u107 107),Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5641 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z7227,Z2030,Z2030⟩,Z3321⟩,⟨⟨Z446,Z5036,Z446,Z446⟩,⟨Z1360,Z5785,Z1360,Z1360⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7561 u44 44),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3689⟩,⟨⟨(R u7 Z719 7),(R Z5361 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z6859 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4773 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R Z5483 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1874,(R (R Z7032 u44 44) u116 116),Z1874,Z1874⟩,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R Z4893 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,Z5699,Z1202,Z1202⟩,⟨Z2074,Z7298,Z2074,Z2074⟩,Z3385⟩,⟨⟨(R Z514 u12 12),(R Z5209 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5829,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7634,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨Z758,(R Z5383 u107 107),Z758,Z758⟩,⟨Z1726,Z6884,Z1726,Z1726⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7783 u44 44),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4323 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4804 u12 12) u76 76) u91 91) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R (R Z5508 u91 91) u124 124),Z1051,Z1051⟩,⟨Z1928,Z7076,Z1928,Z1928⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z338 7),Z4941,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1228,(R Z5730 u124 124),Z1228,Z1228⟩,⟨(R u57 Z2102 57),(R (R Z7393 u44 44) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3469⟩,⟨⟨Z637,(R Z5266 u124 124),Z637,Z637⟩,⟨Z1582,Z5859,Z1582,Z1582⟩,⟨Z2437,(R Z7682 u44 44),Z2437,Z2437⟩,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),Z5411,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1758,(R Z6900 u119 119),Z1758,Z1758⟩,⟨(R (R Z2662 u116 116) u119 119),(R Z7812 u44 44),(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩,Z4412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4641 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z894 84),(R Z5450 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1817 u107 107),(R Z6944 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨Z247,(R (R Z4844 u12 12) u76 76),Z247,Z247⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5598,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),Z7155,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3231⟩,⟨⟨(R u1 Z392 1),Z5006,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5767,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2207,(R Z7483 u44 44),Z2207,Z2207⟩,Z3606⟩,⟨⟨Z683,(R Z5315 u91 91),Z683,Z683⟩,⟨Z1640,(R Z6825 u44 44),Z1640,Z1640⟩,⟨(R u110 Z2495 110),(R Z7742 u28 28),(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4716 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),(R Z5469 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1851,(R Z6996 u28 28),Z1851,Z1851⟩,Z2847⟩,⟨⟨Z296,(R (R (R Z4881 u12 12) u76 76) u124 124),Z296,Z296⟩,⟨(R u7 Z1146 7),(R Z5648 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2047,Z7265,Z2047,Z2047⟩,Z3351⟩,⟨⟨(R Z461 u12 12),(R Z5045 u124 124),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z5794 u107 107) u124 124),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2332,(R (R Z7593 u28 28) u44 44),Z2332,Z2332⟩,Z3753⟩,⟨⟨(R u7 Z725 7),Z5369,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z6864,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R (R (R Z7768 u28 28) u116 116) u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4778 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R (R Z5492 u91 91) u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1900,Z7041,Z1900,Z1900⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨(R u71 Z326 71),(R (R Z4898 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1209 84),(R Z5705 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2078,Z7308,Z2078,Z2078⟩,Z3412⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5213 u91 91) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1553,(R Z5837 u124 124),Z1553,Z1553⟩,⟨Z2402,(R Z7642 u119 119),Z2402,Z2402⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),(R (R Z5388 u107 107) u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1735,Z6888,Z1735,Z1735⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7791 u44 44),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R (R Z4335 u91 91) u107 107)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z4811 u12 12) u76 76) u91 91) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1058,(R Z5519 u124 124),Z1058,Z1058⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7095,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z342 7),Z4948,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),Z5739,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z7427,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3489⟩,⟨⟨Z646,Z5273,Z646,Z646⟩,⟨Z1594,(R Z5864 u124 124),Z1594,Z1594⟩,⟨(R Z2449 u107 107),(R Z7701 u44 44),(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),(R Z5421 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,Z6910,Z1762,Z1762⟩,⟨Z2667,(R Z7823 u44 44),Z2667,Z2667⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R (R Z5455 u91 91) u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z6959,Z1822,Z1822⟩,(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨⟨Z268,(R (R Z4856 u12 12) u76 76),Z268,Z268⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5615 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R Z7165 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z421 65),Z5015,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1328,Z5775,Z1328,Z1328⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z7513,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,Z3642⟩,⟨⟨(R u110 Z696 110),(R Z5319 u91 91),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z6846 u28 28) u116 116),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),(R Z7749 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4745 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R (R Z5473 u91 91) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1862,Z7002,Z1862,Z1862⟩,Z2878⟩,⟨⟨(R u7 Z305 7),(R (R Z4885 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z5670 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2059,(R Z7274 u44 44),Z2059,Z2059⟩,Z3357⟩,⟨⟨Z483,(R Z5049 u124 124),Z483,Z483⟩,⟨Z1461,(R Z5807 u107 107),Z1461,Z1461⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z7603 u116 116),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3818⟩,⟨⟨(R u71 Z740 71),(R Z5373 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1706,(R Z6870 u44 44),Z1706,Z1706⟩,⟨Z2560,Z7773,Z2560,Z2560⟩,Z4276⟩⟩,⟨⟨⟨Z88,(R (R Z4789 u12 12) u76 76),Z88,Z88⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5497 u91 91) u124 124),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1914,Z7056,Z1914,Z1914⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4902 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1219 84),Z5714,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2082,Z7334,Z2082,Z2082⟩,Z3422⟩,⟨⟨Z609,(R Z5221 u91 91),Z609,Z609⟩,⟨Z1560,(R Z5848 u124 124),Z1560,Z1560⟩,⟨Z2408,Z7652,Z2408,Z2408⟩,(R (R Z4004 u12 12) u76 76)⟩,⟨⟨Z798,(R Z5401 u124 124),Z798,Z798⟩,⟨Z1741,Z6892,Z1741,Z1741⟩,⟨Z2620,Z7798,Z2620,Z2620⟩,(R (R Z4364 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4820 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1070,(R Z5549 u124 124),Z1070,Z1070⟩,⟨(R u110 Z1952 110),Z7112,(R u110 Z1952 110),(R u110 Z1952 110)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z362 71),(R Z4955 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1250 57),(R Z5745 u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z7446 u28 28),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3501⟩,⟨⟨Z651,(R Z5281 u107 107),Z651,Z651⟩,⟨(R Z1602 u91 91),(R Z5869 u124 124),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2454,(R Z7716 u116 116),Z2454,Z2454⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5433 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6921,Z1787,Z1787⟩,⟨Z2672,(R (R Z7828 u44 44) u116 116),Z2672,Z2672⟩,Z4560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4580,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z869,(R (R Z5441 u91 91) u124 124),Z869,Z869⟩,⟨Z1794,(R Z6928 u44 44),Z1794,Z1794⟩,⟨Z2683,(R (R Z7844 u44 44) u116 116),Z2683,Z2683⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4835 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5576,Z1076,Z1076⟩,⟨Z1963,(R Z7131 u28 28),Z1963,Z1963⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z367 71),(R Z4965 u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1279 121),(R Z5754 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2169 110),(R Z7459 u116 116),(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3519⟩,⟨⟨Z663,(R Z5301 u124 124),Z663,Z663⟩,⟨Z1614,Z6740,Z1614,Z1614⟩,⟨(R u110 Z2481 110),(R Z7733 u28 28),(R u110 Z2481 110),(R u110 Z2481 110)⟩,(R (R (R Z4041 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R (R Z5462 u91 91) u124 124),Z908,Z908⟩,⟨Z1831,Z6977,Z1831,Z1831⟩,Z2826⟩,⟨⟨Z288,(R (R (R Z4866 u12 12) u76 76) u124 124),Z288,Z288⟩,⟨Z1129,(R Z5630 u124 124),Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z7176,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3317⟩,⟨⟨(R u65 Z431 65),(R Z5023 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,Z5780,Z1352,Z1352⟩,⟨Z2310,(R Z7538 u119 119),Z2310,Z2310⟩,Z3651⟩,⟨⟨(R u7 Z713 7),Z5346,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z6854 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2525 57),(R Z7754 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4750 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z999 84),(R (R (R Z5479 u91 91) u107 107) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1869 u116 116),(R Z7018 u44 44),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z318 71),(R (R Z4890 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5695,Z1182,Z1182⟩,⟨Z2069,(R (R Z7288 u44 44) u116 116),Z2069,Z2069⟩,Z3376⟩,⟨⟨(R Z489 u76 76),Z5204,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1484,(R (R Z5816 u107 107) u124 124),Z1484,Z1484⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z7619 u44 44),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3854⟩,⟨⟨(R u71 Z749 71),Z5379,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,(R (R Z6880 u44 44) u119 119),Z1723,Z1723⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7778 u44 44),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4304⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5502 u91 91),Z1044,Z1044⟩,⟨Z1923,(R Z7064 u44 44),Z1923,Z1923⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z335 7),Z4931,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1225 84),(R Z5722 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2093 57),Z7378,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3443⟩,⟨⟨Z631,Z5246,Z631,Z631⟩,⟨Z1577,Z5856,Z1577,Z1577⟩,⟨Z2417,Z7668,Z2417,Z2417⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z5407,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1753,(R Z6897 u44 44),Z1753,Z1753⟩,⟨Z2659,(R Z7808 u44 44),Z2659,Z2659⟩,Z4400⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4594 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R Z5445 u91 91) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1814,Z6940,Z1814,Z1814⟩,⟨Z2719,(R (R (R Z7851 u44 44) u116 116) u119 119),Z2719,Z2719⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4839 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R Z5584 u124 124),Z1088,Z1088⟩,⟨(R u7 Z1981 7),(R Z7150 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z386,Z4985,Z386,Z386⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5759 u107 107) u124 124),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2177,Z7469,Z2177,Z2177⟩,Z3547⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5311,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6745,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2489,(R (R Z7739 u28 28) u116 116),Z2489,Z2489⟩,(R (R Z4048 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4701 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5466 u91 91),Z917,Z917⟩,⟨Z1846,(R Z6990 u116 116),Z1846,Z1846⟩,Z2836⟩,⟨⟨Z293,(R (R (R (R Z4874 u12 12) u76 76) u107 107) u124 124),Z293,Z293⟩,⟨(R u7 Z1139 7),Z5642,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R (R Z7253 u28 28) u44 44),Z2041,Z2041⟩,Z3322⟩,⟨⟨Z450,Z5042,Z450,Z450⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5786 u124 124),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7562 u44 44) u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3691⟩,⟨⟨(R u7 Z720 7),Z5363,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z6860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),(R (R Z7763 u28 28) u44 44),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R (R Z5486 u91 91) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1879,(R Z7034 u116 116),Z1879,Z1879⟩,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩,⟨⟨(R u71 Z322 71),(R (R Z4894 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R Z5700 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2075,Z7300,Z2075,Z2075⟩,Z3386⟩,⟨⟨(R Z515 u12 12),(R Z5210 u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5830 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7636,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z768,(R Z5384 u107 107),Z768,Z768⟩,⟨Z1729,Z6885,Z1729,Z1729⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z7785 u116 116),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,(R Z4325 u91 91)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4807 u12 12) u76 76) u91 91),Z141,Z141⟩,⟨Z1053,Z5511,Z1053,Z1053⟩,⟨Z1931,(R Z7078 u44 44),Z1931,Z1931⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z339 7),Z4942,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1232,Z5734,Z1232,Z1232⟩,⟨(R u121 Z2115 121),(R Z7395 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3471⟩,⟨⟨Z638,Z5267,Z638,Z638⟩,⟨Z1583,(R Z5860 u124 124),Z1583,Z1583⟩,⟨Z2441,(R (R Z7683 u44 44) u116 116),Z2441,Z2441⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R Z5413 u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1759,Z6901,Z1759,Z1759⟩,⟨(R Z2663 u116 116),(R (R Z7813 u44 44) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4643 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,(R (R Z5452 u91 91) u124 124),Z897,Z897⟩,⟨Z1818,Z6950,Z1818,Z1818⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨Z263,(R (R Z4846 u12 12) u76 76),Z263,Z263⟩,⟨Z1103,(R Z5606 u124 124),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R Z7156 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R u1 Z398 1),Z5008,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1316,Z5770,Z1316,Z1316⟩,⟨Z2279,(R (R Z7484 u44 44) u116 116),Z2279,Z2279⟩,Z3609⟩,⟨⟨(R u110 Z685 110),(R Z5316 u91 91),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1649,(R Z6841 u28 28),Z1649,Z1649⟩,⟨Z2498,(R Z7743 u28 28),Z2498,Z2498⟩,Z4076⟩⟩,⟨⟨⟨Z35,(R Z4724 u124 124),Z35,Z35⟩,⟨(R Z942 u20 20),(R Z5470 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1853,(R (R Z6997 u28 28) u44 44),Z1853,Z1853⟩,Z2848⟩,⟨⟨Z297,(R (R Z4882 u12 12) u76 76),Z297,Z297⟩,⟨(R u7 Z1148 7),(R Z5650 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,(R Z7268 u44 44),Z2053,Z2053⟩,Z3352⟩,⟨⟨(R Z462 u12 12),Z5046,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1431 84),(R (R Z5800 u107 107) u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2334,(R (R Z7595 u28 28) u116 116),Z2334,Z2334⟩,Z3756⟩,⟨⟨(R u71 Z733 71),Z5370,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),(R Z6865 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7769,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4781 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R Z5493 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1903,Z7044,Z1903,Z1903⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4899 u12 12) u76 76) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1213 84),(R Z5707 u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2079,Z7309,Z2079,Z2079⟩,Z3413⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5217 u91 91),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1554,Z5839,Z1554,Z1554⟩,⟨Z2404,(R Z7647 u28 28),Z2404,Z2404⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨(R Z780 u12 12),(R Z5395 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1736,Z6889,Z1736,Z1736⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z7792 u44 44) u116 116),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R (R Z4336 u91 91) u107 107)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z4812 u12 12) u76 76) u91 91),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1062,(R Z5530 u124 124),Z1062,Z1062⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7107,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z343 7),Z4951,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),Z5740,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2128 121),Z7437,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3491⟩,⟨⟨Z647,(R Z5275 u124 124),Z647,Z647⟩,⟨Z1595,(R Z5866 u124 124),Z1595,Z1595⟩,⟨(R Z2450 u107 107),(R Z7703 u116 116),(R Z2450 u107 107),(R Z2450 u107 107)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z5425 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,Z6918,Z1763,Z1763⟩,⟨Z2668,Z7824,Z2668,Z2668⟩,(R Z4505 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4665 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R Z5456 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1824,Z6964,Z1824,Z1824⟩,(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨⟨Z269,(R (R (R Z4857 u12 12) u76 76) u124 124),Z269,Z269⟩,⟨(R Z1125 u118 118),Z5616,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1997 7),(R Z7167 u44 44),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3258 u119 119) u125 125) u128 128)⟩,⟨⟨(R u65 Z422 65),Z5016,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1336 u94 94) u122 122),Z5776,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7520 u116 116),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3644⟩,⟨⟨(R Z699 u94 94),(R Z5320 u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1657 u128 128),Z6848,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 Z2512 57),(R (R Z7750 u28 28) u44 44),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4746 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R (R Z5474 u91 91) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1865 u116 116),(R Z7005 u44 44),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2884⟩,⟨⟨(R u7 Z306 7),(R (R Z4886 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z5685 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,Z7275,Z2061,Z2061⟩,Z3359⟩,⟨⟨Z485,(R Z5052 u124 124),Z485,Z485⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5809 u107 107) u124 124),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7605,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3821⟩,⟨⟨(R u71 Z742 71),Z5375,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1712,(R Z6874 u44 44),Z1712,Z1712⟩,⟨Z2563,(R Z7774 u116 116),Z2563,Z2563⟩,Z4284⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4791 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5498 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1919,Z7057,Z1919,Z1919⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4903 u12 12) u76 76) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1220 84),(R Z5715 u124 124),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,(R Z7351 u116 116),Z2083,Z2083⟩,Z3425⟩,⟨⟨Z620,Z5222,Z620,Z620⟩,⟨Z1563,(R Z5850 u124 124),Z1563,Z1563⟩,⟨Z2411,Z7653,Z2411,Z2411⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨Z799,Z5403,Z799,Z799⟩,⟨Z1743,Z6893,Z1743,Z1743⟩,⟨Z2621,(R Z7799 u44 44),Z2621,Z2621⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4824 u12 12) u76 76) u124 124),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1072,Z5550,Z1072,Z1072⟩,⟨Z1954,(R Z7118 u28 28),Z1954,Z1954⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z363 71),(R Z4956 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1251 57),(R Z5748 u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R Z7449 u28 28) u44 44),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3503⟩,⟨⟨Z652,(R (R Z5283 u107 107) u124 124),Z652,Z652⟩,⟨Z1603,(R Z5871 u124 124),Z1603,Z1603⟩,⟨Z2463,(R Z7723 u44 44),Z2463,Z2463⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5434 u91 91) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z6922 u28 28),Z1788,Z1788⟩,⟨Z2674,(R Z7830 u116 116),Z2674,Z2674⟩,Z4561⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4581 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z881,(R Z5442 u91 91),Z881,Z881⟩,⟨Z1797,Z6934,Z1797,Z1797⟩,⟨(R Z2689 u20 20),(R (R Z7845 u44 44) u119 119),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4836 u12 12) u76 76) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,(R Z5579 u124 124),Z1077,Z1077⟩,⟨(R u110 Z1965 110),(R Z7143 u116 116),(R u110 Z1965 110),(R u110 Z1965 110)⟩,(R (R (R Z3069 u91 91) u107 107) u124 124)⟩,⟨⟨(R u71 Z368 71),Z4966,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R Z5755 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2171,Z7461,Z2171,Z2171⟩,Z3521⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5305 u124 124),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6741,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u110 Z2482 110),(R Z7736 u28 28),(R u110 Z2482 110),(R u110 Z2482 110)⟩,(R (R (R Z4042 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4686 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z5463 u91 91),Z909,Z909⟩,⟨Z1834,(R Z6980 u116 116),Z1834,Z1834⟩,Z2827⟩,⟨⟨Z289,(R (R (R Z4868 u12 12) u76 76) u107 107),Z289,Z289⟩,⟨(R u7 Z1132 7),(R Z5636 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z7195,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3318⟩,⟨⟨Z436,(R Z5025 u107 107),Z436,Z436⟩,⟨Z1353,(R Z5781 u124 124),Z1353,Z1353⟩,⟨Z2313,Z7547,Z2313,Z2313⟩,Z3663⟩,⟨⟨(R u7 Z714 7),Z5348,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),Z6856,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R (R Z7757 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),(R (R Z5480 u91 91) u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1870 u116 116),(R Z7020 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z319 71),(R (R Z4891 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1196,(R Z5696 u124 124),Z1196,Z1196⟩,⟨Z2072,Z7294,Z2072,Z2072⟩,Z3382⟩,⟨⟨(R Z490 u76 76),(R Z5206 u124 124),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1485,(R Z5821 u124 124),Z1485,Z1485⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7627 u44 44),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3866⟩,⟨⟨(R u71 Z751 71),(R Z5380 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,(R Z6881 u116 116),Z1724,Z1724⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7780 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4320 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R (R Z5504 u91 91) u124 124),Z1046,Z1046⟩,⟨Z1924,Z7070,Z1924,Z1924⟩,(R u121 Z2957 121)⟩,⟨⟨(R u7 Z336 7),Z4933,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1226 84),(R (R Z5723 u107 107) u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2095 57),(R Z7381 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3445⟩,⟨⟨Z632,(R Z5256 u124 124),Z632,Z632⟩,⟨Z1579,Z5857,Z1579,Z1579⟩,⟨Z2427,Z7673,Z2427,Z2427⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨(R Z807 u76 76),Z5408,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1754,Z6898,Z1754,Z1754⟩,⟨(R (R Z2660 u116 116) u119 119),Z7809,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩,Z4404⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4632,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z888 u20 20),(R Z5446 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1815 u107 107),(R Z6942 u44 44),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2731,(R (R Z7852 u116 116) u119 119),Z2731,Z2731⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5586 u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1984 7),Z7153,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z387,(R Z4989 u124 124),Z387,Z387⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5761,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2180 110),(R Z7470 u44 44),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3550⟩,⟨⟨Z679,(R Z5312 u124 124),Z679,Z679⟩,⟨Z1637,(R Z6746 u116 116),Z1637,Z1637⟩,⟨(R u110 Z2491 110),(R (R Z7740 u28 28) u119 119),(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4702 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z935,(R Z5467 u91 91),Z935,Z935⟩,⟨Z1848,(R Z6993 u28 28),Z1848,Z1848⟩,Z2839⟩,⟨⟨Z294,(R (R (R Z4875 u12 12) u76 76) u107 107),Z294,Z294⟩,⟨(R u7 Z1141 7),(R Z5645 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,(R (R Z7255 u28 28) u116 116),Z2042,Z2042⟩,Z3323⟩,⟨⟨Z459,Z5043,Z459,Z459⟩,⟨(R (R Z1363 u28 28) u155 155),Z5787,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7567,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3694⟩,⟨⟨(R u7 Z722 7),Z5367,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z6861 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4776 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R Z5487 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1897,Z7037,Z1897,Z1897⟩,(R (R (R Z2928 u118 118) u119 119) u128 128)⟩,⟨⟨(R u71 Z324 71),(R (R Z4895 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),Z5702,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2076,Z7301,Z2076,Z2076⟩,Z3388⟩,⟨⟨Z519,(R Z5211 u91 91),Z519,Z519⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5833 u124 124),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u110 Z2396 110),Z7637,(R u110 Z2396 110),(R u110 Z2396 110)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z774,(R Z5386 u107 107),Z774,Z774⟩,⟨Z1730,Z6886,Z1730,Z1730⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7787 u44 44),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,(R Z4327 u91 91)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z4808 u12 12) u76 76) u91 91),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1054,Z5515,Z1054,Z1054⟩,⟨Z1937,Z7083,Z1937,Z1937⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z340 7),Z4946,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5736 u124 124),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z7404,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3472⟩,⟨⟨Z641,(R Z5268 u107 107),Z641,Z641⟩,⟨Z1588,Z5861,Z1588,Z1588⟩,⟨Z2443,(R (R Z7693 u28 28) u44 44),Z2443,Z2443⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z811,Z5414,Z811,Z811⟩,⟨Z1760,Z6904,Z1760,Z1760⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z7815 u116 116),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4644 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),(R Z5453 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,Z6953,Z1819,Z1819⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z265,(R (R (R Z4847 u12 12) u76 76) u124 124),Z265,Z265⟩,⟨Z1105,Z5611,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R Z7159 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R u65 Z415 65),Z5009,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1317,(R Z5772 u124 124),Z1317,Z1317⟩,⟨(R (R Z2289 u107 107) u124 124),(R Z7486 u116 116),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,Z3613⟩,⟨⟨Z689,(R Z5317 u91 91),Z689,Z689⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6843 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2505 u128 128),(R (R Z7744 u28 28) u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4738 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z943,(R (R Z5471 u91 91) u124 124),Z943,Z943⟩,⟨Z1857,(R Z6998 u28 28),Z1857,Z1857⟩,Z2849⟩,⟨⟨Z298,(R (R Z4883 u12 12) u76 76),Z298,Z298⟩,⟨(R u7 Z1149 7),(R Z5652 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,(R Z7270 u116 116),Z2055,Z2055⟩,Z3353⟩,⟨⟨Z472,Z5047,Z472,Z472⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),(R Z5803 u107 107),(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,⟨Z2336,(R (R Z7596 u28 28) u119 119),Z2336,Z2336⟩,Z3799⟩,⟨⟨(R u71 Z736 71),(R Z5371 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),Z6866,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z7771,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4270⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4782 u12 12) u76 76) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5494 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1905,Z7054,Z1905,Z1905⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4900 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1215 84),Z5710,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2080,Z7320,Z2080,Z2080⟩,Z3415⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5219 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1556,(R Z5841 u124 124),Z1556,Z1556⟩,⟨Z2405,(R (R Z7648 u28 28) u44 44),Z2405,Z2405⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),Z5397,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1739,Z6890,Z1739,Z1739⟩,⟨Z2613,(R (R Z7793 u44 44) u119 119),Z2613,Z2613⟩,(R Z4348 u91 91)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4813 u12 12) u76 76),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1064,(R Z5540 u124 124),Z1064,Z1064⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7108 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z344 7),(R Z4952 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),(R Z5741 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2131 u107 107),(R Z7442 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3498⟩,⟨⟨Z649,Z5276,Z649,Z649⟩,⟨(R Z1600 u91 91),Z5867,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2452 u107 107),Z7713,(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5426 u91 91),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,Z6919,Z1764,Z1764⟩,⟨Z2669,(R Z7825 u116 116),Z2669,Z2669⟩,(R Z4507 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4666 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z5457 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,Z6971,Z1825,Z1825⟩,(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨⟨Z270,(R (R Z4858 u12 12) u76 76),Z270,Z270⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5619 u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),(R (R Z7168 u44 44) u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3259 u119 119) u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),Z5017,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5777 u124 124),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),Z7531,(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,Z3645⟩,⟨⟨Z705,(R Z5321 u91 91),Z705,Z705⟩,⟨(R (R Z1658 u94 94) u128 128),Z6849,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 Z2515 57),(R Z7751 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4747 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z969 u91 91),(R (R Z5475 u91 91) u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1866,(R Z7007 u116 116),Z1866,Z1866⟩,Z2885⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4887 u12 12) u76 76) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5691 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2062,(R Z7276 u116 116),Z2062,Z2062⟩,Z3372⟩,⟨⟨Z486,(R Z5054 u124 124),Z486,Z486⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5810 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7613,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3823⟩,⟨⟨(R u71 Z745 71),Z5376,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1713,(R Z6876 u116 116),Z1713,Z1713⟩,⟨Z2564,(R Z7775 u119 119),Z2564,Z2564⟩,Z4292⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4795 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5499 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1920,(R Z7058 u28 28),Z1920,Z1920⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z332 71),Z4921,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1221 84),Z5716,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2086 57),(R (R Z7358 u28 28) u44 44),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3427⟩,⟨⟨Z621,Z5234,Z621,Z621⟩,⟨Z1564,(R Z5852 u124 124),Z1564,Z1564⟩,⟨Z2412,(R Z7656 u44 44),Z2412,Z2412⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z800,Z5404,Z800,Z800⟩,⟨Z1746,Z6894,Z1746,Z1746⟩,⟨Z2623,Z7800,Z2623,Z2623⟩,Z4372⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4825 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1073,(R Z5564 u124 124),Z1073,Z1073⟩,⟨(R u110 Z1955 110),Z7119,(R u110 Z1955 110),(R u110 Z1955 110)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4957 u91 91) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1268 121),Z5749,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7454,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3505⟩,⟨⟨Z653,(R Z5290 u124 124),Z653,Z653⟩,⟨(R Z1604 u91 91),(R Z5872 u124 124),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R Z7727 u44 44),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u44 44) u46 46) u64 64) u176 176)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5437 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1790,Z6923,Z1790,Z1790⟩,⟨Z2677,(R Z7833 u44 44),Z2677,Z2677⟩,Z4563⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25444 ok25444)
