import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s28092 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94563637493788) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 100064014532662) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134467) (lf 8855491124144743727206) (lf 14430134467) (lf 14430134467)) (node (lf 140754200477940) (lf 7010528436916257636364) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 774698310208405636) (lf 128649974611996) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34638307581975) (lf 8855473085556978401338) (lf 34638307581975) (lf 34638307581975)) (node (lf 630813) (lf 1103496267847827476) (lf 630813) (lf 630813)) (node (lf 3195173) (lf 7231979454286396899370) (lf 3195173) (lf 3195173))) (node (node (lf 2214764553) (lf 94566456328236) (lf 2214764553) (lf 2214764553)) (node (lf 12953575585) (lf 8265105225299742343240) (lf 12953575585) (lf 12953575585)) (node (lf 108203214782563847118798886) (lf 1103496268921569316) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178845)) (node (node (lf 55528894341157) (lf 981883680853753908) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979639883) (lf 1026940568519524436) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080995317645164718) (lf 138002266128458) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080958476085460999))) (node (node (node (lf 1204363) (lf 1080962874132037660) (lf 1204363) (lf 1204363)) (node (lf 16040583343) (lf 8855491097756464660534) (lf 16040583343) (lf 16040583343)) (node (lf 12618104422856315822102) (lf 1130493675550572552) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 1720444884563640382) (lf 720657311219318804) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805715081) (lf 1080981565829988380) (lf 10805715081) (lf 10805715081)) (node (lf 2039991) (lf 1053947873035124800) (lf 2039991) (lf 2039991)) (node (lf 123710025195727) (lf 1130500273559961622) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244337) (lf 936856480538820676) (lf 3244337) (lf 3244337))) (node (node (lf 981886983751221386) (lf 9150611975841031946284) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 15235375299) (lf 9150639012831959007304) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 134701315325990) (lf 66527500738633) (lf 66527500738633)) (lf 3457387)) (node (node (lf 1324114368157466630) (lf 8486529193584326639668) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 5436448837) (lf 1053968763756265556) (lf 5436448837) (lf 5436448837)) (node (lf 1153054011731607728) (lf 134706147213416) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 1026922976333217799))) (node (node (node (lf 10000343173) (lf 102260219002908) (lf 10000343173) (lf 10000343173)) (node (lf 12953460881) (lf 900822185156345914) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332425) (lf 1103512759717183496) (lf 53332287332425) (lf 53332287332425)) (node (lf 3416479) (lf 6493992586751244533782) (lf 3416479) (lf 3416479))) (node (node (lf 10403111059) (lf 1117019159478976540) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150619963546) (lf 8855419045659984740416) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140752589668512) (lf 1130500273828397082) (lf 140752589668512) (lf 140752589668512)) (lf 3391803)) (node (node (lf 6375596059) (lf 8486322028001467220020) (lf 6375596059) (lf 6375596059)) (node (lf 125357547602052) (lf 1035945568885194828) (lf 125357547602052) (lf 125357547602052)) (node (lf 9224435015574619766954) (lf 1130507971886301232) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3449251)) (node (node (lf 11879620745) (lf 8412553067204515938358) (lf 11879620745) (lf 11879620745)) (node (lf 16040714443) (lf 1026938371241181270) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 6494019600652427411464) (lf 2023603) (lf 2023603)) (lf 117657073008716))) (node (node (node (lf 13490069641) (lf 1116998268757737500) (lf 13490069641) (lf 13490069641)) (node (lf 12550856883) (lf 8043744288718243676218) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 1130514566540247052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 909815091565248544) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 837764093791649836) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 1080969472141819968) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 1130514567882424352) (lf 1876069) (lf 1876069)) (lf 3539273)) (node (node (lf 1335331) (lf 900818886621462580) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 1117018059967332428) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 1130525565012131902) (lf 69826438291535) (lf 69826438291535)) (lf 5100503051)) (node (node (lf 8633913991695816810634) (lf 900819989488533558) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132506252353737) (lf 8855464099248444571744) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800663) (lf 7010429357724455305228) (lf 8523800663) (lf 8523800663)) (lf 1053962168901124186)))) (node (node (node (node (lf 548869) (lf 94566456066076) (lf 548869) (lf 548869)) (node (lf 8707709976289488486540) (lf 8486484158687564480566) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933445) (lf 1117019159881777254) (lf 5704933445) (lf 5704933445)) (node (lf 2105595) (lf 792710506137124876) (lf 2105595) (lf 2105595))) (node (node (lf 1216014782356865030) (lf 117653516222492) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 11437512780695877238806) (lf 9150639005135377612858) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 1130525562193559572) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 855780693203468336) (lf 3227943) (lf 3227943))) (node (node (lf 1261056276323024916) (lf 1053936877918912556) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12953460897) (lf 981894678385999944) (lf 12953460897) (lf 12953460897)) (node (lf 16577847527) (lf 134701181108260) (lf 16577847527) (lf 16577847527)) (lf 3318163)) (node (node (lf 12148056227) (lf 1053941275965423668) (lf 12148056227) (lf 12148056227)) (node (lf 99740291233317385788735498) (lf 119855223881812) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856913457) (lf 134704133898320) (lf 62129856913457) (lf 62129856913457)) (lf 837769595577647158))) (node (node (node (lf 1597603) (lf 864791188308672540) (lf 1597603) (lf 1597603)) (node (lf 167130062790700) (lf 1116992771602710582) (lf 167130062790700) (lf 167130062790700)) (node (lf 14967038103) (lf 1130500272620437512) (lf 14967038103) (lf 14967038103)) (node (lf 17248952545) (lf 792714904183635988) (lf 17248952545) (lf 17248952545))) (node (node (lf 14027071633) (lf 119855223881756) (lf 14027071633) (lf 14027071633)) (node (lf 136352328237236) (lf 1008911876090396736) (lf 136352328237236) (lf 136352328237236)) (node (lf 122610177982670) (lf 1130517865746268182) (lf 122610177982670) (lf 122610177982670)) (node (lf 3375413) (lf 1071964470836396100) (lf 3375413) (lf 3375413))) (node (node (lf 15944730714125) (lf 9150620983040286703660) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412161093) (lf 117653516222540) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605860044872) (lf 1130500274902138922) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3285391)) (node (node (lf 12282355879) (lf 8855473082258443518004) (lf 12282355879) (lf 12282355879)) (node (lf 5436465227) (lf 1080992560946430036) (lf 5436465227) (lf 5436465227)) (node (lf 974899) (lf 6272523563778688778248) (lf 974899) (lf 974899)) (lf 1053944576715079738))) (node (node (node (lf 11074117765) (lf 1035930175722176540) (lf 11074117765) (lf 11074117765)) (node (lf 8855301943827497320592) (lf 963872580610654266) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973385289) (lf 1130485979237498892) (lf 5973385289) (lf 5973385289)) (node (lf 3547567) (lf 82470352125974) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 131949851967516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107381) (lf 8634103152771341254720) (lf 12685107381) (lf 12685107381)) (node (lf 6913040483) (lf 1130517866014703642) (lf 6913040483) (lf 6913040483)) (lf 3211583)) (node (node (lf 1318945) (lf 8043618184630142189620) (lf 1318945) (lf 1318945)) (node (lf 15503843529) (lf 1026940568519524428) (lf 15503843529) (lf 15503843529)) (node (lf 15906726061) (lf 1130517867491098672) (lf 15906726061) (lf 15906726061)) (lf 3187075)) (node (node (lf 1400875) (lf 9150422830154240180278) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 1080981566769725526) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 882780300735184904) (lf 1859763) (lf 1859763)) (lf 126450682920971))) (node (node (node (lf 352267) (lf 963880277192015900) (lf 352267) (lf 352267)) (node (lf 12550824083) (lf 8265123232001670463546) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331868826) (lf 134699570495500) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162391) (lf 7010555471708161441828) (lf 3162391) (lf 3162391))) (node (node (lf 118209782145171) (lf 864785691555921964) (lf 118209782145171) (lf 118209782145171)) (node (lf 864796144299327662) (lf 1035937872303718472) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1603338648727339044) (lf 1130525562998865952) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391821)) (node (node (lf 3422871587) (lf 8265042163909842763828) (lf 3422871587) (lf 3422871587)) (node (lf 57730333810761) (lf 1117024657037197388) (lf 57730333810761) (lf 57730333810761)) (node (lf 13503584176538450182222) (lf 1103492972534120516) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 9328820252)) (node (node (lf 26941055131685) (lf 1053942375476985910) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670280) (lf 9150666047623862812768) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7986667575) (lf 666609716570521612) (lf 7986667575) (lf 7986667575)) (lf 1080989262411497479)))) (node (node (node (node (lf 286731) (lf 900818886352863260) (lf 286731) (lf 286731)) (node (lf 11879702695) (lf 8486529194683838267446) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 1117024657439916144) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 76972793987084) (lf 2105581) (lf 2105581))) (node (node (lf 1433739) (lf 126450682986524) (lf 1433739) (lf 1433739)) (node (lf 12819292311) (lf 7896107289032050409536) (lf 12819292311) (lf 12819292311)) (node (lf 69825364451415) (lf 1130534358286712852) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 1071953475720118320) (lf 3162411) (lf 3162411))) (node (node (lf 50031738724379) (lf 8855401020266358947884) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570601027) (lf 8486529204579442917448) (lf 5570601027) (lf 5570601027)) (node (lf 62129454243941) (lf 1130496976098770982) (lf 62129454243941) (lf 62129454243941)) (lf 3391845)) (node (node (lf 15369347237) (lf 8412679166894570913844) (lf 15369347237) (lf 15369347237)) (node (lf 1053955576127045770) (lf 1080987063388209236) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657386792662138928) (lf 134705073340504) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 1026920777309929479))) (node (node (node (lf 1409359877) (lf 1026920777309929500) (lf 1409359877) (lf 1409359877)) (node (lf 11879702701) (lf 8043645209526441345082) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 1103492968507588616) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195139) (lf 909808494495481876) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 1117015860944044060) (lf 1812111379) (lf 1812111379)) (node (lf 1414164371814629418) (lf 1116998268757901376) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018337) (lf 134700241584150) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506485) (lf 130849266532440) (lf 3506485) (lf 3506485))) (node (node (lf 2214830101) (lf 1053936879261270060) (lf 2214830101) (lf 2214830101)) (node (lf 97926090784102505085681668) (lf 126450682986572) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1630363545429098570) (lf 1103496269324222506) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457393)) (node (node (lf 1035927981531652258) (lf 1053941277307781172) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731147) (lf 131949851967572) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 666607518621007880) (lf 2023669) (lf 2023669)) (lf 1026926277485690944))) (node (node (node (lf 13221798021) (lf 105558217064476) (lf 13221798021) (lf 13221798021)) (node (lf 3557187603) (lf 102263037722682) (lf 3557187603) (lf 3557187603)) (node (lf 8120967257) (lf 1130493675819008012) (lf 8120967257) (lf 8120967257)) (node (lf 3227913) (lf 855768597501820954) (lf 3227913) (lf 3227913))) (node (node (lf 3556941829) (lf 7084369473998944649260) (lf 3556941829) (lf 3556941829)) (node (lf 864795044787683500) (lf 8634112159970596012096) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15772459235) (lf 137999044902938) (lf 15772459235) (lf 15772459235)) (lf 3375425)) (node (node (lf 53330676293661) (lf 7379562419573154644020) (lf 53330676293661) (lf 53330676293661)) (node (lf 117661570236610) (lf 119855223881804) (lf 117661570236610) (lf 117661570236610)) (node (lf 1957999) (lf 134701986414640) (lf 1957999) (lf 1957999)) (lf 3383707)) (node (node (lf 10994736881380184383498) (lf 7896071254737473241142) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 62128917192781) (lf 9150612001129799385178) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007269) (lf 1071931485487562760) (lf 2007269) (lf 2007269)) (lf 117657073008724))) (node (node (node (lf 1400971) (lf 1117002666804314140) (lf 1400971) (lf 1400971)) (node (lf 169328347742228) (lf 8412724206189379584058) (lf 169328347742228) (lf 169328347742228)) (node (lf 745557) (lf 1130488178797658132) (lf 745557) (lf 745557)) (node (lf 3408153) (lf 855774096133701668) (lf 3408153) (lf 3408153))) (node (node (lf 14362787991) (lf 8855301941074556616748) (lf 14362787991) (lf 14362787991)) (node (lf 105015844192430) (lf 981894675970031688) (lf 105015844192430) (lf 105015844192430)) (node (lf 1099004218327990436) (lf 1130494776941264932) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342673)) (node (node (lf 11476983971) (lf 981883680853688372) (lf 11476983971) (lf 11476983971)) (node (lf 12101532535098593320968) (lf 1008923970718318676) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 132507192058063) (lf 134703328591940) (lf 132507192058063) (lf 132507192058063)) (lf 136348770959388)) (node (node (lf 1351106279510458404) (lf 963870381587464246) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 8855446076609906933904) (lf 9150621013826612281444) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781943) (lf 6051207673089068548108) (lf 16577781943) (lf 16577781943)) (lf 128651317035019)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883680853491740) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226795) (lf 8634112154473037873206) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 1130485978969063432) (lf 52232775720983) (lf 52232775720983)) (node (lf 1941693) (lf 675621314945531924) (lf 1941693) (lf 1941693))) (node (node (lf 9731940489) (lf 8456405020) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322647) (lf 105558754033728) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658228184424664121374) (lf 1103472078725873686) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309867) (lf 936853183077679166) (lf 3309867) (lf 3309867))) (node (node (lf 120409073868947) (lf 981879285223211052) (lf 120409073868947) (lf 120409073868947)) (node (lf 15235326147) (lf 1026930674659786824) (lf 15235326147) (lf 15235326147)) (node (lf 62129454243913) (lf 1130517866820010022) (lf 62129454243913) (lf 62129454243913)) (lf 3228009)) (node (node (lf 8412526040113556504708) (lf 8412697181293080428596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448843) (lf 1053967664244621396) (lf 5436448843) (lf 5436448843)) (node (lf 1153054011731837136) (lf 138004682096728) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 864793392365174842))) (node (node (node (lf 2483200005) (lf 1116992771199516700) (lf 2483200005) (lf 2483200005)) (node (lf 11879686289) (lf 8633941019886220738618) (lf 11879686289) (lf 11879686289)) (node (lf 6510288983) (lf 134699301928968) (lf 6510288983) (lf 6510288983)) (node (lf 3285391) (lf 693636811892932630) (lf 3285391) (lf 3285391))) (node (node (lf 10134659219) (lf 1080989262411497500) (lf 10134659219) (lf 10134659219)) (node (lf 105015911276715) (lf 963875881829974080) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025113761) (lf 1130491477735243802) (lf 123710025113761) (lf 123710025113761)) (lf 3424567)) (node (node (lf 4228128799) (lf 6863008549512073887796) (lf 4228128799) (lf 4228128799)) (node (lf 125357748953282) (lf 8456405068) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407411962027) (lf 1130525563669954602) (lf 131407411962027) (lf 131407411962027)) (lf 3252619)) (node (node (lf 1450151) (lf 837769591886659638) (lf 1450151) (lf 1450151)) (node (lf 14966989007) (lf 8855446079352376918102) (lf 14966989007) (lf 14966989007)) (node (lf 2007219) (lf 720650713075810312) (lf 2007219) (lf 2007219)) (lf 109960491532360))) (node (node (node (lf 319495) (lf 1008911876090232860) (lf 319495) (lf 319495)) (node (lf 3959840803) (lf 1035930175722389562) (lf 3959840803) (lf 3959840803)) (node (lf 6376087627) (lf 1103478675124649996) (lf 6376087627) (lf 6376087627)) (node (lf 3195149) (lf 765699903489130528) (lf 3195149) (lf 3195149))) (node (node (lf 10000416900) (lf 9150404810258172526636) (lf 10000416900) (lf 10000416900)) (node (lf 69823350956091) (lf 8855491103254022799424) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 1130496975696117792) (lf 15504007363) (lf 15504007363)) (lf 3522881)) (node (node (lf 12886220944) (lf 8412580087702768582708) (lf 12886220944) (lf 12886220944)) (node (lf 126458200178882) (lf 1117015860944044108) (lf 126458200178882) (lf 126458200178882)) (node (lf 69826572574823) (lf 1130511271360757822) (lf 69826572574823) (lf 69826572574823)) (lf 3539327)) (node (node (lf 129205167055019) (lf 8633941017687197483062) (lf 129205167055019) (lf 129205167055019)) (node (lf 12396716473473078771788) (lf 8855491117547673960538) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8121147495) (lf 6051198665889813790732) (lf 8121147495) (lf 8121147495)) (lf 136348770959444))) (node (node (node (lf 9887652997285959254020) (lf 119852807847964) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12148056213) (lf 8855464078357723643962) (lf 12148056213) (lf 12148056213)) (node (lf 794701) (lf 1130496974890811412) (lf 794701) (lf 794701)) (node (lf 3277083) (lf 855775194571587622) (lf 3277083) (lf 3277083))) (node (node (lf 5972877333) (lf 900814491930394668) (lf 5972877333) (lf 5972877333)) (node (lf 175926223028256) (lf 1053952271081701448) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616103) (lf 1130500274499485732) (lf 61029942616103) (lf 61029942616103)) (lf 3359063)) (node (node (lf 15235113123) (lf 1053941275965358132) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 1080981565829988436) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080995317913796814) (lf 134703731114058) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 981879282806915079)) (node (node (lf 103915460059301) (lf 1035927976699134006) (lf 103915460059301) (lf 103915460059301)) (node (lf 6107619411) (lf 1053967665586847844) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264484952) (lf 693631314334793740) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 819749693805658140))))) (node (node (node (node (node (lf 90117) (lf 981879282806915100) (lf 90117) (lf 90117)) (node (lf 6936768500368374268044) (lf 9150548930943806783542) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134419) (lf 1053968765098475622) (lf 14430134419) (lf 14430134419)) (node (lf 2056427) (lf 7453250294686092181516) (lf 2056427) (lf 2056427))) (node (node (lf 94567664820362) (lf 131948912148508) (lf 94567664820362) (lf 94567664820362)) (node (lf 11437260579116744491030) (lf 9150620990736868098106) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12839366270349736509468) (lf 1130517865612050452) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3227941) (lf 855777393594843178) (lf 3227941) (lf 3227941))) (node (node (lf 5972959253) (lf 963864884029325356) (lf 5972959253) (lf 5972959253)) (node (lf 106115691323553) (lf 8634040106774604464200) (lf 106115691323553) (lf 106115691323553)) (node (lf 13208400238713586335782) (lf 1130517866685792292) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3293533)) (node (node (lf 55528894275589) (lf 1008905279020630068) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979607107) (lf 1035947767908483156) (lf 58829979607107) (lf 58829979607107)) (node (lf 1076488969238724782) (lf 1130534361910591562) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1116987274916986924))) (node (node (node (lf 1335435) (lf 1116991671687872540) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 9150639002936354357302) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14967038163) (lf 1130494775062216712) (lf 14967038163) (lf 14967038163)) (node (lf 1720444884563509310) (lf 738671708655091732) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879456905) (lf 1117010363385823260) (lf 11879456905) (lf 11879456905)) (node (lf 1581237) (lf 105561572606016) (lf 1581237) (lf 1581237)) (node (lf 123710025162959) (lf 1130507970141470742) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260721) (lf 936856481612562500) (lf 3260721) (lf 3260721))) (node (node (lf 18143888236565) (lf 1026915281496997932) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 1053952272424058952) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 137999850209318) (lf 66528037642313) (lf 66528037642313)) (lf 3162479)) (node (node (lf 1324114369164140550) (lf 8855464075059188760628) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 44535388872717) (lf 1080990361923141716) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153054011597390000) (lf 138004682096744) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1026922976333217803))) (node (node (node (lf 11074084997) (lf 981886979388424220) (lf 11074084997) (lf 11074084997)) (node (lf 16174817457) (lf 900822185693216826) (lf 16174817457) (lf 16174817457)) (node (lf 66526963769429) (lf 1130534357481406472) (lf 66526963769429) (lf 66526963769429)) (node (lf 3449251) (lf 6494019608349008805910) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 126452293746716) (lf 12013723795) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 981890280339488832) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1153045214564843680) (lf 1130507970409906202) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3440955)) (node (node (lf 4228112407) (lf 8633895980591412068404) (lf 4228112407) (lf 4228112407)) (node (lf 125357748953220) (lf 1080981565829988428) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224444022773874507946) (lf 1103489672657010736) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3473785)) (node (node (lf 1351817) (lf 8486340043499488362550) (lf 1351817) (lf 1351817)) (node (lf 1827023) (lf 1035945570495938646) (lf 1827023) (lf 1827023)) (node (lf 2056419) (lf 855758701897170952) (lf 2056419) (lf 2056419)) (lf 119856096297036))) (node (node (node (lf 109960827576452) (lf 105561572507676) (lf 109960827576452) (lf 109960827576452)) (node (lf 12282388643) (lf 8855401027962940342330) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 1130517865075179532) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 999887084515426336) (lf 3260687) (lf 3260687))) (node (node (lf 3691241495) (lf 8043618180232095678508) (lf 3691241495) (lf 3691241495)) (node (lf 11732417495893935570974) (lf 1116998269160849472) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 57731139264549) (lf 1130517866417356832) (lf 57731139264549) (lf 57731139264549)) (lf 3195211)) (node (node (lf 2617548835) (lf 900818887158333492) (lf 2617548835) (lf 2617548835)) (node (lf 57730333745221) (lf 1080990361923141708) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503521126143666995278) (lf 134702925938750) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 9328754716)) (node (node (lf 8633913990596238000266) (lf 100061195894838) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085524113) (lf 9150612004428334268512) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800631) (lf 7231790286609372577804) (lf 8523800631) (lf 8523800631)) (lf 1117012563684425818)))) (node (node (node (node (lf 286727) (lf 819754091852234780) (lf 286727) (lf 286727)) (node (lf 8707709974640019669132) (lf 8634058111277509328950) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933397) (lf 9150666053121420951658) (lf 5704933397) (lf 5704933397)) (node (lf 2056429) (lf 7231979437793722482700) (lf 2056429) (lf 2056429))) (node (node (lf 1187979) (lf 119852807913500) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503480342) (lf 1053944575842664506) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825498701911) (lf 134700107366420) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260711) (lf 936845485422542896) (lf 3260711) (lf 3260711))) (node (node (lf 1261056276323024904) (lf 1116987273641623596) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 9445602264933595480224) (lf 8634085142770878251080) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040911015) (lf 137999715991588) (lf 16040911015) (lf 16040911015)) (lf 3342687)) (node (node (lf 15369281699) (lf 1080962874132299828) (lf 15369281699) (lf 15369281699)) (node (lf 129207314800843) (lf 1026943867054456916) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856716849) (lf 138002668781648) (lf 62129856716849) (lf 62129856716849)) (lf 100064886882358))) (node (node (node (lf 873787397950750852) (lf 100060658843676) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 167133284016172) (lf 864793388137316410) (lf 167133284016172) (lf 167133284016172)) (node (lf 135804653068439) (lf 1103486371437723656) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248952513) (lf 855765298966937620) (lf 17248952513) (lf 17248952513))) (node (node (lf 14027202705) (lf 1026943867054456860) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 1026926274868314176) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 134700241453078) (lf 1843297) (lf 1843297)) (node (lf 3391797) (lf 111057654448202) (lf 3391797) (lf 3391797))) (node (node (lf 1946378261) (lf 1035922480751755308) (lf 1946378261) (lf 1946378261)) (node (lf 55530505183301) (lf 119852807913548) (lf 55530505183301) (lf 55530505183301)) (node (lf 1925227) (lf 1130507971483648042) (lf 1925227) (lf 1925227)) (lf 3309935)) (node (node (lf 15503581351) (lf 9150620987438333214772) (lf 15503581351) (lf 15503581351)) (node (lf 6376005711) (lf 1117021358502264916) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 6493884492663606050824) (lf 811059) (lf 811059)) (lf 1116994971498381370))) (node (node (node (lf 13221601413) (lf 1080966172666970140) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 981886979388571706) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 1130488178260787212) (lf 8120901717) (lf 8120901717)) (node (lf 3383707) (lf 1071939182068957206) (lf 3383707) (lf 3383707))) (node (node (lf 3556941843) (lf 136347898544156) (lf 3556941843) (lf 3556941843)) (node (lf 12685107373) (lf 8855464081656258527296) (lf 12685107373) (lf 12685107373)) (node (lf 7181475939) (lf 137999044771866) (lf 7181475939) (lf 7181475939)) (lf 3244351)) (node (node (lf 4362346527) (lf 8412553066105004310580) (lf 4362346527) (lf 4362346527)) (node (lf 15503909065) (lf 1035947767908483148) (lf 15503909065) (lf 15503909065)) (node (lf 16175177957) (lf 134701986283568) (lf 16175177957) (lf 16175177957)) (lf 3219847)) (node (node (lf 58827831877675) (lf 837769594705231926) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535523156041) (lf 8634085152666482901082) (lf 44535523156041) (lf 44535523156041)) (node (lf 1728691) (lf 936823495189987336) (lf 1728691) (lf 1728691)) (lf 136348770959436))) (node (node (node (lf 614411) (lf 1026930672914726940) (lf 614411) (lf 614411)) (node (lf 1482805) (lf 8634058113476532584506) (lf 1482805) (lf 1482805)) (node (lf 1126021967331803290) (lf 137998105378828) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227927) (lf 792723700276658212) (lf 3227927) (lf 3227927))) (node (node (lf 12215050386) (lf 864785692092792876) (lf 12215050386) (lf 12215050386)) (node (lf 105565935583414) (lf 1117002666804346952) (lf 105565935583414) (lf 105565935583414)) (node (lf 1603336999258325028) (lf 134700912672800) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3178833)) (node (node (lf 6644097059) (lf 9150485879449511854132) (lf 6644097059) (lf 6644097059)) (node (lf 48933703852041) (lf 131949851967564) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507192090855) (lf 1130514570298343492) (lf 132507192090855) (lf 132507192090855)) (lf 117657073008668)) (node (node (lf 26941055131661) (lf 1080963973643862070) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 1080987064327864416) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 8191020978444014092300) (lf 16712130791) (lf 16712130791)) (lf 1080989262411497483)))) (node (node (node (node (lf 286739) (lf 98961147199516) (lf 286739) (lf 286739)) (node (lf 12819243183) (lf 8634103147273783115830) (lf 12819243183) (lf 12819243183)) (node (lf 5704818709) (lf 1130480481410842632) (lf 5704818709) (lf 5704818709)) (node (lf 2105533) (lf 1071933684510818316) (lf 2105533) (lf 2105533))) (node (node (lf 1695883) (lf 128649974677532) (lf 1695883) (lf 1695883)) (node (lf 12282290327) (lf 8043681241621995257920) (lf 12282290327) (lf 12282290327)) (node (lf 69825364451407) (lf 1130488178931875862) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 882809986475393086) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 9150548925446248644652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1614019) (lf 8634103157169387765832) (lf 1614019) (lf 1614019)) (node (lf 66527500755045) (lf 1130500274633703462) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)) (node (node (lf 12148056197) (lf 8855401024664405458996) (lf 12148056197) (lf 12148056197)) (node (lf 1053962173398212746) (lf 1117015860944044116) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1657386792259289136) (lf 138003608223832) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1026920777309929483))) (node (node (node (lf 2483101701) (lf 1035927976698888220) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 8265006138411358617658) (lf 16174686383) (lf 16174686383)) (node (lf 66526426882133) (lf 1130514566271811592) (lf 66526426882133) (lf 66526426882133)) (node (lf 3219847) (lf 936830092259754004) (lf 3219847) (lf 3219847))) (node (node (lf 5570207763) (lf 123153758814236) (lf 5570207763) (lf 5570207763)) (node (lf 1414164371814629402) (lf 105561572671552) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 137998776467478) (lf 53332689952801) (lf 53332689952801)) (lf 3522869)) (node (node (lf 1946329101) (lf 9150666019036560490540) (lf 1946329101) (lf 1946329101)) (node (lf 97926681079912863791333380) (lf 128649974677580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098538) (lf 1130517867088445482) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3482023)) (node (node (lf 11879637157) (lf 9150666023434607001652) (lf 11879637157) (lf 11879637157)) (node (lf 7449862223) (lf 136347898544212) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 5903633718300100444168) (lf 2056437) (lf 2056437)) (lf 1053947873035026443))) (node (node (node (lf 7231862348606289805445) (lf 105558753935388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3959873587) (lf 963872580610719802) (lf 3959873587) (lf 3959873587)) (node (lf 8120901705) (lf 1130494775330652172) (lf 8120901705) (lf 8120901705)) (node (lf 3293449) (lf 84669375381530) (lf 3293449) (lf 3293449))) (node (node (lf 5704687637) (lf 819749695819005996) (lf 5704687637) (lf 5704687637)) (node (lf 1564735) (lf 8855473088855513284672) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1130534358689366042) (lf 15369789635) (lf 15369789635)) (lf 3408193)) (node (node (lf 6510092321) (lf 864790089602433076) (lf 6510092321) (lf 6510092321)) (node (lf 126457663258818) (lf 1026943867054456908) (lf 126457663258818) (lf 126457663258818)) (node (lf 62129856929895) (lf 138000521297968) (lf 62129856929895) (lf 62129856929895)) (lf 3408255)) (node (node (lf 10994736881380117200906) (lf 8043645207327418089526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192777) (lf 8634112174264247173210) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007221) (lf 5534689831825006821388) (lf 2007221) (lf 2007221)) (lf 125351037140999))) (node (node (node (lf 1663115) (lf 109959619084316) (lf 1663115) (lf 1663115)) (node (lf 12148170901) (lf 1008908579568877626) (lf 12148170901) (lf 12148170901)) (node (lf 745549) (lf 1103469879568367636) (lf 745549) (lf 745549)) (node (lf 3490073) (lf 90166933520420) (lf 3490073) (lf 3490073))) (node (node (lf 117659959222418) (lf 9150449846254446313516) (lf 117659959222418) (lf 117659959222418)) (node (lf 1581121) (lf 1008916274136907848) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 1103475378200330276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391829)) (node (node (lf 12013854883) (lf 1008905279020564532) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 1026938369496236116) (lf 14027399365) (lf 14027399365)) (node (lf 132507192058031) (lf 1103512763743715396) (lf 132507192058031) (lf 132507192058031)) (lf 837764092583575559)) (node (node (lf 1351104630041640972) (lf 981884780365381686) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1080987069898621072) (lf 1035953267077333092) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577650871) (lf 6272568601973985820684) (lf 16577650871) (lf 16577650871)) (lf 128652189614186)))) (node (node (node (node (lf 1204357) (lf 1008905279020367900) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 8855473083357955145782) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470487) (lf 1130488177992351752) (lf 52232641470487) (lf 52232641470487)) (node (lf 1153058959936815292) (lf 693635712381304852) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10805715085) (lf 981902372551442460) (lf 10805715085) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 981890277923455040) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658228184424395685918) (lf 1130494776001740822) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391789) (lf 999903577189843006) (lf 3391789) (lf 3391789))) (node (node (lf 102264984453258) (lf 9150593961442522431532) (lf 102264984453258) (lf 102264984453258)) (node (lf 1663171) (lf 8855473093253559795784) (lf 1663171) (lf 1663171)) (node (lf 66527500755017) (lf 134701315194918) (lf 66527500755017) (lf 66527500755017)) (lf 3309929)) (node (node (lf 1368103) (lf 9150566944242804670516) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1080989262411497556) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731837104) (lf 134705073422430) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 102263910137914))) (node (node (node (lf 4630683653) (lf 100064014286876) (lf 4630683653) (lf 4630683653)) (node (lf 16174686381) (lf 8855301948771138011194) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882121) (lf 137997836812296) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293443) (lf 720658409657204758) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 1117018059967332380) (lf 10403094675) (lf 10403094675)) (node (lf 105015911211163) (lf 8265123235300205346880) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345375905) (lf 1130493676758532122) (lf 141302345375905) (lf 141302345375905)) (lf 3473719)) (node (node (lf 6375612447) (lf 7084369478396991160372) (lf 6375612447) (lf 6375612447)) (node (lf 109964384813188) (lf 981902372551442508) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407411765419) (lf 134701583761450) (lf 131407411765419) (lf 131407411765419)) (lf 3375481)) (node (node (lf 11879637129) (lf 7896044233139708969014) (lf 11879637129) (lf 11879637129)) (node (lf 16040730831) (lf 9150593984532266614870) (lf 16040730831) (lf 16040730831)) (node (lf 2056439) (lf 720650714149552136) (lf 2056439) (lf 2056439)) (lf 5637767175))) (node (node (node (lf 1122313) (lf 1026926274868150300) (lf 1122313) (lf 1122313)) (node (lf 12550840499) (lf 1080966172667183162) (lf 12550840499) (lf 12550840499)) (node (lf 6376087579) (lf 1130500272888872972) (lf 6376087579) (lf 6376087579)) (node (lf 3244301) (lf 792721501253402656) (lf 3244301) (lf 3244301))) (node (node (lf 12080816274) (lf 819749698637578284) (lf 12080816274) (lf 12080816274)) (node (lf 69823350956087) (lf 9150639008433912496192) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 1130500274231050272) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 15033704592) (lf 8486367063997741006900) (lf 15033704592) (lf 15033704592)) (node (lf 1646665) (lf 123153758814284) (lf 1646665) (lf 1646665)) (node (lf 69826572574799) (lf 1130514569895690302) (lf 69826572574799) (lf 69826572574799)) (lf 94567328481308)) (node (node (lf 129205167022243) (lf 9150449851752004452406) (lf 129205167022243) (lf 129205167022243)) (node (lf 12396716473473078771784) (lf 1053962168028708954) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479)) (lf 1080981565829988359))) (node (node (node (lf 9887797121270128132100) (lf 123151745384476) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 9150611983537613340730) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 794653) (lf 1103478675661520916) (lf 794653) (lf 794653)) (node (lf 3178785) (lf 855775195645329446) (lf 3178785) (lf 3178785))) (node (node (lf 2214780937) (lf 94563637755948) (lf 2214780937) (lf 2214780937)) (node (lf 1441187619047604256) (lf 1080973869248577608) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808365607) (lf 1130507971080994852) (lf 61029808365607) (lf 61029808365607)) (lf 3408215)) (node (node (lf 1351717) (lf 1080962874132234292) (lf 1351717) (lf 1351717)) (node (lf 114362699776136) (lf 1117010363385823316) (lf 114362699776136) (lf 114362699776136)) (node (lf 1080995317913796782) (lf 138002265997386) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 981879286095626284)) (node (node (lf 95119232770189) (lf 1053942375477051446) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151171) (lf 9150666049822886068324) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161192) (lf 720652912099065868) (lf 206716307161192) (lf 206716307161192)) (lf 837764092583575580))))) (node (node (node (node (node (lf 155653) (lf 1035922479140667420) (lf 155653) (lf 155653)) (node (lf 8707709976289488486564) (lf 963870384271835190) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569923) (lf 9150666050922397696102) (lf 14698569923) (lf 14698569923)) (node (lf 2056411) (lf 765688908372852748) (lf 2056411) (lf 2056411))) (node (node (lf 94567463469188) (lf 136347495530524) (lf 94567463469188) (lf 94567463469188)) (node (lf 11437512784544503578662) (lf 1035930177333149754) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 134700107235348) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 93465468403754) (lf 3162407) (lf 3162407))) (node (node (lf 5972860937) (lf 1008900880974118956) (lf 5972860937) (lf 5972860937)) (node (lf 12953559201) (lf 9150548940839411433544) (lf 12953559201) (lf 12953559201)) (node (lf 16040911075) (lf 134701180977188) (lf 16040911075) (lf 16040911075)) (lf 3211615)) (node (node (lf 10773132750418740527108) (lf 1026919677798547508) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 1080983764853276756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 134704133767248) (lf 1974385) (lf 1974385)) (lf 98965375320116))) (node (node (node (lf 1335443) (lf 98964502642716) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 1053942376819408950) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 1130496974085505032) (lf 14430134423) (lf 14430134423)) (node (lf 17249018097) (lf 747678907909849108) (lf 17249018097) (lf 17249018097))) (node (node (lf 14026940553) (lf 1053962166686400540) (lf 14026940553) (lf 14026940553)) (node (lf 2039989) (lf 963875879145603136) (lf 2039989) (lf 2039989)) (node (lf 123160269373646) (lf 1103489670912180246) (lf 123160269373646) (lf 123160269373646)) (node (lf 3309873) (lf 999906875724726340) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236557) (lf 8634112148975479734316) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530236715075) (lf 9150666034429723279432) (lf 55530236715075) (lf 55530236715075)) (node (lf 13282160193960349040712) (lf 1130534359494672422) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244399)) (node (node (lf 10847144912192639614982) (lf 9150611980239078457396) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12248998395249496195084) (lf 1117019159478976596) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 5460866824533992112136) (lf 974947) (lf 974947)) (lf 1053944574500093959))) (node (node (node (lf 13221568645) (lf 1008908577555300380) (lf 13221568645) (lf 13221568645)) (node (lf 16174686353) (lf 8043681238323460374586) (lf 16174686353) (lf 16174686353)) (node (lf 6510288981) (lf 1103463281961631756) (lf 6510288981) (lf 6510288981)) (node (lf 3482023) (lf 855766398478565398) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 1117021358502264860) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 8412724209487914467392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140752589553824) (lf 1130511268944838682) (lf 140752589553824) (lf 140752589553824)) (lf 3473723)) (node (node (lf 6375596055) (lf 7379535397975390371892) (lf 6375596055) (lf 6375596055)) (node (lf 14430052547) (lf 117656200593484) (lf 14430052547) (lf 14430052547)) (node (lf 16175177963) (lf 1130514568956166192) (lf 16175177963) (lf 16175177963)) (lf 3506553)) (node (node (lf 1450121) (lf 8633913996089433210934) (lf 1450121) (lf 1450121)) (node (lf 1958095) (lf 8855491115348650704982) (lf 1958095) (lf 1958095)) (node (lf 2056371) (lf 7674728314962298044424) (lf 2056371) (lf 2056371)) (lf 123154631229516))) (node (node (node (lf 106507) (lf 109956263641116) (lf 106507) (lf 106507)) (node (lf 12282388627) (lf 9150548933142830039098) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 134699570364428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293455) (lf 87967910264864) (lf 3293455) (lf 3293455))) (node (node (lf 5838921751) (lf 8633913990591875072044) (lf 5838921751) (lf 5838921751)) (node (lf 11732696719070832541726) (lf 109956800544840) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 57731139018789) (lf 134700912541728) (lf 57731139018789) (lf 57731139018789)) (lf 3244363)) (node (node (lf 2885984291) (lf 7896107282434980642868) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 1117019159478976588) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584177088541573198) (lf 138001460822078) (lf 13503584177088541573198) (lf 13503584177088541573198)) (lf 5637373959)) (node (node (lf 8633913991695749628042) (lf 1026920777310109750) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132505178546321) (lf 1026943868799320160) (lf 132505178546321) (lf 132505178546321)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679)) (lf 119856096591962)))) (node (node (node (node (lf 548871) (lf 837768490630152220) (lf 548871) (lf 548871)) (node (lf 8707709976289488437388) (lf 8855419040162426601526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973385285) (lf 1080992561886003306) (lf 5973385285) (lf 5973385285)) (node (lf 2056381) (lf 855760900920426508) (lf 2056381) (lf 2056381))) (node (node (lf 1433745) (lf 123151745450012) (lf 1433745) (lf 1433745)) (node (lf 12282388631) (lf 1116994970625966138) (lf 12282388631) (lf 12282388631)) (node (lf 69825498701903) (lf 137998642249748) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 999895880608448560) (lf 3309863) (lf 3309863))) (node (node (lf 1261056276323008520) (lf 94566456393772) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1597507) (lf 9150593976835685220424) (lf 1597507) (lf 1597507)) (node (lf 16577781927) (lf 1103512761596231716) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 125905692565667) (lf 1116991671688134708) (lf 125905692565667) (lf 125905692565667)) (node (lf 129207314768067) (lf 1035951066443415636) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129454063665) (lf 1103512764549021776) (lf 62129454063665) (lf 62129454063665)) (lf 100064886947894))) (node (node (node (lf 1089541) (lf 100061195714588) (lf 1089541) (lf 1089541)) (node (lf 1369155863667154988) (lf 864793388674187322) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 16577650839) (lf 1130507969201946632) (lf 16577650839) (lf 16577650839)) (node (lf 17248821441) (lf 855765300040679444) (lf 17248821441) (lf 17248821441))) (node (node (lf 1204243) (lf 1035951066443415580) (lf 1204243) (lf 1204243)) (node (lf 34638576050203) (lf 1053947873035190336) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338081) (lf 137998776336406) (lf 6510338081) (lf 6510338081)) (node (lf 3424565) (lf 114356189331536) (lf 3424565) (lf 3424565))) (node (node (lf 1946378253) (lf 8855491092258906521644) (lf 1946378253) (lf 1946378253)) (node (lf 55531042054213) (lf 123151745450060) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076604459) (lf 1103489672254357546) (lf 61030076604459) (lf 61030076604459)) (lf 3342703)) (node (node (lf 15503646887) (lf 1035926878798266420) (lf 15503646887) (lf 15503646887)) (node (lf 7449747535) (lf 128651317035092) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 5903624711100845686792) (lf 679987) (lf 679987)) (lf 102263910547514))) (node (node (node (lf 11074183301) (lf 1116994970222805020) (lf 11074183301) (lf 11074183301)) (node (lf 3691421747) (lf 1008908577555447866) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769417) (lf 1130491476795719692) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 1071939182069088278) (lf 3178761) (lf 3178761))) (node (node (lf 3557007381) (lf 810742496564248620) (lf 3557007381) (lf 3557007381)) (node (lf 12953559213) (lf 9150611986836148224064) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 1130525562596212762) (lf 7181492323) (lf 7181492323)) (lf 3277119)) (node (node (lf 4362346525) (lf 8633913994989921583156) (lf 4362346525) (lf 4362346525)) (node (lf 15503909059) (lf 1080983764853276748) (lf 15503909059) (lf 15503909059)) (node (lf 16175177901) (lf 138000521166896) (lf 16175177901) (lf 16175177901)) (lf 3416479)) (node (node (lf 10994520700901422022666) (lf 864791189114060854) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 53331750395977) (lf 8855446081551400173658) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056518695862450) (lf 936823496263729160) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9329164364))) (node (node (node (lf 1155211) (lf 1035937872303685660) (lf 1155211) (lf 1155211)) (node (lf 169328347856932) (lf 8855419042361449857082) (lf 169328347856932) (lf 169328347856932)) (node (lf 1126020317460381850) (lf 1130534357749841932) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277079) (lf 7231979450987862016036) (lf 3277079) (lf 3277079))) (node (node (lf 14362534034) (lf 8412580083304722071596) (lf 14362534034) (lf 14362534034)) (node (lf 105565935583406) (lf 109959619117128) (lf 105565935583406) (lf 105565935583406)) (node (lf 1099008066820260036) (lf 137999447556128) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244369)) (node (node (lf 11208532131) (lf 900818889976905780) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874249) (lf 136347898544204) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192090831) (lf 1103496271069052996) (lf 132507192090831) (lf 132507192090831)) (lf 119856096296988)) (node (node (lf 24741897609229) (lf 1116992771199696950) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823360086160) (lf 1117015861346893920) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130775) (lf 666609717644263436) (lf 16712130775) (lf 16712130775)) (lf 1080992560946429959)))) (node (node (node (node (lf 548883) (lf 98961684070428) (lf 548883) (lf 548883)) (node (lf 16040468655) (lf 8855464076158700388406) (lf 16040468655) (lf 16040468655)) (node (lf 12544182333624451366932) (lf 1103463281693196296) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007277) (lf 5903633724897170210836) (lf 2007277) (lf 2007277))) (node (node (lf 1695919) (lf 131948912214044) (lf 1695919) (lf 1695919)) (node (lf 16577388695) (lf 8265042170506912530496) (lf 16577388695) (lf 16577388695)) (node (lf 69825364418639) (lf 1103469879702585366) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 882809987549134910) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897477251082) (lf 8412697176895033917484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13624713411) (lf 8855464086054305038408) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 1130507971215212582) (lf 57731273498697) (lf 57731273498697)) (lf 3539301)) (node (node (lf 15369412773) (lf 9150548929844295155764) (lf 15369412773) (lf 15369412773)) (node (lf 8634058124478159274122) (lf 123153758814292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107217) (lf 16442523736) (lf 132507192107217) (lf 132507192107217)) (lf 1053942375476805643))) (node (node (node (lf 4630585349) (lf 1053942375476805660) (lf 4630585349) (lf 4630585349)) (node (lf 132504104607919) (lf 8412580091001303466042) (lf 132504104607919) (lf 132504104607919)) (node (lf 5973401685) (lf 1103496267042521096) (lf 5973401685) (lf 5973401685)) (node (lf 3227907) (lf 1071938082557329428) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 1035953265466703900) (lf 1812127763) (lf 1812127763)) (node (lf 1414162721943142426) (lf 8412679173491640680512) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288929) (lf 1103512760656707606) (lf 6510288929) (lf 6510288929)) (lf 3359031)) (node (node (lf 2214846491) (lf 1080958477025542188) (lf 2214846491) (lf 2214846491)) (node (lf 125907571876035) (lf 131948912214092) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630361895557480490) (lf 134701583630378) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3359091)) (node (node (lf 1368229) (lf 1080962875072053300) (lf 1368229) (lf 1368229)) (node (lf 14027448523) (lf 8855419057754612645974) (lf 14027448523) (lf 14027448523)) (node (lf 2007267) (lf 675614716802023432) (lf 2007267) (lf 2007267)) (lf 1053947875249963072))) (node (node (node (lf 73735) (lf 963875879145439260) (lf 73735) (lf 73735)) (node (lf 3691405347) (lf 981886979388637242) (lf 3691405347) (lf 3691405347)) (node (lf 1794139) (lf 1103475376589717516) (lf 1794139) (lf 1794139)) (node (lf 3326217) (lf 738678305724858400) (lf 3326217) (lf 3326217))) (node (node (lf 46732801187861) (lf 8043600165833586163756) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 9150620994035402981440) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 1103472079396962336) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 10625756967207516225564) (lf 8043645206227906461748) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 126458200129730) (lf 1035951066443415628) (lf 126458200129730) (lf 126458200129730)) (node (lf 69826572574827) (lf 1103512762401538096) (lf 69826572574827) (lf 69826572574827)) (lf 3441023)) (node (node (lf 129204361732267) (lf 8412580088802280210486) (lf 129204361732267) (lf 129204361732267)) (node (lf 12396644407632502292552) (lf 8855473103149164445786) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023543) (lf 5682263784414951669772) (lf 2023543) (lf 2023543)) (lf 125351037141003))) (node (node (node (lf 1155085) (lf 5637767196) (lf 1155085) (lf 1155085)) (node (lf 12685058213) (lf 8486529196882861523002) (lf 12685058213) (lf 12685058213)) (node (lf 745501) (lf 1103472078591655956) (lf 745501) (lf 745501)) (node (lf 3522841) (lf 1071946878650351652) (lf 3522841) (lf 3522841))) (node (node (lf 2214780949) (lf 864785694911365164) (lf 2214780949) (lf 2214780949)) (node (lf 35738356162593) (lf 1026930672914825288) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820014244) (lf 1130496975964553252) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490133)) (node (node (lf 15235080355) (lf 1026919677798481972) (lf 15235080355) (lf 15235080355)) (node (lf 13490495625) (lf 1035945568885194836) (lf 13490495625) (lf 13490495625)) (node (lf 131407411994831) (lf 1130534361507938372) (lf 131407411994831) (lf 131407411994831)) (lf 94563637493767)) (node (node (lf 97318390292645) (lf 1008906378532257846) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728595) (lf 8855491123045232099428) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 6493929530858903093260) (lf 2039929) (lf 2039929)) (lf 1117024657037197319)))) (node (node (node (node (lf 1335429) (lf 1026919677798285340) (lf 1335429) (lf 1335429)) (node (lf 12819226791) (lf 9150620988537844842550) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 1130491476527284232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826438225983) (lf 7010483405318030360596) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 11879456909) (lf 1008923970718318620) (lf 11879456909) (lf 11879456909)) (node (lf 1499317) (lf 1008911876090331200) (lf 1499317) (lf 1499317)) (node (lf 105785658223678075989245982) (lf 1130496975025029142) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178801) (lf 104460584681534) (lf 3178801) (lf 3178801))) (node (node (lf 119857170497674) (lf 8634103141776224976940) (lf 119857170497674) (lf 119857170497674)) (node (lf 1728707) (lf 9150620998433449492552) (lf 1728707) (lf 1728707)) (node (lf 66528037642341) (lf 137999850078246) (lf 66528037642341) (lf 66528037642341)) (lf 3342697)) (node (node (lf 56628540137507) (lf 981883683269722164) (lf 56628540137507) (lf 56628540137507)) (node (lf 5167996997) (lf 1117018059967332436) (lf 5167996997) (lf 5167996997)) (node (lf 1085498367919390896) (lf 138003608305758) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 981886982677020730))) (node (node (node (lf 4630814725) (lf 864793387331960860) (lf 4630814725) (lf 4630814725)) (node (lf 106114751766673) (lf 9150449853951027707962) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401673) (lf 1130525561388253192) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 720658410730946582) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 125352782102556) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 8412697187890150195264) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752589668560) (lf 1130494776270176282) (lf 140752589668560) (lf 140752589668560)) (lf 3522871)) (node (node (lf 2080595991) (lf 819754093328646196) (lf 2080595991) (lf 2080595991)) (node (lf 1026930679425286276) (lf 1008923970718318668) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234498250) (lf 138000118644778) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3408249)) (node (node (lf 1368201) (lf 8043618185729653817398) (lf 1368201) (lf 1368201)) (node (lf 1695947) (lf 8855464093750886432854) (lf 1695947) (lf 1695947)) (node (lf 2023651) (lf 6272631650169745866760) (lf 2023651) (lf 2023651)) (lf 5637767179))) (node (node (node (lf 1188989884648439812) (lf 1035933474257109020) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12148170915) (lf 1116994970223018042) (lf 12148170915) (lf 12148170915)) (node (lf 6107521051) (lf 1130507969470382092) (lf 6107521051) (lf 6107521051)) (node (lf 3162383) (lf 855771896036704288) (lf 3162383) (lf 3162383))) (node (node (lf 98966046916740) (lf 7084387488397454164012) (lf 98966046916740) (lf 98966046916740)) (node (lf 69823350956063) (lf 1053947874377547840) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772442819) (lf 1130507970812559392) (lf 15772442819) (lf 15772442819)) (lf 3195205)) (node (node (lf 15033958561) (lf 8633941016587685855284) (lf 15033958561) (lf 15033958561)) (node (lf 48933703852101) (lf 1035953265466703948) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438324327) (lf 1130517868430622782) (lf 69826438324327) (lf 69826438324327)) (lf 98965375057948)) (node (node (lf 6862972516324592599178) (lf 864791192469504054) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573321) (lf 1080983765792981082) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447)) (lf 1008926172627337306))) (node (node (node (lf 774698310208405636) (lf 125351037075484) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 1026922978078392378) (lf 1499191) (lf 1499191)) (node (lf 696397) (lf 1103489670777962516) (lf 696397) (lf 696397)) (node (lf 3277089) (lf 91266445148198) (lf 3277089) (lf 3277089))) (node (node (lf 5972959255) (lf 963864884029259820) (lf 5972959255) (lf 5972959255)) (node (lf 175926222913568) (lf 1117002666804412488) (lf 175926222913568) (lf 175926222913568)) (node (lf 65428391780391) (lf 1103489671851704356) (lf 65428391780391) (lf 65428391780391)) (lf 3424599)) (node (node (lf 55528894275619) (lf 98964502839348) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 117656200593492) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 1130525565817438282) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1026915279751708679)) (node (node (lf 103915460059277) (lf 1080963973643927606) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107586627) (lf 1080989263351119972) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161176) (lf 7010501415318493364236) (lf 206716307161176) (lf 206716307161176)) (lf 900814488306286620))))) (node (node (node (node (node (lf 286725) (lf 1116987273641295900) (lf 286725) (lf 286725)) (node (lf 8707655931444491223180) (lf 8412697182392592056374) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569875) (lf 1080990362862747750) (lf 14698569875) (lf 14698569875)) (node (lf 2056379) (lf 7010555458514021908492) (lf 2056379) (lf 2056379))) (node (node (lf 647199) (lf 8456339484) (lf 647199) (lf 647199)) (node (lf 11437512784544503578646) (lf 8855491099955487916090) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 1103503964429336596) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 855780692129726512) (lf 3211559) (lf 3211559))) (node (node (lf 5972959241) (lf 1035922479140995116) (lf 5972959241) (lf 5972959241)) (node (lf 106115557105825) (lf 963880279876485192) (lf 106115557105825) (lf 106115557105825)) (node (lf 15504007335) (lf 1130525563267301412) (lf 15504007335) (lf 15504007335)) (lf 3277151)) (node (node (lf 10773348923200854310916) (lf 1035926877187506228) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 1117012562409111636) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856913489) (lf 1130525566220091472) (lf 62129856913489) (lf 62129856913489)) (lf 1116991672963498036))) (node (node (node (lf 1597587) (lf 837769590141796380) (lf 1597587) (lf 1597587)) (node (lf 62126769446957) (lf 1080963974583681078) (lf 62126769446957) (lf 62126769446957)) (node (lf 16577716439) (lf 1103478674856214536) (lf 16577716439) (lf 16577716439)) (node (lf 17249018081) (lf 765693306419363860) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879587985) (lf 1117012562409111580) (lf 11879587985) (lf 11879587985)) (node (lf 2040001) (lf 981890277923520576) (lf 2040001) (lf 2040001)) (node (lf 123160269340878) (lf 1130514567211335702) (lf 123160269340878) (lf 123160269340878)) (node (lf 3326257) (lf 107759119564868) (lf 3326257) (lf 3326257))) (node (node (lf 2214830107) (lf 8855473077860397006892) (lf 2214830107) (lf 2214830107)) (node (lf 55531042021443) (lf 1117002667207360584) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282196222757368004680) (lf 1103478677137915946) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3260783)) (node (node (lf 15503515811) (lf 1026919679543509044) (lf 15503515811) (lf 15503515811)) (node (lf 1695823) (lf 126452293746772) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 6051162634893771505672) (lf 974931) (lf 974931)) (lf 1053944574500093963))) (node (node (node (lf 10000375941) (lf 1026922976333217820) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607889) (lf 102260219150394) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865737) (lf 1130484879725854732) (lf 66526426865737) (lf 66526426865737)) (node (lf 3514795) (lf 855766399552307222) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 1117024657037197340) (lf 14161240211) (lf 14161240211)) (node (lf 12953559227) (lf 1008911878103760960) (lf 12953559227) (lf 12953559227)) (node (lf 1859683) (lf 1130514567479771162) (lf 1859683) (lf 1859683)) (lf 3522875)) (node (node (lf 6375858207) (lf 837768492375031860) (lf 6375858207) (lf 6375858207)) (node (lf 15503794371) (lf 1008926169741606988) (lf 15503794371) (lf 15503794371)) (node (lf 15906726117) (lf 1103496269726875696) (lf 15906726117) (lf 15906726117)) (lf 3539321)) (node (node (lf 96768164659336) (lf 8855274924974350483510) (lf 96768164659336) (lf 96768164659336)) (node (lf 16040845519) (lf 9150666042126304673878) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 882780299661443080) (lf 1859795) (lf 1859795)) (lf 125351037075463))) (node (node (node (lf 221195) (lf 109956800512028) (lf 221195) (lf 221195)) (node (lf 12550824099) (lf 963872583295090746) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331868874) (lf 1130525561656688652) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326223) (lf 765702102512386084) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546408279781031942) (lf 837764097147093036) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911309487) (lf 1008916274136842312) (lf 105015911309487) (lf 105015911309487)) (node (lf 1603338648727339076) (lf 137999447425056) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3342667)) (node (node (lf 2886000675) (lf 8043681235024925491252) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 126452293746764) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503584177088541540430) (lf 1130534361105285182) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 5637373963)) (node (node (lf 1417261) (lf 1035927976699068470) (lf 1417261) (lf 1417261)) (node (lf 132506252353681) (lf 9150639026026098540640) (lf 132506252353681) (lf 132506252353681)) (node (lf 7986798647) (lf 7674512144379207122956) (lf 7986798647) (lf 7986798647)) (lf 1026943867054456843)))) (node (node (node (node (lf 155659) (lf 864790088797028380) (lf 155659) (lf 155659)) (node (lf 11879702699) (lf 981884782781349942) (lf 11879702699) (lf 11879702699)) (node (lf 5973385237) (lf 1117021358905032810) (lf 5973385237) (lf 5973385237)) (node (lf 2105589) (lf 855760901994168332) (lf 2105589) (lf 2105589))) (node (node (lf 1695889) (lf 125351037141020) (lf 1695889) (lf 1695889)) (node (lf 12819292327) (lf 900825484228100160) (lf 12819292327) (lf 12819292327)) (node (lf 69825498701855) (lf 1103512760522489876) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326247) (lf 96764003287088) (lf 3326247) (lf 3326247))) (node (node (lf 1269787) (lf 8412679162496524402732) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 1008916276150272072) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 1130534359360454692) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3375461)) (node (node (lf 12148121765) (lf 98964502904884) (lf 12148121765) (lf 12148121765)) (node (lf 981897982089117834) (lf 1053965465221333076) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792662138960) (lf 1130534362313244752) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 981884783653765174))) (node (node (node (lf 872488965) (lf 1008906378532012060) (lf 872488965) (lf 872488965)) (node (lf 167133284139057) (lf 7896071256936496496698) (lf 167133284139057) (lf 167133284139057)) (node (lf 1108007568553951382) (lf 1103489669972656136) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3187075) (lf 882786896731209748) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 1080987063388209180) (lf 1543675923) (lf 1543675923)) (node (lf 32439015923739) (lf 1080969471202066496) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018385) (lf 1130525562327777302) (lf 53332690018385) (lf 53332690018385)) (node (lf 3473717) (lf 1071971067906162768) (lf 3473717) (lf 3473717))) (node (node (lf 18143888187405) (lf 9150638997438796218412) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 125351037141068) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 1130514568553513002) (lf 58830516477995) (lf 58830516477995)) (lf 3375473)) (node (node (lf 127005875364007) (lf 8855491096656953032756) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989323) (lf 1117024657037197396) (lf 6375989323) (lf 6375989323)) (node (lf 1666396739890462770) (lf 666607517547266056) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981890277923356679))) (node (node (node (lf 13221666949) (lf 102263037575196) (lf 13221666949) (lf 13221666949)) (node (lf 3959857203) (lf 1026922976333365306) (lf 3959857203) (lf 3959857203)) (node (lf 6510288969) (lf 1103472078054785036) (lf 6510288969) (lf 6510288969)) (node (lf 3211529) (lf 720660608680460314) (lf 3211529) (lf 3211529))) (node (node (lf 5704491029) (lf 6863008545114027376684) (lf 5704491029) (lf 5704491029)) (node (lf 12685058221) (lf 1026926276613275712) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 134700510019610) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 6509830173) (lf 8855274923874838855732) (lf 6509830173) (lf 6509830173)) (node (lf 15503909071) (lf 1117012562409111628) (lf 15503909071) (lf 15503909071)) (node (lf 15906676909) (lf 1130525564072607792) (lf 15906676909) (lf 15906676909)) (lf 3359103)) (node (node (lf 10994736873683535806474) (lf 864791189650931766) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843418185) (lf 1008926171754922074) (lf 62127843418185) (lf 62127843418185)) (node (lf 2040053) (lf 74773770731528) (lf 2040053) (lf 2040053)) (lf 117653516222471))) (node (node (node (lf 1269899) (lf 1080973869248479260) (lf 1269899) (lf 1269899)) (node (lf 169328347856916) (lf 981886981804605498) (lf 169328347856916) (lf 169328347856916)) (node (lf 794715) (lf 1103464382010146836) (lf 794715) (lf 794715)) (node (lf 3293463) (lf 855774095059959844) (lf 3293463) (lf 3293463))) (node (node (lf 117659959222418) (lf 8633941012189639344172) (lf 117659959222418) (lf 117659959222418)) (node (lf 105565935550638) (lf 963880277192114248) (lf 105565935550638) (lf 105565935550638)) (node (lf 1099008066820260004) (lf 1130534359092019232) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293521)) (node (node (lf 11476967587) (lf 98961684267060) (lf 11476967587) (lf 11476967587)) (node (lf 57730333745161) (lf 981902372551442516) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507192090799) (lf 134703328460868) (lf 132507192090799) (lf 132507192090799)) (lf 123154631229468)) (node (node (lf 26941055082509) (lf 100064014467126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1080987069898670224) (lf 8855473108646722584676) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577781975) (lf 8781316788803793485836) (lf 16577781975) (lf 16577781975)) (lf 1117021359777448042)))) (node (node (node (node (lf 548899) (lf 963869282075574300) (lf 548899) (lf 548899)) (node (lf 11745452199) (lf 1026920779055136822) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 1103464381204840456) (lf 1761367) (lf 1761367)) (node (lf 2007229) (lf 675621313871790100) (lf 2007229) (lf 2007229))) (node (node (lf 113261375783050) (lf 136347495596060) (lf 113261375783050) (lf 113261375783050)) (node (lf 105015642742935) (lf 900825487046672448) (lf 105015642742935) (lf 105015642742935)) (node (lf 105784551419033653416149022) (lf 1130491477466808342) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260715) (lf 936853182003937342) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 9150566939844758159404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161584323) (lf 9150611991234194735176) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 1130514568285077542) (lf 66528037642343) (lf 66528037642343)) (lf 3457383)) (node (node (lf 15369281669) (lf 963869284760207412) (lf 15369281669) (lf 15369281669)) (node (lf 44535388921925) (lf 1035953265466703956) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507191877809) (lf 134706147213400) (lf 132507191877809) (lf 132507191877809)) (lf 1053942377691824182))) (node (node (node (lf 2483134469) (lf 1080963973643681820) (lf 2483134469) (lf 2483134469)) (node (lf 12953460909) (lf 8486367067296275890234) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769431) (lf 1130517864806744072) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 1071938082557460500) (lf 3252619) (lf 3252619))) (node (node (lf 5570256915) (lf 1053967664244621340) (lf 5570256915) (lf 5570256915)) (node (lf 105016045559979) (lf 9150548936441364922432) (lf 105016045559979) (lf 105016045559979)) (node (lf 141302345490641) (lf 1130534358420930582) (lf 141302345490641) (lf 141302345490641)) (lf 3408183)) (node (node (lf 2214846487) (lf 1116987274044571692) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 136347495596108) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407411962059) (lf 138000118513706) (lf 131407411962059) (lf 131407411962059)) (lf 3391859)) (node (node (lf 11208532105) (lf 837769591349788726) (lf 11208532105) (lf 11208532105)) (node (lf 1712335) (lf 8412724221582542372950) (lf 1712335) (lf 1712335)) (node (lf 2007251) (lf 675614717875765256) (lf 2007251) (lf 2007251)) (lf 1080969473014235200))) (node (node (node (lf 188423) (lf 981890277923356700) (lf 188423) (lf 188423)) (node (lf 3691405331) (lf 1026922976333430842) (lf 3691405331) (lf 3691405331)) (node (lf 6376087635) (lf 1130496974353940492) (lf 6376087635) (lf 6376087635)) (node (lf 3178765) (lf 747685504979615776) (lf 3178765) (lf 3178765))) (node (node (lf 98966046916740) (lf 8633895976193365557292) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738356244511) (lf 1035933475868033088) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772475619) (lf 1130494776672829472) (lf 15772475619) (lf 15772475619)) (lf 3473729)) (node (node (lf 123708011454609) (lf 8265006135112823734324) (lf 123708011454609) (lf 123708011454609)) (node (lf 126458200178888) (lf 1080987063388209228) (lf 126458200178888) (lf 126458200178888)) (node (lf 62129856929871) (lf 1130534360165761072) (lf 62129856929871) (lf 62129856929871)) (lf 3506559)) (node (node (lf 129205167038635) (lf 8486367065097252634678) (lf 129205167038635) (lf 129205167038635)) (node (lf 12396716465226540220488) (lf 1035947769519194202) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8523817079) (lf 5903624713299868942348) (lf 8523817079) (lf 8523817079)) (lf 126450682986507))) (node (node (node (lf 42334217805837) (lf 117653516156956) (lf 42334217805837) (lf 42334217805837)) (node (lf 12685058197) (lf 8634103149472806371386) (lf 12685058197) (lf 12685058197)) (node (lf 794709) (lf 1103473178103300116) (lf 794709) (lf 794709)) (node (lf 3195163) (lf 7231979452087373643814) (lf 3195163) (lf 3195163))) (node (node (lf 1543675913) (lf 900814489111822380) (lf 1543675913) (lf 1543675913)) (node (lf 175926223028272) (lf 1035937872303784008) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 1103478676735262756) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 12013887651) (lf 1035926877187440692) (lf 12013887651) (lf 12013887651)) (node (lf 14027399305) (lf 1053959967663112276) (lf 14027399305) (lf 14027399305)) (node (lf 131407411994799) (lf 1130517869235929162) (lf 131407411994799) (lf 131407411994799)) (lf 963864884028997639)) (node (node (lf 97318390292621) (lf 1026920777310175286) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 9150639028225121796196) (lf 5839167571) (lf 5839167571)) (node (lf 66528440295513) (lf 6272586616372495335436) (lf 66528440295513) (lf 66528440295513)) (lf 810742494416699420)))) (node (node (node (node (lf 1597573) (lf 1035926877187244060) (lf 1597573) (lf 1597573)) (node (lf 16040452263) (lf 1035927978309894198) (lf 16040452263) (lf 16040452263)) (node (lf 12618104419557713788950) (lf 1103472077786349576) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884563640414) (lf 720657310145576980) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14026940557) (lf 1026938369496236060) (lf 14026940557) (lf 14026940557)) (node (lf 1581239) (lf 1035933474257207360) (lf 1581239) (lf 1581239)) (node (lf 123710025195735) (lf 1103478675795738646) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211569) (lf 1071961172301512766) (lf 3211569) (lf 3211569))) (node (node (lf 119859250946186) (lf 8855464070661142249516) (lf 119859250946186) (lf 119859250946186)) (node (lf 1859779) (lf 8855491107652069310536) (lf 1859779) (lf 1859779)) (node (lf 62129454227529) (lf 1130525563401519142) (lf 62129454227529) (lf 62129454227529)) (lf 3391851)) (node (node (lf 1324087979878400006) (lf 8412724202890844700724) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 42336231399437) (lf 125352782102612) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 1130534363252768862) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 1008908580441292858))) (node (node (node (lf 9463472261) (lf 102259682131996) (lf 9463472261) (lf 9463472261)) (node (lf 132503030833297) (lf 864793391492759610) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901719) (lf 134699302060040) (lf 8120901719) (lf 8120901719)) (node (lf 3326211) (lf 6272631657866327261206) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 1080990361923141660) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 8634058116775067467840) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709957996704) (lf 1130496975293464602) (lf 123709957996704) (lf 123709957996704)) (lf 3359035)) (node (node (lf 4228112411) (lf 819754093865517108) (lf 4228112411) (lf 4228112411)) (node (lf 1026930679425286276) (lf 1026938369496236108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023324234498218) (lf 1130534359763107882) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3424633)) (node (node (lf 1450149) (lf 8264979114614571089974) (lf 1450149) (lf 1450149)) (node (lf 14966972619) (lf 9150611998930776129622) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 6493992579054663139336) (lf 2023635) (lf 2023635)) (lf 9328820300))) (node (node (node (lf 13490004101) (lf 1053947873035026460) (lf 13490004101) (lf 13490004101)) (node (lf 12148170899) (lf 102263037788218) (lf 12148170899) (lf 12148170899)) (node (lf 52232909905947) (lf 1103489670241091596) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 882793493800976416) (lf 3211535) (lf 3211535))) (node (node (lf 12080816260) (lf 7379535393577343860780) (lf 12080816260) (lf 12080816260)) (node (lf 69823216705591) (lf 9150666030031676768320) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442787) (lf 1103489671583268896) (lf 15772442787) (lf 15772442787)) (lf 3227973)) (node (node (lf 123158188531856) (lf 8855301945472603127860) (lf 123158188531856) (lf 123158188531856)) (node (lf 57729796874309) (lf 1080989262411497548) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438324303) (lf 138001460691006) (lf 69826438324303) (lf 69826438324303)) (lf 5100503047)) (node (node (lf 8633859947400709554314) (lf 900819986669961270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132506252353743) (lf 1117012562812010586) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800679) (lf 6493920523659648335884) (lf 8523800679) (lf 8523800679)) (lf 1053962166686400519))) (node (node (node (lf 79174300680324) (lf 126450682920988) (lf 79174300680324) (lf 79174300680324)) (node (lf 30239992635415) (lf 8634112156672061128762) (lf 30239992635415) (lf 30239992635415)) (node (lf 696349) (lf 1130514567077117972) (lf 696349) (lf 696349)) (node (lf 3178789) (lf 792726998811541546) (lf 3178789) (lf 3178789))) (node (node (lf 5972877321) (lf 981879282807177260) (lf 5972877321) (lf 5972877321)) (node (lf 12953575601) (lf 109959619182664) (lf 12953575601) (lf 12953575601)) (node (lf 13208400242012188368994) (lf 1130514568150859812) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3490135)) (node (node (lf 29140078338053) (lf 963869282075836468) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829979623499) (lf 1008926169741606996) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080995317913600174) (lf 134703731245130) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1053936880133685292)) (node (node (lf 103915728511117) (lf 1116992771199762486) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698602707) (lf 1117018060370149476) (lf 14698602707) (lf 14698602707)) (node (lf 206716307046488) (lf 738667310608580620) (lf 206716307046488) (lf 206716307046488)) (lf 94563100622876))))))
set_option maxRecDepth 524288 in
private def p28092 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b8456c855d15a53e3e30586090b353e363358f8b8e721982116c0890b161994116863d8c7a1a927c4c06700d232fa7c3c06d01013e1610e8607051e0bc27c1ccc1027a32827bcccbf027a327279dc06d1e7519a63a486689ecb1ca433c42418c0e180c7c1408b8c1a182c303860304823d940368f79011608747b882051f0705c40f24f8186e60cf27a7c60705fe0a3c175408b9ef2343c692816300b209040f3860d0c16181c0458f4f19de0c0c6ab820504320bc41768f7584fa0bcc7ba4f7f9df208a2045c2410116355c1098607046e0bb2045cf791a1e34940b18f6500da09040f3860d0c16181c3018225040a08640f280251e5e334c0338f7d04323d94036808b074e025a7bec0590c0e02247a2866105e618dc175868904fa067a7bdcf4d05e609f41754f799eca01240458f7780da01fa31cc6390d093dd61148ef9033d3dce3a486849ee3084c3038f6f85fe0bb27b5c74b0ced3d96120823d0426181c176824105fe08f6306860b0c0e180c104820d00e208647b5408b8482183430586070c06022c04682ed047a3d941048f6d841a3dae0b781e49ecb0904303808d05da08f46ab82f3011e022c0f386050c06027c04d80990726363c6778c431b063d3c02a806b0d453d6e04486771eab1d2c32f43038c0e084c18182ec9e7b022479e867a8483181c7aa8f5719de09046ab82ff05d60a4465b81c501f6310a7abc60706020bb2120c75b1a7e09040f48d0f03d631b4024806d19de070c621807d0e620a4407d8cb69eab09043ad8d3f011a02441098d5703d207ac6878c6d1ea7012403e4f31817203aa48cc19f122f19b4394868a8c731d2432642418c0e18e417582910c0a090448c86390c0e0bac7a9875b1a7e0b4c65b8f310542178448b86211d7e3aea3bdc37700c518e630386391ec11de61db80968c730bcc3ad8d3f0c0a09043bd87791ea601a404680950426355c31c830119dd3cfe3a8873484831d6c1208d3e8eb7181c30180711ea909067ab82f31e7e3d4c30280691eb6367c120808d0122025410e82131a4a355c02c8f64848301a4179860705e209f414b8d2500b2059c0cf86850d1218bc31b869d0cc209041148d5684833d4c12083030eb6025c1d380888eb733bc036806f18da334c092875a9eb701a479f8f530c0e3ce47ad82f104fa0a5c692805902ce3d640cf4f698c6e3d9e33080889ec701b47afc03f01013d6e3028603012202547a38f5a9eaf3d5c79fcf530c0e181465b8f3f1b3e3d8c1768095043212a469f84171e633d7c05680b51e613d8e79f8d9f196e015c7a9860505e63d8c0468091012a084c10c8d571a7e01a47b2c6390d4633bc7698d8e9ec7181c7b04f3f9e7e11847a88cd29ec30a7c1784f5f80ae181c17582ed04fa08740738d250cde059c0cf8f5d8c7a1a3279fc6070c0a360c039845b1e7d3d6e66984610726360a38fc74d0e3d3d6634680890c7a19927abc60705220baa7a3c6070c0a3d1a7aac21903c13d4e7a78cef1ea2334c09e8cb70c0e0a4418082ea9ea3181c302811f80de047a7a7c6070c0a04d409b8cd3196e01bc7a34f4d82ce067a7a5c6071e93181408f4f47818204827a2c2291e8702247a0c69d1e7b1d2432e46a38c0a180c114869d0c5e197404483a91e6d18e6303860504521a74351862f0c72197433e80891e72367c25284ab02aa3cf479fc11f19a53cf60918125192231b479dc04700f93ce63028603075e3cde5b18d828e63181c04682f08c8b19143984f358bae188475f85f89e67170c2dd81ad0a1d3cc66698f2f8c0e1814785c06f02413b0e2eb8ec28d7b181c11082ec8c93192435e41759e161afa0b9c17302ea1732796cf171e3f3c7c3a74f2b8bae188a783cf070d7d3ca61278f278bfa3c961378f238e7a3c863a686aa8c871cfc32186d505ed3c7e325873b0bf93c762e786250c013c6e2eb85fc9e33192c3684f178bc6188a78ac15305f13c4e32586d105f13c4636886b58ea21ad2787c15105f11ab635682f90c861b52786c74f1e171d443544f09849a09ba339c0e5050d191e32386729e0f1d4439d4f058b9e1802781c6430d720a1a37cc7510df1099e30382bf0582099c0ef42478e821ab211ac247046a025a780c21903b90fce10b81de87d30fa404783f29dff178c16d82849dfb0afc77b807102de08640ef41f982de07e40ee4edd8852108c0644b6986363b725b1c073077a0c6c1ca4b5d96ba2d7e5af85110a3a2d925afcb690a262d8a5aecb6116be145c5ae4efb84563be634287490d390b0e30382cb05853bde30382c29deb0b3430d4ef386a617bc1a84ef1812600aa777c3bd06a13bb605081589dd716642d182151dd30f1c04b4ee78b7a171c21743d987520f62772c0a102b53b8e22a8ed31db53b861dc83f09517180c3038a8a9dbf029c1244edd80e60ef41c744bb8976186a25bc4b70c353b6e619846118793b6621785ef1dad3b3e03983151d9d3b5e1db83731dab0c4c1a94ed389720ee42524ed1814a0de61bc80629d9f0ed41c74ecd876e0ddc1a84ecb82e20772764c5fb09d23b1e39e87118e9a1c42762c3dd07c6025a761c5fb1d83188475fc73b1d7b1d443a74ebb8bb610fc2fe4b919d762e442198bb89d7710dc2218b789d7317742fe4eb78bfa16a41364593844e164a75ac25305aa0ac2759c171042e06c20f8c22703e1) (q (ReplayFast.packedGroup 6 0x3ec6708f57043234bc7ce8fb882eb09b40ba82b28c6f1d4435f423d84fe3d847c2808b0c1a182c30485c30b76166c287823d1a163eb42c484f9040a33d47ce8924847b170c2d9860b09de071c302860316c6360431b858909f2249c5f7823d09ca026401f8d6b135f0dd4031464181fe35ea31bc1e703d21d6c69746338c0e0bb2317c21905d913f63028603125509fe0458f790a5a286432083b100d63d847c2827f026e04f431784fd0602182c30486030b8616ec2cd850f0c66089c60084f91ea23342319c60315a22b4c2ac8adc8c5f059c02c8607039e1a44349862f0c661a743438f7b045113f630586090c06170c2dd859b0a1e26bc676427f82ce016430386031efa02240f4865d0cc218bc31b869d0d123ebc7a684fd09f209f413f82eb05e60a9c151822f0ab226c4607826d1f9b3c8c2fd4f799432190402c808b076201ac7bc875b1f9a336409b80890cc218dc34480fb184a070c69e8cf509f2058c0d04fcd9eae0c047e5c08d02b13de6320805901160ec403587251ec2079c7e58d3d0b123d0c7a88f789f9708f403681e71432190404583b100d63d843038603043207947ab802502c23cbc7be8f25826e04f465c4a198c82022c1d8806b0e4a3d847c286070c06286464e8071043207840f28f5703ce00940b08c971e5e324c09a8f7c943314b450c4c518d263e4c1154a198c16182430185c30b76166c2878cb3135f162427c8c008fbf07a462847318c0628945108559143119060458f851ec21c943988d110a5a181c16987df19ae0c0417582a1053a1902355cf250bf5190630586090c0e180c2e185bb0b66166c2878d230b1230045438c0b135e2b4c289824f05f22fd436984ef0c8205ec355826c8fbf022c7c28f610e4a1cc46888c9b00ae0ec403581371a4616247a181e919e2070c07d8c228e63326c02b83b100d6181c3018071043207840f281e7004a3cbc65e813d1e86162469147258fbe3e1439887251f92345a32cc74b0cb13d0e7a1822a9f93180c3028b628e4b022c39287310c0a180c27c8b631b012f4e13e8f4c8e633d1c3928f8501161cc465e84f919a11cc604587310a5a1c9422e8bd28c97192c3a7862297a7182c30486050c062f4a7e3cf9b1b0d3cfe7cd8c668e1f16bc79f870e97a72f6c2ac859b17b11cc67a38f890e4a022c7b08f850c0e18143018d11197e01645b18f9b1a5e34e41d8814108c2022432e865f0cc218bc31986370d3a19dc37186890e622f4c0cf827d05d60bcc1178fc38ab2154c5ed4bd383ce180c3028b631a5e0ec430586090026005c0b1811307120e1467a85530aba01dc5ee87e518ae3efc2cf473180b20ec4044865f0c661b8c32e862f0d3a3df411580170aa60e22392cf4701163d847c286050c062d8c7cd87250fbe344469c8cbf1a5e0ecc03580591f3634e430381410e6202247a2866105e618dc175868904fa068a398cf9b1a7211840a0806b00b202240f3806b00b2181c32f86610c6618dc33b86e30d12068c0d0827d0026005c39882f102260e1404880770106315a3efc60704320a4417847259f363d1c0458f611f0a1c943ef852d1f8232f45e98d1e9f8301a402c81671f5e3ede0e786871ed31d2c3494bd381163e147b087250fbe14b430286030b8616ec230850f17a51f7e0348f9b0c0618145b18f47198e345c6be814102ce0ecc7be472580d23e6c301860516c63d1c0f381e903d61c942c585890fbe3da27c5cf8b0d111f7e30286030a5a3f0c7db80591f821f7a7dbc3b11f8601a47db8fc70c6e1a247d78d229f8f01b43308089028232ec7df8cc89f87319c6838d8700da3efe0248fba8e4b3e6c7a38fbf076214b42b187250c6e1a247e18d1f1f8b01647d74fc38c1618242cd86050c061fb45ec8faf1f83118465e4fbf80d23e6c301860516c63d1c7b4ccc71a2e35f402c8faf07663da27dec06d1f77027c03e4f9d8c0e180c7ce8c009f73345c77d8fae925701cc1c949258c0624944958555124d3ede0348c531896319c7b48fae9f6b19743a486569f67181c3018a850aaa29fa7b4c68902823da27d8c16103c93ebe0b381a09f57079c0404fa7860205627d2c60d0c163e660e18f989f3b072c5404f99840a02027b0cf9d00da3e14689808b1f563eb46948d8b012a3e647b08fa69f33059c02c8fa51e8e33047d180590d1218dc330808902823e646a74d8b8c0e362a7d6c6070432362a7d5c6070c06019c0348cc11a523cbc10c8fa9804a07927d3cfa300b2181c04486610c6e1a247d3827d05e2086469481671f493e9e02c86070c06067c7a681611a5208640f24f9d81163e8c7c28d1300b2181c11e8c5b0eb601946948f9d1f4e022417880951ec218147a38cc102823e0c6a74fa782ce016433086370d123e960d08f9f89f2354a7cecf8501163e746a48d13047a1d6c694816700b209f40cf86890c6e198462d80651f463e7c0444fa38c0a180c1d88fa196c635127cfc6051ec23d1c6608141026a353c7698cda9f3b344c11e875b1a52059c02c827d033e1a2431b866118b601941d680891ec23d1c66081411f36353a7a3c06f1e8d3e6e1e18f998c0a3e0e21484a89ec33d447c14d8b9ec20bb249ac58b0b12362a493c603124e24b42ae89349f2f2d8c663422d875a08b27cac6591f271d2c34f4f9180e62b861da80968cd71ce43354ad38c06) (ReplayFast.packedGroup 6 0x180c16c89b1049e0ad435f87510d5209bc3f8c0d31759090602c8cbf1f12059c7db8f4c83a3300c17f87a50482074465e424199861dfc3018607048218cc3f888e512620b6414f88ee8fe3183430587f08c67330c306860b0c661fc60da82048f4f288451c46338c06181c53f88e483a31e9417f877f03360744179829f054e18ca3bfc60d0c16180c038806d04121dfa319c2ff19821e943198f7f125d1a163a4869d045118ce31982ff1806330c3d2860d0c16180c30382df050224c46078c9301d600940f28cbf040a3f040c88cd10a262fe2319c2ff1806330c3d2860d0c16180c30388e5138a2a241408c9301d600940f28cbf040a3f040c88cd10a2629da0e8ccbd05fe300c66187a50c1a182c30186070c6632e43428a8b11ca1ea43d38a3905b624bc34487390d2a074465f81e502de08343dac09b02b11a163198cb9180632f417f8cc119861e94510827d00b2180c3da82d905ae1fcc497868d0d0a1c243a486650d3a08ac2c289430fe202224a1c603074e025c2bf80a919a60eb4664492f80b2180c303892e8f6b016430186070f6a08a435087390d1224be7a6819f1f6232fa319cc030c6632f402c82ff1982330c3d286050c0604e417a87b3157e2b747a28493123b3e6c6664633997a330c2e285bb0c06181c649829b050228844e242ff8f4a247417f87a5123a3f4c319491d9286180c4978cc315a208ec11b8a21123a0b6460685b30b86182c30181bf054233442778c0f0a3a2fe248ec92f123a3342568c92f1986250c301893105b20b7c477829f11ad24be4a185c50b76180c7a381b9053624bc510823714ff24c416f88d69443180c51082d505be2b72510c603144a0b644ec492f8b8616cc0df860b09de3d1c2e285bb03720a6c30486031aca247449788d7142608ec510851d1e0a288a497c943044a094c49682b2923b180c2e185b3037e182c277891d037216ec4778ac9047608c456c85111e922b42496c2f71e321afa48ec237054e090c496891d0a3a24ba4a1c6030c0e239411d823704622a1c51c863312863d1c3038603150e2a2c2d985c50b8616ec30581b9037e0a6c27789c514ee0b6c6b2851114fe3d26287894d878a15fa4a1ca8b0b66170c30586030c0e330c16d89c5037e0a8466884ef1512147453b47a598061e944a18a8b0b66170c30586030c0e3d2466181bf197613bc53b8181129a0a8c14e8a391fb30b6c4e247a59ea21e927a4c6030c0e1ea47a44f2f9e4609b23d2ccc11286300c66186030c0e1ea40f38f2f011a1e9465d81e903de32fc62581e3003a02023d2c9431806330c6608f2f0c06181c3d481e7036a3f6465e80951986330430386030f4e1e945458cbf0446059c0e986950d261ce43a586890d3e3d347d782db09ee3f5611785850af13cbe303860312861e9c3d487a51516079c0f08cbf03d232ec0da8cbd19a2059c0e986950d261ce43a586890d3e3d347d782db09ee13e41178cd30b0a15ea6c5c5e10916188a4a1c94318073f4c6c549439e5e250c7ed86bf0ea21b446018d41037e33ec17b8fe898073cbc4a18cc303ce300c6958fdb0d7e1d4435481e91faa3f8e127826c9e5f3d447974fe19ab60ec46b34c0380de180c3038c029fb305bc0f14f2f84fa250c3038cc31fa60bc24a1c1e70c06181c7ec894304fa0b7c3f98f51197e078c0128171197a0a040758c929807078c0128f2e92873f6c35f87510d523f9460182d91285300e7ec82d318063d1c7f1495d82c2078a4a1c5b30b86182c3018943053e0a744ae826d02f613bc7f349438b66170c305860313b2250c136817b1fc13f967ec82d31fc93f6e7ed82d31fb20ad41298fe5849e3f8c7a38c0305b2180c4a1860312ba0a744ec4fe383ce180c3038cbf00e2078c0f0801d02de02341078cbb198207bc0408c4a9fb3079c7a88fe51fc60b647f58fd9036a06fc60d8cbd19a2330402a8f4d03d61a14625874900da012434e822f0b1a3eec6644fed86ce00d402e4feb99763fa62d985c30c16180c2778fe713b2284c0c089429fcf0a7c14e895d03022b227f1c5b30b86182c3018a251fce32ec14e8fe29fcf180c3f981e7037e0a7c6608add03d60bd46258fe719713f967a882d303ce1834304860305be0b543f98add1fca06fc660830b03d6312c7f3c09b1ea53f962d985c30c16180c65d82a31fc726c40c084ef17f13f860c084ef14253f7e22589fa980716cc2e285c30b76182c3018a2505360a8414e81b5035a303c4d884ef180617645fc818109923f762898ec89fb70acc129824f1fa93f660e281c3198207a465d4fd59faa3f5e7a88cc29fab181c7e982ed0c06250e14f82a312853f4e110821304793f4612982df05653cee04d8f3a8e9f1d443a78f2a9f9f093c15986bf0ea21cec2fd4fb9997e14b46634edb9db6306a7d6c5a30afd3e761dd80969f1b0ebc3924f7d81323d8a7bdc2211b153de614880ea82eb093c0ba4f259e4a324c09a8c969ec302247aa869294331d2434847df94321f7c62b4f578c0a180c5b18d2e9a170bcc1174c798e721a22600cc9d18f203dc6124a1983de07ac67a46518e721942493c52d1a2d2496302860307621c9213fc05701123e34073423d9f0a1814301827f047a1c965b18d16847b016413f872501163d847c2860b0c12170c2dd823d0386166c2878fc9194e30cc6c0858909f2))) (q (q (ReplayFast.packedGroup 6 0x319a683c05507260f141d38067027e022468e86630e521c1c6838b0906d60d6c33087390d120c3400b9079082e0d5427b81a0a0f304fc1d390771b25347632f874b0d2619dc09f80671e6e3f6c1c190789a0f04fc1d38d1f1a4a187424c84af1a392c26301860516c6197c3a586e307920e4c304860b20ea41e4683861d17b62c241a48bd70aa616645ee4d07827e0e9c04a80930726019c68350798cbe1d2c37183a7011e024c1c980671e6e0e141cb839b1aea31b4025807e9a0f341c6be90151a7141de30e849ca0eb19743a4864d20b141ce1848158a0030f2430484c3072618143038d9f19de3f6c2599000a0e30ee404b4f6f84263dba837cb631fc13eb6304860b0c0608847d6506d9f36328c07f8d5ea0d718146ae8ed319b93c960878607026a3c9466e829705e13ece3028603072b01cc1ca4a818c0e3ecc54050698422025a80cc60519b63b4c6a4464198c607dc6994393a032181430183930c81419e304860b0c060f241d68f3720cb087c7d6506385ea28e2830c21520a5190680c845d1f361904653505ba0b603fc6cc505f9f8e32a282ec0552069416e7cd8cb6a08704fc0339042a06f01543019036a0b30154004805c872701cc1df8392a0af3e6c64d80ff1a3935366a680ff194141560b08f58a0a7181430483c3094a025c05580a70989413e033813f0c0a34447cd83c3209e3272828c3b90951413e25480b50502105c13f4fdb8cc21ce43448d3f00e21e9c69280550c06181c7ed820f02c607940cf802504fa0a040758cb6a0970f1c825904d843e3f62825c3c720663e6c82290499a6e03fc64e50478c0a0f1c2548417027e019c7cd90451a22410c64e50458c12182c301821b0afe40e42d150338c0a0f1c2548417094a04fc03386090c06089410a857f0b2e3e6c26280a7012e01c46978d11206632741d49043816a0a0413f50198c0a180c5b19018950f157454341f7841e07da7f8c073076a02ac04b4d678116359a67fc02f00f529ce6bb86090c0e130c67084b314e500a602a86030c0e01c43d381e51a2e00a40b0816f19fe0224019865d1eb21d2427b8ff08d2b194434a501988b611746be4ef9845e3be47a64d0780aa180c30381e502de406468350418dd60f5a3cfc4b30f3d40fe6a28d2f05a61834304860b0c0e02a404f8ce1061640f66308209201307ac80450398c1a182c301860700e207840f2809702de40e281dc585045d40e604f820ca06f160c81ac4f71eb140660448033203140ce69485971a6540c665b8d67016a0ab408b502f9946329c816c38320293f4e30e8fd28ccf199c044502b995e118465350299b3e118479b5027996e0ec4653502594ee3f64811cf57076234fa79bc6050c063cda810c6050c0635845b184611ab5407e7ab84611a71407630e82e4a037022480cc65d0e92193402e501783a23ee466950158a5a0e22809c6050c3a118445450118a5a403a7ecc6031fb10e0e1568015002e045c1c181d2a01f1174535500d83d234aa805c65d0111402617a82ad11b9401e0448f430cba1d2434e8fb71a5607a467d50059f1232fc0b38f589f2f181430183af1f2d400e04482f51e833d041175001855a29a27ffc6050c060ebc7fecb631ab53fee5b18d7c9ff30bd45614ff18c9a3fc27fbc6050c0e1874156845b14dd3fd62968a6a9eb33d640d04f4b8c0a180c1d88f4a9fe714b46954ff186a60d6c02e4fef89f235927f5c74d0e6e16ba7aac6050c0e3d5416a82db14dd274e302860713a62b0c16f8a309fd30ab41714fe78ca21a827f2c31306a13f6e69f877f1a1d3f6628585829fa714b46be4f8d8c0a180c7c64fb785ea08ba7d8c4b307b53ce61d98f389f173e2c0d14f558c0a181c50782d913793d2e5b18ce08d9b1ca43664f498c0a180c1d78b63194d3cf61d780889e3335041408ca09e2700640448f550c61339e33281cd0d331c2434c4cad842a160a64bcc9719a51dfe0b7877e992f0ab469f46df8e721b7a606c20f1a21300e05c8f7883ef01b4301860703ee078256ecfb501112b4632f8088951708542cc4a7f9a520ab46a04a7780e21e9a4d8c7b305f91dfe301860700e207d40f147578efe1d5a4a1ca1b05be301a498c069039924be3ca80888f4f180c30387a6923b1d4c477c74d0d811fc639486968f671bcc36a47a782e2085c0f2463b8e1218ea3d2cf3d02a91e5639486628eff1dfc64b810718311dfe07f80fd18391d5e6568ce701f630ea39fc5970afd1bfe2eb85fa8d7f3c4c35f46f38e821cfa348c66501111a1637f870d0ead18ce3a686f285ff03d413742b5849e09ba0e8c7a505fe07443bf8f4a84830bcc30186070569074660186030c0e330c12081d105e60ad65108fd9151507463d28c0304820bfc66081d1197e3e243198cbd02ce08b60e786850d210746304860d05fe300c6618241056a0c2c15181d119821e943018217043632f4669805911de08b44d88a250502324c07580b90fe231c2116c6050c060b7c170861d0f2a33341168ed319910ad630186070f4d09060e882ff1982300c66187a50b8a16ec301827d035232f414d8059053e0a7412081c90436334c15a8cb905ea2b7430e891c856b334c66086050c0623bc15a8add05c218746668ed319921ecc11648ef99a6330430286090c16180c3038a8b0c3a33347698cc90b3e1fce2c58a86856b) (ReplayFast.packedGroup 6 0xec45ef80ab012e1f942af87e0981b3ce41c986050c0e3f4c7b74bdf89fa35da3b6c3a7075a0ea48268f3681172f7c004821114ee0e4c30286030c0e303418182f1052e338c7ec808b1fb632a40558ff1012e01b43f0852d0eda33840928c609fb7336407d8c9c99c70edc654cce301f632a2606cbdf0012084453b83931e4a3f647f98fdb181a3fd27f9cd5d1ace02ac7f88ff3012d3036302860718193fd63028d3f1a5634cc30e80ab0fca025a792c3c3078a3c947fa81151ede40063028607055a18745374ff5878a0edc6c74f25876e34ca606c2ad14de1e7430e80970156363a5efc009042218145ef8c0d027e04f479283031f070e1c7c18ca29e9f13142524c0d981a3d3c0044c0d97be002410883930c0a180c606904d1fb6359c6b08b6320a63fce39f8d5a9fb7084453b83930c0a181c7b784a91f163f4e156879d20a53e2e21490489edf181430186071a72367c5b182ad1fea35f2606c06700aa0024044865f0e961b8c53b83930c0a180c7c58f6f18193e2e5ef904d00113dbe5ef8009042229dc1c9810f0c0a181c7b780a7012e1e743f2861d192d3dbe33187290e0e12140048a770726181430390010c3a29bc24c82ad0966336268ec39b0f852f7e0048f4f17be0f0c1c34bdf801229dc1e2839300ce015430286030112197c3a586e317be30366958d6716c641fc6ad4bdf801229dc1e2806700aa022433187290e0e0f241c986050c12182c30186071a3a282c5ef82ad14d629bc2aa859914d92f7e1e18d38941729dc30286070c3a29bc24c82ad095e34da320c117000a01721c3c13f02823582004c6071ede0022014cf8b011100263028603001200a46ae8387074e19fc8374387801200a41c38d6120d63e6c07d8ca2870f00240148d5d01560e4c03380550c0a180c0a086410cfe359c044865f0e9619dc3718b631ab61cfc04b820f1a5614b480a8387002a1204089473f8c0a180c0388ff30fc119fe30182150e7d19060048029022b0edc6ae402980120e4c30285c50b76180c014811520662d8c7cd829b204e416c4928281141e157c50541158c0a180c08a8f391b3e0ec47fd4115874e181430182150afe2d8c2cb8d87075e35da014c02920ae00a400483c30c0a12a420b848500b6410c82f8ed31f361d5a014c13f00120e4c03386050c0e19fc81b80291a3e3464692861d015629bc3f28097055a3032014c13f00ce0154004867f206e022433187290e0e0e4c30286030c0e2d8c08a8029055a29ac7e98a6e8053180c3028b63027e019c5ef86411eae083c0144bdf9b0e34e405590348c8304fc1c986050c3a41dc3f284990c82025c10783930c0a16ec3048d371e0a10dc5ef46418156029c3208ce3024a404a08ac13f00ce0154044865f0e961b8c3498677072618143038d8f1fb63cdc05582ad02ce0e0c1c2879d022a073403b81e7010631b281bc603042a15fc2cb823f1a3234cc0b390368cff04fc004839300ce015430286030c0e024c04a83c5011219743a486570cfe0edc6c38d8f0c3a29bc1568d330c821dfc0f281e1005e340c00e802502c2079c0c2807904d6033406b8c82a0db0ab4635c383022a12041c2400998d641b400450598e961b8a635c009072631ac1d683a920663cda635c13f00120f241c9806700aa1814304860318d612a425284172066022432f874b0cee1a4c371905b20ae2d8c7cd9043205e131482780a7206b01c41078096a06718143018607042a2d8c82990331a0f0ab43ce4c6b878600221e6d059070900261c9806700aa18143018009148a0f346b08d1502822d8c6ad90351ace022432e865f0e921d2c32686e31a0e0c3400b905906b631aa81ac603042a160c27b8d651a470db483e4a458c0a180c1d583a91ff50f3609f80090726019c02a86050c0e291404486630e521c1c1e68d1f1a4a187453787e509320ab42598d1119ae083c584c0a7012d0f36301860516c6019c09f80550112197c3a586e30726181c584836b206a0f341568a6f1a4636621e6c6630e521c1c32f874b0dc604fc1c98067079a3f6a81ac35b00ce04fc02a830d002e31ae81a83529613180c3028b630cbe1d2c371839300ce181c83a8b09055a29bc6358d23a02a41ea635ca6120012c26301860516c6198c39487070cbe1d2c371813f0726019c7ed90790c3a12642578d37041e00a411f838507a22f72530c0a720e5291609f839300ce015430286030c0e08542bf858316c6161427b823f161231ac68f8d231a220db4156808914de291432e834b0e922984375848b07b531ae09f839300ce015430286070112197c3a586e320fa0db46c08d3d070a0e6c1568c6b0f3a027404b507d80aa022432e87490c9a01740038f58961304fc03380551612347c691836d20fa022211fc6030c0e01c40f0823f012d41f632e87490dd60f6c7d884ab19ae029c0ad4b09802e04fc03380551eb100261c9806700aa18143018093012a0e9c5848d6102822d8c1e28d5b1ace022432e865f0e921d2c32b86e31a0e002483e8d2b20ff14b41cc8386a0fb180c30381f703c231740f3839b00f5341e80a83851a560e6c0fb8c5c96130e9c1c9806700aa18143018607027e0f14044865f0cc61d2c39486e30e0e2d8c5848d1d1a0e0f34156901514de41ee30e8d7c879b181483c861d09320f345a850799afa34e41c281f70736)) (q (ReplayFast.packedGroup 6 0x2f72493cd3f0726105c7c590771edd1f9600a8a0b00ce01541e880050112197c3a586930cee249c53687e51ab929b600a80090726019c3028607055a1e7408b8013016207340f381eb03d21f946418c631a063034026808f00f9249e53b8d330fcb0eec8264005802a282c1e8839300ce01543028603000a022432e865f0cc21d243a587390d3a19dc37186890fca249c6ae8d151ace2d8c6ad8faf202a13dc1878ed71ab1249e1c9801503923c9430286030c0e0ab453584fd14da249c6924a6d802a282c0338393055a045c05686070c0a29bc02a8f4d1f5e09f45ec80eb20611f9600a8a0b00ce015400280890cba1d2432687e51aba31ac4aec5c30b76143a3f2c00500120e4c304860b0fca349482b895d1a3d1f9600a8a0b00ce015400280890cba1d2434e83d100120e4c30286090c16180c65487e500e229b427b8bd517b22f6c2a9859b17b92f6630286030c0e15742ac8bd914d52f561e8806700aa022432e87490c9a2f5476b805d1aea0d946cc47e5800a0f4400a8009072618343028609044634fc792904f1ede18743f2809701520c2c7fc8cd899531814304860b0c0634cc2cf8d8f14da13dc7e1876c94db01c4044865d0e921a74301860700523d6413e81611eaa078c0f382288c83078c0f38f42800b0054505806700aa0014044865d0e92193453686411a2a059c82e8c6b9dae35647f68d648c83019c02a80890cbe1d2c3498677078a0f441c986050c0e0ab4537879d022e004c0e681e703d607a43208bdf80aa022433087390d1219743a4869d0c063d3482e82db1fa929b600a8a0b00ce015400280890cc21ce4344865d0e921a741e283d10726180c68c8d5d02ce3d3482e827d0af23d5481d4005802a282c1e283d1001241140028d3d06de34da505c13f026a41ac1c3464198a63efc67843d180120f4411e8f7b07a300540048d490726019c02a8d41027e19046ab80890cbe1d2c33b86930dc60e0c1e88a77205a34a21e8c3b71a82355c1c986090c160f446a7895d8c3a166c302860317b6170c2dd8bdd0aa61c962878bd68c8300540048d490776350409f839300ce0154044865f0e9619dc34986e3070641146948a7f18d5005600483930c0a17142dd86030c0e0f2400a83a7075a0ea45228f3720ce3eb45b18f9b1ab6345c825829b194e0f36156828113790e0e30286031f4100560048015047a0f2400486090c1600542cf83930c0a181c1e68a0b0c8229dc5ef83830b160f4c5368f6f055a3e2c2544383802a190453b806700aa0e4c1e480090c12182c2cf83cd17be04fc044865f0e961b8c34986770cba1d24326810f0c0a181c1c14641941618143928015079a0f2400486090c16167c1c9806700aa180c30386411ace34545ef858b195201c427b8f431eb2079c4ae4641802a019c02a80890cba1d2434e83cd07920024304860b0b3e0e4c30286070c82162c5ee8a6d17b30b6411746418c8201c400a806700aa022432e87490c9a0f346928bd500ba0dac6cc4bd5805a001c0178bd518da079c0424641802a019c02a80890cbe1d2c37186930cee180c3028393079a2d8c50586410952415c82d904f0852105c821902e94170f341e480090c12182c00a859f07262f6453b8bdf027e282a5efc6050c06359c695858b16c62f7a505c06700aa022433187290e0e197c3a586e30d2619dc32e87490c9a29dc1e480090c12182c00a859f0726043c302860707863dbc505838297b30f0c1c386030c0a0e4c00a83c900121824305859f079a2d8c04a809300ce01543038ce31ace356c2c58bd91e8614b40f381e11a55338e1c9801507920024304860b0b3e0f0c04a80930c06181c32081e503c205840f38bd51a4a0f4c68f4bd580ce015404486610e721a241c98f45033e09f47aa464180ce0154044865f0e961b8c34986770cba1d2432683c90012182430580150b3e0e4c08786050c0e3dbc1e983839e6e34fc64b83830c8229b41e7838487a718142c5861d17b90f361e480090c12182c00a859f072618143018d411aae2f545b18d451ea60f446a7861d19c60f321e8c605095210a46a643cd827e019c02a80890cca1c2439586630e521c1c32f874b0dc619743a4864d0726187424c856707a60f441e64f53801201c43d38d13027e0e4c03380550c0a180c3038095078607946a781610c3a3d64671cbdb0aa62f7200ac3c9002a00241e28fac802b0f240048015078a303200ac605078a0054392c13f027a3e0a00ac3c919c60f14004806700aa180c00a8d15208a34ac0b3905d0b0615e4048808d0b0a3d0c0f381eb03d231747a98cfa802b0f2400486090c16168c03380550112197c3a586e30cee19743a4864d078a0e4c30286030c0e15e47e982ad0c82045c536801500260f3c82e83850e493f4e1e48ce3078a180c2bf821b000a0db469e4ce38012019c304860b0c06350409f83c5208a41346948d1302ce41742d185789953162c3b64c0d8c12182c3019064800b019c02a80890cc21ce4344865f0e9619dc32e87490d3a19341c986031a2234ac83e805d09ee00140038579022e067c2c282d5045d2f7e6ad852d17b119061c9806700aa19025eac6050c06181c53f8d5714d629bc3f0c55514d91db6302860317ba2f642ae8bd48117168c2bd400987261814301800914ee084404583a70eda40947ec8c0d1ace) (ReplayFast.packedGroup 6 0xedc3e28d5b1afa360c156861d14e51f1630484c30f8a358422e8f6e8f8b181430184611e4a1e7c66e8d67096614b45e5479f8c0a181c156900114d212cc677475b800a18143018607185a30cc62182ad0a5a29ac7cd8eda8dc7190400282150eb6029c1e280971f36071460d80050c0a181c76d8d07185919de37186930cee1184002906d18591d6e33f8215000a18243ad81d1198e306c6648cb901460f1404b8f9b0f9a130c666837f09661f123adc67f042a19047c48603078a160c7cd84f70eb6347c6be8d8700b2059c1d48f588eb719fc3048f9b0986085400286070eb63b6c810846101460ab46bb8ce10f3e025a3adc67f0c123e6c2618215000a18143ad82ad185a357466e80a309661f7404b475b8cfe085400286050c0e1e745348097014630ec2578c36893b198c3948707093a3e6c69c449d9a5e34fc1d88cbf1a5618742308499093a10e469b4641800a071461242e1814608c47b14121838a306a002c0051f0a048200ac3c7181900167e48f5105c2048400280550c06181c65e8cc1002a01c43ad821903ca079c17682f102c23dd200ac0050242180c3038927197e088417682f105e609f400a858512990b867b88121800a3f5c301860516c60b844e982e102423d440028cd3124e33046638cbd00d60ec43208bdf82860e0c522cf9b19251906038800503a2015430186070112197433086630e921ce4394864d0d121c1c5228c93050200a40cf855302c21902522c0051f36333430e8a45017231c40828cca948b00147cd8ccd00aa03ac076827d082e067c24d8ccb000e113c02e49d394ee3d4449347a78f4e32da4a4cd451a5214b46ab42e1878a41341e281211ea20b821c9c3e10b450b860028605198e32f417084a90852324c07f8cca85c300148228cbf02ce07440358cc100aa18143018607070633347cb905d17be15e42c28f43039611645374121800a0744302860305c204846b383930a5a3ff21c9c1210726083c69541218c0a180c5b182e102423d443018607124e01c410781e10472025a493c005202d04860028927012a024c17086050c06181c09083b71991249e00283c307060b8404a80930c0a180c303892702433d1c0908025017607945b1800503a225244e9852d194e03dc63f49d3996e03dc648494980b63002493c3a7012a024c00281d100aa1814301860719a62d8c7dc8cc70efe07dc0f0806b1976312c0f3808900660e6c7da807a8f4f14b464e42e1800a3f5c33f8005124e0f141708215000a1f343d3894920a629123d3c603042a1e9c2bf49498c0608541e2857f0b0613dc170800500aa17142dd9053047e08d41c187e105363d1c8028cbc8f9b1814037806d00e6312c68e8cc68f4f091483442e1800a3f5c33f8005124e0f148268603042a0f142c184f70f4e072400281d100aa18143038b63129201bc65e8cc707520dfc3cd87cd05c240124a4c6030c0a0f145b182150afe160c27b87a700d2001402a9061012e0e0c52280a7011219743a486eb1292345c6918d809293161400281d106fe0f641eb836d1b3a12cc67649279ea233223d3c67f000a1e9c53b8f51197d19fe1dd867e8727001430286030c0e330c695806f07251e9e10a80050c060f142c1857f09ee08fc7ab8d33197e344469e806b075201bc1b69053070641f21c9cfa902410e0e0a18147195e3d1c666423d84423e72004c3c5012d00160048005047a3dec002401580aa3be2002c00500120e4c30686050c12180c30387a7002a3ce43f2892707060ab45358a6f0abe367c769830b19de1d5e17a8a308707001400a86050c0641ba00ac005074e413400a8005074e016c30283831ffe35842548ed308521d5a1c1c01500120e4c30686050b8a16ec30489d3070513f63f0848d9f360a6a1c1c48d0c0e18141c987a7055a00541c18d1f09fa26f41408caf01d602e46c98105191113f615686070726181414f8a3105ea33a40548158891b00141d3801509fa1e9c1568607072618145378005091a29a41d78f8d090a0724004903f190626f43f0828105463d24421894901d6033405c8c7e9907182414f8c6b82b21302505c1eb11c500563d38005074e005400483930c0a17142dd86030c0e357460682ad1a322d8c6bb83af20be3f1c140829b13790e0e00283a7209a00246a080151a9200141c9860d0c0a17142dd860907060ebc6a789d39da63e6c185829b0fc33d544e947a7800a00241c9860d0c0a17142dd86090c061f8479c87e5124e282c1d8902300e21e9c5ea8ed306163d2c5b18f9b0536356c5ecc2f513a52f5630286031ff5282e3028d9f1da633bc0838d98924f001400a86050c06363c1d88b631aed1f967d18d568fc3001400483d11a563d5c1be83af209634e21e8c3a72089005e10d9038800b0024002823d1ef600161e8801500120e4c03380550c0a180c505800514ee022432f874b0cee1a4c37187e5124e1f846ae8d6716c6356c39f852d202a005c0e781e703d6317404f80828fc33c9450580670c0a181c156879d022e1f8400980b1016a07340f381eb03d213f45ea902f20023e6c7b74bd5992231b4687804d1f751f86303860514de180c53586090c16167c3f08d8e924f1f9400a8a0b00ce01541e88009000a29dc04486630e521c1c1c986050c12182c69f8d2b1e4a249c2548f6f0c3a166c69e8a6d8b12)))) (q (q (q (ReplayFast.packedGroup 6 0x182c3038c291a9e11843ce81c3040a33e447181ed1ebe316a33ec6051da604fc6888d3900b20ebc2308005184a18147698d390152019c04486630e521c1c0ad84ab092e34dc20b8419193a03b40138ecc8483028c30686050c12180c303830b048234446898cd709fb0ab43d342418c121834051830b00920eec30280590eae1294255879f013e19f415687b90f8a13f43c785c50b76180c303838104811e3e0b382ad00b204fc033878e8f8b001430286030c0e30743d3c2f514721e9c51847b9814601243ab86090c1a0c2c1dd8605094a12ac3cf809f00da00143058c290f5b00fc7cc424194723e6c14d82408cfb18141dd84a509561824306830b0c06181c6948cd905ea13f433e87ac89fb17142dd84fc8cfb04fc03385c50b7604440aa867d0e52198c0448381091a28823cfc059027e019c306860b0c06181c104879b055a059c3cf877f0f7231340f588e5039a0e047b047b9855a1dfc301860705ea1eb651c87a786fe28aa3cfc2ad000a181c6148cdb18b604943fd81ed038633e23cdc13f00ce18143018d2918ae336409282f502aa217c42b867d070224ba3ccc66301111d5e304860d01460c2c03e823f007e02943bd423f8c1a182c3038209047e0ab43ab877f08c233a48048c668eff18143038a3111c60bd40f58c4c8eaf18143038cdb18b6353c0928461108508fe3028d2918ae336469c812505ea118442b407d800a18143038c251852307476d82ad0ead0126051860d0c16012403e8d11055a08fc3bf80818f3602023bfcd131a223464306860b0c0e0824629839b03d6238211fc07d1a220ab40518d130c1a181430486070616335c17a8a3108c208fc68f407d8146012403e87970efe1e62040c03f00da0284040479b838608123ccc3c70c0a12a420b84a509561214306860b0c06181c1048799055a1e6c6a48c6303d62394471837f11c11e6e1d4879b20863cfc624479b87520ab40508059027e019c303839b0112238432e81eb03da1d2467c86eb00860f541ad80628f3334cc1d490468f2f1dfc39f478f8112197c3a58693039a1e2e0f38f628eff00fc03680a11f491cfe30686050c16181c104873f055a1e243bf8d491b0e07ac23088e28f13183430582090c0a181c62d8c6708c21b8c471477f8c0a181c1cd88e1149607ac2308d4e8e7f183430582090c0a34a462b8d391a6611841cd88ff0dc7070c3ef407d8146012430686050c120c2c03e823f0c83016409f8067022a0ab40b386410cbe1d2c34981cd0cdf079c7be464182423cf46c341218752022208ac609098618146948cd91a7234cc17a846109662aea03ec6090c1a028c1858605047e183430582090c0a182430384c300fa0ab409084611086292c5348a3111c601dc0a88c4c80fb18242618d2918ae336469c8d3307360bd42598a9c809304fc0338005184630dc6128c2900b20ea415681670112197c3a58693039a079c0f581e9182630840368049022a026c03e4115855a18143048115047f0f1c7a741f7800a18146118c1918863b6c61e82810c81070623090010f3d04863038c6719d2361c092839b107d045630484c3000a18143038edb187a30dc60e84b314d1028e05180050241028e11f81c100e2083c00286090c1607dc6168d670146025c829867f12ba408408a85991aca161c3b641f780ce08fc30381c10c0601c410781e103ce07dc3bf813f0cfe0714002866f186519fe05587788cdf001462183b118460164337423f83820f14301820f047e15fa337c005186e3084609803707360c2656e807a838307041848bdf19850c2609f813d070e0b867cd8ca2838300141708309202e070433f85c50b760a6c30286030c0e0ab43718d17194e360c02c8167016a0a044e589c50c3a15746be81a5078612a434684170e1219bc07346e3855a17142dd829b0c0a180c30386e308ba29ac3d3852d05023492371c2ad0c0a180c30389bd138a0e0423087a70a5a34946cf83c30952105c821467f838a30b2336c82705b620f20e0c309202e17142dd82e1053600143028c251a56344464e8d3f00b202d4140867f078612a420b80e70cda1ca434581c119ea058c0cf467f8c0a34e480f86418c3a283a184c5c50b760b8414d8005042a19fc18481d11986331c60d8cbd192633240518281078a025c32087cc861319fc10a85c50b760b8414d86050c12180c37183c50b061cfc82984a5095201b41a584c502920c246ad906b1aca31746af839b06d21ee2184c607055a1e243d682db06121e6239fc67f042a17142dd829b0c0a0f34051809700da1cfc6ad90211aba347462e473f8c0a180c30382ad0f121e743d4879b20560dfc1408d16879b17142dd829b000a18143038c23183230b476d83cc8dc708542e285bb053600143028603184a34ac6978d11193a028c14083c5012e1e5c3c7864186fe1e2a170c6410dc6405c3ad894d0c821b8c80b87c51f361d6c05186050c06274c6ad8cdd2042359c39f852d012e0b84452812518b929ce6b08cdd0c0a182430184c31aba12cc5e549d39f36405c4e98a731fee2f52539c2ad0c0a180c303901093a70ab47cd80a30c0a181c67790290f3a025c1708843024a31b23cfcd9f0c121e7a4a6c3091dd9249e01383408fbb08cc04b479f89861e7c6c747c58dc61904304875b0f8a0f0c1db84bd1dc91f1632086e31f36) (ReplayFast.packedGroup 6 0x28c024807d0c0a045476986090c16167c040823f039a07ec77686051da600142e285bb0c0e30dc2c58f9b0536306414089c705b2289a0fdc5c30b76143c49a8ad283ef0d6c1ed40818c12182c3028ed30b3e04fc03385c30b760bcc04083b1039a07dc287893507a2346411786a50e1219940fd812087a3170c2d981c30c1613bc153829f07a230445fe8c07144e144c1408f9b19650f46301860707a20b7c5438a8087a3286c2ae873083ef00146118c3700b20786044858b1e810736304860b0c0a3b4c2cf81490b8616ec80c850f1aa6161c22e876c82ab00143018607184a30dc156852d0fe5020617986051da600146218d571b1e02840e183a9039a02043c58c6c822b012405181151b0635f430e8d831a8a345c2e185bb0c12182c0f04115822a01f402480a3047e05540fb8d1f0b8616ec304860b0b36143c6ce858909f22b4c54082d9180d07de2e185bb0c12182c0fb43cd800a309476d9001187908fe0028eed1885045602480a30b8616ec304860b022a345c6a28d831afa18740f0c59b0a1e36042c484f9180d045630480a300fa01242e185bb0c1604540f0823f1a3e07de2cd850f03ed08fe0f081550b8616ec304860b053e166c28781f71b3a162427c8943150108260f78f4483ef181430184610c3a1db45ed855317ad07860aa82f3027e019c00285b30c0a170c2dd86090c16310c6928d9f0386016479c8461039a31b401f829f0b36143c2778da303ee0a040f08cb683ef28245068511140d07860028c430142018c03886030c0e03ac01281e303ce1a8c1bb8d8e839b343c0f7808082ab355c6a784610c3a355c68986050b8616ec7cf8724822b028c03e800502aa04546118d110f2e1b243b941158146012403e8155039a0ec411185c50b760454036809b03c20a6c0fb87790f2d078603e83b1022a026c03680490146088c04b81e10eb61b243cb41e1800a30941db8796822b0164051807d02aa012409f8067022a1dcc24e8088839b001430686050c16181c6218d3f192e367c0e18461040a343c0e0c1e911c505560028c291a521e3c3cb40819a4a01647a2407d8c121834051830b009204fc002807d1866345c6a28d8319c2016417a808100e205546be81e119c2019c302860318c20704092809510c6217c252855f09561e920aacce11b0604fc03386050c0e3ce430e8089158628fc32e81110e9219ec0aa84b11af502066a28ce105ea00146198d830c121834185860b0c06181c1118d2f04820ab40368099147228fc33b80970aaa0ee42cf8a3a80fb182430680a30616012403e81cd010217142dd8f9b053611743f041fb80ae3e6c64d41e1813200fc03f40818c121834051830b009218140f0820905ea07ec69289251a3e11843d7808084131824302860b19de33a4230861d0b3629b467641fb8c12183418586050c060bd40fd845d157e2b0c2aa8f8f158107ee02c813f00ce367c79c846101122f64330827d0e721a240e1819f02c6343a0f0c0050c0a310c60e8edb187a0bd430e8ac2839b1824306830b027e18146898cdb0fca355c02c80811a9e07341e184a9082e07847cd8ca11e3202d448c80e683c301c4301860702c2058c0f181fb19f1068602c81a0839b18140e080950952105c8218f9b19410706038860d0c16180c3038f6d03c1020609f80670c0a118430e8ac302a6126404487950e0d01f6304860d01460c2c0248223039a01f404081c100da02641e180968383028c02486090c1a0c2c0e681c1055a182c104845d0efd07063028d1119b2315c02c82f5024a1e6c23788568103001430186071886309460e852d055a418a03ec0a300921824306830b01021d5c11f807d0c82070468f41cd8c0a180c303894914fe403a024c0a30c1a182c3018607009201c410d81e103ca05bc10681cd013600220e6c0490c0e086c301807103c2079c051813f00ce073468b8d4519c2016417a83d11e89073605180490c16183430180710436181c0f081e502de08340f3813f00ce00141e881cd078e025c04c83cd18510736304860d061604fc03381cd079a026400443cd800a308c60e805905ea3d120e6c0050c0a18243038c2919b6353c04c8461012e0eec2618d4909662aec53482d9179d045605181150ee60f343c7873e822b183430582090b8a16ec14d80050c0a30946948d111a72327423082810dc62352040c6090c1a028c185875702290126051813f00ce0014306860b009230cc68b8d2f00b2059c156867d010207321e5c3ab011107366978d45000a30cc30686050c16181c1048c6103d6238c0e688e70d261d2c32f8089092635f47698d7711c20f2c1d188df06ea35aa33ecd2f055a00146198d450c1a1814304830b19c20bd41208099007e19dc1e384a50ef6131233bc6050c0e28c451f86091afa12242608a32848334bc6a2860d0c16181c81e404981461834302860b0092090476980a90cfa1e3c3b9806d0f5a19da364c03f01521dea33bc0a90c0a3b4c09f8067000a308c1e68edb187a01640b383af0cee1d2c34386c90f122f4c3f0478980da0ab409f806705e63fa413e80eb003602b408b86790e521a5c7d581cc8ee70ab4051813f00ce1834302860b0c06181c104879d0f1207ac471877311ca11841c08d1f0112059c673479d800a18143038edb1416304a3c7c2ad0152181476980050c1a)) (q (ReplayFast.packedGroup 6 0xbe218cc319062e173233ec2850cf71ad4354467984f219de02680dc80ff011c03f467584560f3c02e404980b20122184c0650611199602c8f588053016401446638bba3f3a08ac059022919861d58fb08cbf0ecc83b465d8c0e3bf2320c06519fd017602a805c833f01640cf407b80ca01ea0e7c069039d044e0338112822f019c08b407980ca01e20d2c0590349068e02c81a281cf015c073438580d60e120e9c06903a50e26035838883f7173c0fd463f8e821bf231dc7410d7118d63a686e88c631d3434d448d8e721232304c7390e31180639c86828b8b1d2480545b38e921c8a2d7c6db0db1150e36d86c68a831b6c359453f8db619d229ec70d0de914be399872089fb1ccc38b44f58e661c4a24cc751093113ce367872c89e31b3c38e44ef8d9e1c2a276c6cf0de11376384872a89671c2438d44b18e521c1a236c74b08d912963a586dc893b1d2c34044998e6a16ba241c7030905006631f8018891b18d400c446d8c620062235c0591e990fce03883f288d301c478041f980e207e21c7c073071d0216036808488cf1744277427b8ba609ea1c8c07307211176301853e83cb01c40f241dd80e207720efc07103bd0f660388eca83c701c40f142bf8c0e0afa1e9c60508d10f463018540879b181423543cb8c0a11b21c3c60508cd020e03680828707174427643818ba213d2172c5d109e10b862e884f2858b180c2a142c18c0614f215ec60705890abe30382c084b3181c15e411d80de047208dc06f023509062f58f1c847f0c6c777420989ba00aa0fdc5ed0c01074617a8228839b3e4c34941c1807e02647bb407f80da026c03f41bb8fe219e2090c0a907d9045609f82ad1e9a0b94051c6890e721b2a044c6cf0dcd01267a681cb1efd005e03281ef006e01e200ac0190c761a32002cf51000a005c00a81bd1835005600b80050112005c0de8115055a028c024801714ee048400a81b5000a30a430686050c16181c61082050381055614980ea802b001476d8ee3002904860028c2918661814304860b18860f34769859f02a9045600b8a77000a06f461240a38372005a024c049002e0014044c1bd18590126304860d00920c2c00b8a77000a182c3018607011230cc6a28ce11a5e090417a82ad147e28e433b80a31b0615542cd8a3a814700fc53b860d0c160f1c60680a3036e0812044c60d002e0124304830b037a0222051c0a51f0d022653b80050c0a180c3038c25185213f460e4049802e00140518017000a02240248017037629dc00286050c06181c6218c250a5a0ab480740498092005a051c1bb185902260dd8c3280fb3d840e94049878a413200bc0a3002e331c03e8049197a02240028eed183502263028cc11da633241d480051836028402c806b19860bcc0e18cbb0112050c5224089800a306c7a2820903ce3d8c625404980fa005c663806b0146330c666804919a618740448cd31982001460d85b30b86182430581c3011632ec2cd8cd109de33142c484e517f90226669861d198e33040e886090c16167c66483d30b160dfc5b540499986012465e8cc1077633347cb8383000a306c0e18cbb022a058c02c86031eb23d0c27b81e90112160a08ac5850229012665e8005183633240248eec8113086c65f404999860e0c6608059199a0f2c32e87490d3a0bcc024822e80fb005c65e8059198e01ac0518cc31982074430686090c06181c1858cb902720bd403e8121202e334c03883b1011219743a4869d1e8a3edc0f3855320aa078a090ccc3197a07442e285bb02420e042468bd8824304e403581210b0a012408a8cc8824304e402c900280fb028c00b8cc30c1218341858cbd198232e4663806b027201646668f97011219743a486eb0d3a0bd403e8fb70b0a0454669858919a1045602c8603077615fc2bc821b09ee401203ecccd1972331c0e886050c12332426184b315760dfc1ec80498b1a334200bc0a300ce01246ad8d15002e01f46b38fe1022a07340028c2d038633ec0b180591fde3d6208ac11500fb052468a8d41000a30b403e906b0242070c67d4121878e019c09081cd827a0b82090c1630752016430181211eb2197427b87490af2160c34e858504364034115407d9a2a019c1c38d61075e11840028c2d014216cc2e1860b0c06181c0e1807d0116356427981cd00e2086c0f28377003a018a0e6ccfb1a821834302860b1a5608140f4891509ca3592045c0451da101f60028c2d038633ec0b180590c12182c3018d5d1eb213dc03e821b011501f66a08cfb1a5607a47a1858d1ac9005e02480a31ab6005c22e807c822b3584230807d9ace35042e185bb0c12182c2cd850f1aca16243b6401799ba345403e80168103086c2c1407d9abe3e6c07e8ca2802f337409a80671ac20ebc03e83bb002e001461683bb1a82016404486610e721a2469580810386401a040c0590c0616142bc84f71f5d01f666e813500ce01646b083af0112198c39487070cc21ce4344865d0e921c0423085510c12183418586050c0e35742618a7309662aec5348bcf092e178431087530e9a1b0439b807d05623ad412c819e80fb14bc15785af024e0e641fb84828093019c05180050c0a04fc024807d022a3b4c0408c331a2e35146c18d7700b20eb42c580890cba1d2434e8eed1a163512040c0a3009201f408a8081000a07347768c22839b) (ReplayFast.packedGroup 6 0x1ee2a48cba806f00dc03d4c21828230824a1c513128533661098b08872718a41c9465f828e197a1c2c3a90709335e16d8f1699a7027c7bb4cc984b633223a0c5470e8107e610c81f887b3085c1ec4cd1838a1672666c3c71997086c04b41f3830207ca664c2c904b1331e268854708cd331612d82c9057d32a604f808283a307a40e84bf18782086c29d857c90f311c443c4a758a3a145c53a487988fe11f443c4129825239420bccca902f2393a2f2c5e50bb617846044b1d8a3e14642918bf09623144428f851d163924d658b89351621330e02080b901b133061d68308997f173418c84db89b600aa65ec3130d8d0e161878397070915ee17882ef058e3bda1f9c17107e515e62bc80950af532ee0eb8204997312743434439886a10e421f8b9282b7056c5e9815897bf17642648bdf0bf532de1e9839499673c7c30f42b788ca04720fcc2b703f132be4988699140d32a609781231bf1329e1d7866480f707bc03d4ca38c661052650c163033d32760e58eb49937156427f4c978ab20b6c4ae4c938bb617f2648c62d0c360c142604c898e9e1bfa641c49d0d3d31fe7e68f0882d705ac0b4849898e3133c2334c6d8c562f6a633cf2104e1318e07d8e1698c3175c30f4c5d82c6199262dc2d91e55315e790826c98a713242734c518d5a0ad2626c54b0705312e19984a50c9d31267f3822a98870b4c14d40e7834a245c0734c3d85b63c5c17b8c3b8b5e1d6261bcf2104dd30ce16582be985b058c0d043d587aa1a4e34986ec813300fc04c80628dbf0ea41cb838506621b7c3724c29878a0d4a162c4d705893096047808d0b05308e18a838e9843118408b4c1d828e407260dc13d016a039a2d0c057028a1a422cec59d0c22168260cc1670cc928e651c856298271cdc2ff4c0d878214dc19083909803300406680d3111d300640e80cf13092f7e39e871109cd2f6e30382c70c352f662ec85f897ab17cc2e64bd38c5a3bd25e7c32d1797132c2734b6b8be610ba5a7c3ff0efe0e1a58dc32b0a42139a58ac5d70bf12b7626783828ef7119c1c180510ef52b4e2a984cd0a612b0619a83370055249e00d8926957f0b6c17c408580960212371c07300e21b8a3b9c2250b211c563b987148c7318e402e47878f0e03543b847bf80e601bc1e647638ec62afc24087be957f11fc3b14abb9d7a18823b1c76908fa1d8a543c5510c412a062b5859a94ff112c0698f2694e71d1c2fe4a6d890211d43e14a6b89d229a627a86ae948b0ec42b38a3989ba1a42519c2df1d8528c60f681e91c0d28866fe81eb1cd11e1626584e88ebb1d7406780cd0f091d763ae80d30ed1286e2f486728def150437b46c58c8a163a297c52f0d89282e2ee8a0a825338ac0948e0c941f0acc47786b6941b3c0c3aa4a0994120a1a505c2870bfa2826324874682f304a46fd417782ee05e42e64a0780d21a421f7c0ab07dd274e06f8394939701ac1d785c4893712bc24d49bd8576046a4aec5df0c4125361e2835683eb083c0fa816f82de07724a4c2f90da61b5479086f31d6d010e02180629287148428e8b1a926b145c28d851316291d3e3a7873a925f3b1c2fd4925812a0bba48cc345005513ae26584ea922b0e6c1cb8de291cb11f45a748e38b22237e322874291ab1cdc75c48a589921334509485f9bd203fc6e947fb871e0b12145c0a90136379a141c2830b520a2a3f9c58b0fe314b434447e58a5a15923f0c0710432025a057c0af016a37523efc08d05dd1f5e028802a8f9b17b43e4c6271e091f162f885cc8f73023c046857e839b08a40e689308f5f05940f481ce8f5b3e5411547a7818203ca3bfc3bd0efd1e9615d84688f3f14cc16981c904b11e7612386d48f370b7c7964797899213a206fc3ff07a5036e06f801b01b51e562aa86208f1f0864177478b8a8a186a3c4c09f07dd1dfe18d83528687152c2d143398672007c1a1477b862a0cea3bccf050b7a119a3b9c54104d91db60a484c08eb7096c77b47578c56090c2cd47518c5a12f237ec0a70df91d3631483e109891d2e12682db050d1d262e384670706014418b833a8587075c161474189a20b0239cc73904dd1cfe26a84d300551ce62d485fc8e6f1ecc17c47358f9211f43eb473383ae1172398c1d704b11cb60b781de8e4701ac03487228e571bcc2fe472987721c961f380968e47132c29a472180d60ec42e2471d813e1c6e0258f768e3300d41b3805c8e2f135c16047138182046a386c3ff093e0e1a365c31308521b2a367c5470d9d031e08d811f018e0e1a344c1e902ca1a2226fc03300b9082626f82088a13009c05e80bf06b2141628285090b991c2e1098248863b0c7c18e85cc8e13029c0ac407d80d20ab403e46398c720682383c2130cfd1c0e18c833a8e030edc1a946fd9dd612f237ac27d01d51bc61e183588dd313441c142e982ce01a402c8f670d2231e434c82e88dcf3d7423546e389ae0f422b6c56d012d1b76028833a8db713e42c485628db3088477446cf89a20f42365c3c306a11b2612782b08d8f0edc1a846c1879612a235cc08d05d91ace189833a8d4b13e42c48efb03411a8e2e29040833300940cc469b86260d62174c19f03a609f415582e88d27194402e468d878a3b52103c2210011080e103861904051a2662881ce867f0c4c19f422d80d207a40b2822c8d071a5402e46818b5e))) (q (q (ReplayFast.packedGroup 6 0x3fbe2ec8bc29f0717ec37f8f8299cf339c6304fe99fde11247f44fef954a10f45474ab7956e2ac27eac44b1fa93fb624284bc96df112c5b74fe9886a2a427f3c14909893d060c08f409fab10fc5524b6f887e2dba582cfd5089210d45824bc7975e10d45e34ab7886a2ada7eec51d1fb93f862aa8fdd85b63b0a7edc44b087e240a581cfdb088e10cc5814fdb95f210ec5bb4fd9951e10ec5524fd78bde143a7eacb7b087a2bf2489c90b086a244a4b3c96708e625827e9c4cb16353f3e2eb85db1791289e2eb85dd144d3f26289851d13513f1e2658530980b145460243f98bc20fe258fc181163d3f0e16d82f69df719941414aeb865e2baa4c4c47d131125c64b88efa9f7f24cc0c089b29e0711cc5944b5196a23c0a7ddc5e10d0a187a7dccc3b0c412e1e16d86811a251f262f587c896ff023c25448e591ca11c45bf48e591ca2e1a575c32d15d5192e242864a9ea710dc5b94d8b88f2278a4a8c52112a136067a984e889b717bc2e684d989b2136a621c1811b010fe637c8ebd07f2124420e862301c2310a342c685083933a628e8ce71ebd1cae2eb8ce88e2b362c395875489d71c542754fb58312064c0154fb188f22ce232ec65d04f53ebe2c58f429f5b10cc6974d819b0210342078d9896a709141f2859c957711f45a9472f95761cba7d5c7990962125a0ccc24d01a609ba026c04d03312ed6244848b17691b5e26585328b27089c2c986d705ed1e763ce826e9f533c843384fa593ee03945b94ec19d8217f2227c44f15f91b5e32286d69f4706541724fa18aaa3d627cfcac107051e3e77b878f057d164611385909f370cdc1724f99841e09621dfc3bf07213e5e23c8b2897b33d5c46f8bd89f2b05ec7c9c4cf05c93e3e2a58c709f1b152c1c04b47808a071a596cb4716591f162e884cf0f893e2e572847915e53e262428eee9f0f178c3104b0d888a11245864f85972a113457f4f838bb226b27bfc5d70bba176450f4f7b877e3d8a7bac4cd0aa614ca157c06f00e20aba7b8c43f08a62c027b7c20f03bd3db60cb82e49ec70c541c84f618bae3c9a7afc55518c13cb679683908f3f13342ae879f12b91b162f881ad099e143a1e7c743079e148c3624f5d892231827acc8e30dfd3d5e2ac85170b1d3d5628783c506a12fd61908382963f175c7aa4b13963e14742918b12963f2fd42908b1e9eab1bfc62bcec90e7a16ac62b4f538b521c527a8c0cd029a33fa7a7cef7057e08640ef4f4d849a3c9a763cec70bf13d2e027833c9e9313540c584669e8f152c56e4f458bde17326cccd9909d53d06535827096b32d64442847911612d66240847b16b13cfe16d8eb91a3a1cec2568ebd1e2d3cf623c847b10f93ce679c8a9d0902216279cc47908f6214265fc5f1197d3cde79b8b5b090222ca79bc4791e5f11ec443497592ea25ce4b98481103525d623c847b102520764ba848110393cb62a58d0a9acb152c6b24f2588e621d2321c6430bf53c8e2398a989e3f0bbc12c4f198aa208942cf4b83970611cc5984f03971211cc59c4b8197023c062398b2e9dfb098415e492f925e2f2a5bfc473166d2cb65bf847308de2cb25bfcb2b08f22dfa77dc98108e625ba77cc47f10b53bd6238847d169125c6238897096a311c423e8b509ddf15742ef861e92e311f44b84b4788e211f423b8b469dd3077c12c4ee598023c22771c48111f53b6e4b7848110293b5623e88849da311f44404ecb88fe1ffa75bc47d08fe204a734c47d12793946245861e9c0f11f44ba4d498c2235226fec47d12ed37e623e897c9b4711dc4174d9f899217647ee4d9d848a168a27fc4cd0aba13fa6ccca6904e12a2e54585a2995b32b42d14d938bda3c726c7c4cb049a178c6b386af0d5213d424c840909d5361e0c08d2f9a5e3ae26c1c477158936062fe873d0e223c84275841304e135f623b881a8fbb09143ee4bcf8a422f3a6bdc481165d35de23e887c9a73176469c4d75844a16726b5c1811acf09341364d658c4a16626b0c43308862eda6afc4cd0aba14c26aec1b90b35356e1f085989ab305246784d579aae356443a84791119356623d84811659355e23e847708fe21ea6a9c89709022cda6a7ca990902214a6a6cb330902224a6a4c3e1097935161da84bc99ff0b6c67f4d418d6a0a1269fc40702320f4a69ec3b5072134e628985fa9a6f0cbc5ef443197c610c45df4d3386360ef41c846818d021d624f9c9f305b62e22697c24d1e5d34ae15a826f049a2702633cc670bf934a60a7885a9a4b147428f8b209a471b0c395c5d70e55347e16a88d49a3b0b6c46a4d19804e007c06e4d17880200aa4d8c9b10bf9345631484bc9a27178c16d86209a2318b425e83c90b1d1b2616c86ff1e0e1b22687c2b51e461bfa685c321062a0e0a673cce70ea92c2e221844716152f6628b8bd89a0f148c2fc4d038182047267fc6ad1e112e865d48559174133ee2aa855d1745319e633873c99f300ac1348cf588061732678c629098533be1968e9499db154c5d34ce98e9e17f2673c6f30dfd338e46380d5175d33862ac895c90e306441c0486f90e214744374cdd8bae3b2266dc19108cd326e10d859a95bf05c410b81e482a3054456f479b8bc61e6a03ec13f00f92f7e2898bde9463177c64d46df861e1b7a510ca31144101960328f6699770ee4253449b8756126a284c3c50a11) (ReplayFast.packedGroup 6 0x183c30a84bd151613142d184a316111e1e3e8908b025e114c3ae90970ba20ce4225810315ea337c2898af70b6a16c430786152112412c2cd412fa12e174430785cf0c2a1e1c850836906de0d8c6b4844f07be0f9c19c8c2f00c6026400f8701025e42244428096825f04bc62f4d698ba235b461a833f808a0cfa442c2330b351ca619c8c2e825f1e1c30785cf0c2a130466f849f0e5204bc5b48233110a35a42cd856f20c942862e7840f15f9425e850840f0ba2173c84b50a18ba2103c85085210a462e6a850c5d1213b2bd428e8afaa12f2e745d7851f15f9422e3e885d10b9e174c1a5875d2132427484f90972115427e2e885cf174942761a5875d2132173c37e8b58a133112c2e8908f0dfa4264289909b88a22e2a84cc4511719425e06989a50a2226ca84ac5cf0ba626340668896a127225c06988228ebb174c3ae4ba5973a2ebc2888ba4a11f174484790918a2e14745cb508f8ba21f665cd851317451e1e2e785d30f0e1f62846c8c10a22231a3e8c5cf0fa2103c5bd47d1881e17445b9851d0a422de457787d10dfa3e5c5b846fd8c1e185437e4af995f2166237ec3e107261bf43a6508b8b9e174c06989aaa11315cc5c750878be20a6a842c54909ae117215bc0bb056d420e0bb81dea103060462b507f8322153c2334af9878e2be283dc54b0b3141e6302861a8913122463046858bc21a14311507788e621da03ec3b10a5a01f283acbcf088e3b1a839c2df04a60ac277bc4d71ded2b5e0238fbc946f15ac38b49d795ae28dc16f89d6989700d4187839f18960172837c21b03c941b61db8356925b3ad416a892ca0d70cac273463f8c7618fc14385ad083d30ee61d8abea0cf12f405484c0a0cb23141bf88a6a0c737a470d81251c3d4186110857e900711cc401505f82ee077282ec0ab07d932f61b98cbc9ec70ed47b1505b86fa0e1a159c253056507360b281e9039908b66ef8dd9045a377282bc0c101d92b1e1de831b06b113c627c8c2d0d1e13c4292414f8916054c0a78854916722cc563814f10c522ce0a9814d1165415619083cb07a63dec172503b8a8e40ea2b4c3b30ad10a2602b805905110e162c783851f8d414e05c80ee9b03034c61b4d45894235141c34c5798ae16946c04c5798ae17ea827c1490e994136624805c87af0ea41eb504b846609140dc80970ae2143a38ac4370e2941261898340a08f0b2413d4ecb9d9623ea30fc5d90aba187a190c5c707a60f2c19083be9237242c222891a920b1144225890492273f6c4895045892e044c7b58704a087156428b8a32a083135c2874379848618ac7c785a30b36119c1c083bb09a2160c612821f038e01141bc503f80a2381233dc5e30cf528362f18a0d1e2d2b8603780a915c1406e02a901aa07b01c410b80968d970dcc365438f813e0ed47bb801f071d40ee268845ca05f40bc369503989ae1cca818d031053540de78682b4a06730ec746503185a61caa817c8ef205b093c159502b88a22c0a814c10f1fa1237e46f85fa9b7703d417c40f781ee03d46dd4ca1849e1262398c2cb0e611cce2a48732802b058c00a8ca09def151477b50278a9e21c203dc2cb00f506362a7818ca04b02e40764a4580d62912811c56b0721408602080629f3b176c21f85f89edb06ac2874cad859e186a5c7c0a91f392c2e39b85fa960703347934835906a12044f44af9842a2c223cec79d1d191136656859884cb2c0c24f844c84c7099413184cf068e2b047b683ea889b2c2c57c844d171d1d3e3a78b14a03f01bc03983caa03b03a474d842ea03315cc2ce4f23899e2a9e2f881ad1ea92a6e7918a9b08fa2a9a3e1c47108fa1f0a80bc38108ce134c19d4303860600127f7c485098106a60d485829f17152c63881970d6513567c5847708fa2b9a0c6c4d5031a119a7ddc3f71f7528a65148ae2925724ac00245e58bca3fba7eccfd90866111c5485015893e037a791c4711e45401e0f482f69def15ac22e4bd597aa26da67ac5ef19e93a961ec90129cff01bc0388ef69cd7152c2334e679d4a3a4a704cc250b393816039900697ab18145ea4dff9bfe39fc70481ed1cd537fe6ff81e903de38126ffcdff03d6399a467c2db05b2233a5eac3eb17a93a96752861d1d51404e7eb823e97ab0ffc5ea50119fae0d42807c20f042a1172806c01d041e0772805c0510705402606080eaa00f0c540155005890a3222631cdb51c3e318c6d74db5a00a36d40808e3aa00b03d407b8db89f673ecc00246ad8d5a09b222fc8ef1fd6117c15950038442160a74dc3c306a5303e60789368e97178c3a54a29951a0b545144e8d85b20be2731ce631d360bd474650018e0230a42ce467b9ace19ec3a54a098bae282478d4ffb9ff638aa7ffc5f107d61732586cff71619271616c89c49ee311447b84ffd818a1732607cc0f03962a327eac25d04be00aa1f5c26304ca00aa1dcc3b907d51af635e80049d83112c2288af29d0b175c7604e539d0a3a741568e529967175c6594b0d947a0b7c4ed444f961a113c5c94f85954611e45634a89951215745414ab79faa2ada5f6c5f3080609942e64b27964e3ff47c249bb85b20b6c4dd4b27964e2ecc2208bec9ffb111c2218b0e9ff7391407b8dc29ff328b416f89ce9fef0b6c16c89c89feb18ec3aa40bd817a02fc2e6493d85b624f266dc4d10a92336a7f9c16700f9)) (q (ReplayFast.packedGroup 6 0x376c02c80c5018600946238c450b9a135c34bc9af1bba059c156869703a614b46f281f913a7009c1d383908d2f019c05686971ed23d945688117076211545b18de4935f079461981de922f0a4c06280c3004a311c62281b10a0f141c28685cc8e4f3ee420384a88db70f0429b89d2860337a442f81071bae0a44180468f828e1f7c1488de0877f13e40d0868f09da13cc1df46a3875a0ec46f38ff11bc911a62348dec8afb010c6eb80fd1bd105de0bb81e48acf135c29d850e893b217c6d2446586da1192247c36f1bd111961d5901a888306f46d243f18b1208ba103c763012e1f8410e82131bba376c6ef8167040e068434784f30db614b470a8de4877f0e9c1e183b7077a159c6f58de71bca0db46fa848f07b50ee61e283588483087c1e2857c808706f41208de706ee010a120c3bf07721d8c05083c50482377404b83b91bb637b410a8ddf0b1a070c0b38de31bb236f401e81e90572320c0c340439bb60ee41208ddd02ce37b41df80a10086018c6ec8dbd003e00b461484f71f8a1a1c24e8187038a37021dcc3b9077f011405089ae877337b46ed8def1bc60efc6f4836303860ee21dfcded0b1230621dccdd91b7a13c2120c3c5014201c466542078ec613e41038dee815f085c6ee80690422377c10f8def00ae02541d6858b0cce2b442798f6b0ac6159c296861d1bca37ac254845508ca375405782ad022d039e6f7858b075a13dc04a841706960ee46e980570286003c6ed82171bba281c26e85630ace14b430e8de51bd609045b4400f8286015c140800f1ece09fc63c80130349003e007801101cd0ee61a6872684830d340e482411bde105c27b8069011a10a424f84651ba6375402b813d07e2377c1dc83bf1bce14ac2c58a3887e308441098ddb1bc2059c14081a5122e306a132c58b0d4509066f78095011a0eb41d983b11bce37ac6f2834d069637a412084d71dee1fec24f83f084830d2c5b1849f1dc20904593855f04ca2c845f3844117550a5e6e982971bc13ff60618ffca13710a46f550979bce0a2c0528dd71b4a42560838de88c733b1431c83ad1bcd18e61ad84ab1d8a379c2c583db0c72158a7dcc53b0d813e9e27c8dec9d9b070c6ec4ec18c9a3dcc0d147d786363b3218cc3190fad30660e28dde88d316341ed42b983d208aa0fcc0691831058602c86650d2231747a1816102ce13746ec81e71bba158c0fc87a508d214ac15c8f4e9c8313e4001907c9c2b0ef42c484f90fc237747e2868f09e626f62b1852b1a65118e5b486ef08c63782377c147027e37ac2328dd48c73137437744639bce0c6c2c48763188e311431c8dd5027a05046e98deb0852118c56380ed01e2006c7ff84d7064118e627c808708ca37ac0a28dd3018226f46ee8fc50d1e13b427983db091e159a001c003002218e26fac06b075241f23efcdf51bae03ac0608dd5027e3784180c3010fbe3e9a6fac135027637546f584290f4d1c9e1d6835106a6105c21484f71bd637a430e81470ace126c25887268e0f1d8c2c385891bce1c1c6ef444f889e2c362298ec093af112c84d48f58a9a08ec7dc48dd95560b6452b48db93ae2a1416a8a1e91a3285c56782d514f9233e46789d505be28d2467c2db05b22702213c42711a2237416f88f4884f233c46d82d511cd05ce211842702e528a65868a289be303fc08281071c29246e48d81ed03d237d248dcdf103d63902482c9051235233621685cc8fef233440080d30fed233606680cf11991a4e34983d6862b012c2e8831487af0e5c1eb50638bd641062b59040903f2244069881ea043034c06788249e0f172429c857a937f0b6416d89be9c0702948104df79bee222422488689bef10f421a88669b7f280452f82d51565299e5338a0505aa2ae247bc14d170d1ff647b847f0ff92cc657f847d15d91dbe3bd83388ed711fc2408b308ed31da4037843308861dac80a876e8f533ae47838eb486ff072c039806d00e201bc03b8e031bee0dfc08887a882f305e48314dab832a3e3a61dcc3b19ad36a611d859a8dc7152437142c580e601c4162479d849e1e721bcc54b06f1369e6d48dbf1b4e07a46d54dbf83d607b46df4dc183d2377a6decdd909ca378a3adc07100de0b243ad4da99b5236f40f78dc0a117024c048857f0482160a844c11b07953b1e7638bca94ab084c04b4843908611d423888409087210c23f8a54a0cb11e42408844a09701c403986cea05f075c165807b1f93082c04e8f769f730b3c0c782049f070b647dc8e8c9ad30b648178e8c98bf127c25e49a38c1e18542d149a19f92268428b89a282d3058c0b4826c971f17747e68d668fa316ac13646fd84422e3a097c75d025e17442e98c010fa2317c84a845308a235a40668867111a0d2c37e8891113222542648d3914631d0c27e8a309ad342542e985d118021d744b189830696261c4c78f8309921d0c27e86fd1462262a387c70f09cd317e2e785d30896034c067882296170ce46b847d18ba61f442258889019a25fa18ac31506812bde1b2836b1ad929b61b28d7087ab0ea41ea48a786e635c23e8c5cf0ba61f423e1c7c314da1da244bc8a708e2225a4cacd33070d228e30786150b3522162e883388fa326542e78b7b01aa228a3c3c5dd161504be3e8908b025e114c76087d1211604bc229875d212e174c44287870822258c0668866910b) (ReplayFast.packedGroup 6 0x4543b184f9001237ba08ac0c3042237bc3b181f5206a025c6ee82131f8a378434586cd0962010c6d2811510bd07d63b180431b4a025433f83c3077a379c6f58de50b0e0db46fa83bf0282051c0b38dd51bc2377415d81f502c63762108c7630013085400441b7a136374a024c02b06260c6c6f18de506be0f5a021cc19038601246f787630422379c05283b7012e37640db8ded0b12010c6eb84f902c606843528c7903d21a846ee8fb704323782024c7630422379c05283b7012e08940218dd7010e087c10d82211bb637746f082f50386376411681cd067a0122108cded0b1a010c6eb80870afa374c22086a709da37a41b48661042111060218dd7010e3edc7bc8de0852f377c2c683c5077a37bc6f2829702da05c46ec87f11bb90a5e1de8de5078637ac1e28def010e06c414b8441074f0db41d34297828a051c14b43a780aa01ac1d382652036245401683131de110ae0dc83c31bbe10ac1ac842910bd10ae1898de3006a0c6c6f28de906d61a4c2c68dec800f021c3288c79000e1bd442f42e189a20b8208ac08701da03ac20b842904fa37ac30e8c1d0cbe04541558455085510b62a4820c88573c2c6ea43b9a07a3774329863d0c9a16cc02a8763012e41a410f821d1bbe37bc6f0858907621c841f882dd0fc90cf613e828b850203ac6e942119bd610a4076420f820e375a0dbc1bd1bb5001e02e8007033d021e04381a39ba615f424e40c38372376a060c3c3077a37ac2308de4815b087c28581b106b209f420b8c1a810f02b40138c47188a030406180c51baa019c1458087034637bc110821b043e37846ee8ddb055a01640db86f11bd61b6c6f28c21075e3d6a0dbc1a30a7637ba0d1c28b0346377c10782111bba376c0db8687067a13dc7e2433d8516068c6ef82111bb603046ea82131bc2083c6ee82ad01860af404a802706b23b746f58ded0c3a13e454241b78182375414581a31bbe084c6f0820f1bba0ab41088ddb02ce021c04a80ad004e3da47b581d3022e14ac2968455072a37920d1c1a31bb606dc6d28055018237541458087011a019c0d58b210d2218f46f4833d020e0bcc0ac8dd6867b0fc46f641b78182375414581a31bb608746f082171bba0ab46f080431bae0bd40e681b71bb1068e04380c11baa019c0d18deb07660cf46d28fa718ba3b3219ec0870602123c6f643019c8237b20d1c301075a0ec45908de71bca13dc21486cb0fae378c6d28ded0e3219347b981a304fa03c2180c059010e0a2c0608dd500ce1a4431e83011bc20cf46d280431bae3edc2c48dec867b021c0608dd500ce0a2c04a802708520d641a884f706b641f2180c095011a0a62043c28b012a02340608dd50042021c0a0813f1bd63784178c6d91bde0a661038dec851703046ea80270042245c6ed8301012e0a646f7833d1bca0bc46eb80a91612377c14581411bd610a41a8835b08c637b2145c0210602025c1788dd705160a646f78b091bbe162c1d6842d1bc2245c6ed80c11baa019c1dc816085e30cf46f282991bde008401383b905e20ecc1d686a313a637ac6f38ddf0a5610a4363863919750ee614c8def122e3e9c6ed42f18182375409a89171bb60a646f78fa7122e376c02c80c11baa019c180869109ba1e647b2833d1bca0a646f7842d1bc202b4013802904fa0bc4155811708aa0e5429585630e0e37b219ec2991bde0ec42168de1122e376c02c80c11baa019c06180ad067a03a476e82f11bd60aac0a08f5b18410cf614c8def07620df4180842d1bc2245c6ed80c11baa0314056802706b213dc29c86c11bd50a662168de1018203140618027188e31142b482990b9a3c1c07483b885330c0429d85810b0a311462380c1018603142168de10ad214dc6f280211baa02b414c833d05e20bbc15582f3046a377c117869f1ed630846f5842b0e4d14ee6228c470186031428245378a6e14ec19e85cc8ad30c042168de1018a030c6238c450a0a400a29cc05900ce0504014879904fa3d9417882ab18410ee626b83b8867b0a642bd4301922e376c1808ddd02ce0e9c0608dd500ce0f0c1e28deb1bde05047d38664860310b46f0830105221f7a180c3bd0182375403383a7122e376c02c87991eca0f142168de1015a00946f2830103ca0aac610833c860337941d3806700b2199c044852b0e820c04230833d878637aa180c3a7004e006c1c4830f1bc60cf41ba83011b4910b62b483c50ad203140618c47188a141401385690de215a40608dd5122e376c01380c3018a233434b8f6505a602b40128c47188a37ac51c8de518420ab46ee89af0a72173421683b89473375465b80590a5614ec7f98ddc919b311c62286f11bd60ebc6f286db87721b6c46646f188520ee234bc5690182375409f89171bb6016403380c5018600846238c450f320e9c04b86971bd61bc41d48de50852141456346f18182375409f8067122e376c02c879900420e9c84b80968d2f0eac84b45699bde03046ea813f122e376c02c806714722c843cc84b10ad2105c0608dd5085237ac32f845508c22da46f2456981823754033813f122e376c02c8b210d2213743788deb1f4e18742b4852b0d2d1bc601386f09643030c06083b3076237ac6f28edd158d28e651c85ef0be203c234bc0c11baa04fc16989171bb6016406180250d2d28e627b8def0182375409f82d3122e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1a29dcf8b1e8d14e63d98e8c8a6f26244bc452fa0ce0fb425e45019f06253c4258a5b138e035467f44ef899a157428044e9803e1b1a25ac20d04060b2c83744af88962df2253c3d10582127610d858089371cbc2c7448f88a610fc2258aee890f2be42d1407580ea246c6f94469853a036a232cf110509118e2ac8f5885c3151c170446184a63faa220c5d911be163a21cc1810e223c843e884e88857131c2d28a8708b90f5e16c8f1b0e561d1c25683d687e3114478d43bf85b2175c1df86230e561d6425a83d78b5e3a321dcca0d0ea61d6479085af07720ad21dfc485095a037c0878d68877303d474643a788962bd219ec0cd01a6214a180c6251b510bc65b580e9123101d603a891b1c7e07bc72142e9863a0d4216bc01d004a0362163c81f019e03344c340838136020a15dc62d17b50a662aa86d6839b0bd415681cc852f072c7ba428b817e345a12cc5330a5e0ac2040c08120060962116c04719a5088e06681091f523c2210ec31d06a9086631481d2842726ec4e842118782308a007c00f163a0844290851b17dd084658e8bfb09c22c74602420f8a3a3b0a103c54903ae0b2c10541f585aa07860a6878683a7180c3c541bb9ace3c3468941b78ad640e20d7c56f0ad9068e2678f9a833f0534609416d8c8e1d120b3c167019e034c4104167912a03344c5416182c2222c066898082c3033c069881882ab10e40aa844b08a22dc20aac439177610e42228b7a827b121c5e44139979a2ed45ee4117858e046a08ac6570c9a1a7433a86408227093458140f38ba632b2075c5512075039e14384191e2d030e8398fd1039e06ec08940c185be094c072843f141102be0e59072810f3c6c16d80698e8e3a142d785511aea0bda024c549210a08142a88772808715240eb83d0805b02ec08e40158a9e0644638401385020052008c2150b2e0922007c93512862c4459240098af216041e083d0800f096c82340038346000c0218da5000e029c84a8dd6800f37a40218da5000e0dbc6f64007802210a46f58de9008636946ef80091bb6001c376800f1bce0eac2578468801f37a40218da5000602a41074009810e0552001c00300120f0c08a8dea8013000c0048dd302863784016800e80130024008c08701d900260088de1000600b40048dd3001f04f40a28dd51bd601bc1784009801e379c01680491bb600240218da5085237a46f5836b095e001c37684688023000c0a18147036d000e0078de7005a01246ed80431b4a021c0348ddd0006378c01a8361015e406c326806b00223dcc6f2819f077a09f43f0828b1bc1000e0348ddd00e2003c6f3802d001201246ed80431b4a015418980131ece01ac6f283bd0fc2025c6f0821b1bde030427b80e700060d6c11f40c18092376c7d38734802701a46ee8071001e379c00480eb00260d4c3f0809706a2378410d80e6802703ac63c800f1bce00b400480491bb60f141de8def1bca162c035801306aa13dc06181611bc1004e0218da500aa002401680491bb60ef46f2806b15a23dac1e18deb13961a740078de7078a37bc2c5822f05e602540348ddd082e03cc6f082ef0c5e09f415582bb033e375400980c1022d03ce0218da500aa00b41de8de500d6199c27783c31bd6003c6f383c51bde187424d8de880d3003c6f3802d001201246ed80431b4a0154034816703f2281c7b384f70d32137432880af1bc60c4c075877f18520d4c6f28def012a14b42c581e103a6159417982d905d23782075c0431b4a01246ed835b000d02be01a836100b9003e01680491bb6010c6d28055076e003c6f68763012e086c6ee8069015e3d9c0fc865109ee1c6476b8de2815f003c1db8763012e0884057400f801e37b2061c02d0092376c043833d0051003e0078de500d637bc1db802d001201246ed80431b4a01542c484f9040e37840578a450e4200a416d869d07e102be6f083b70286051c09c8dd31bd6375c21484b9094d003e6f7802d0092376c0218da5015e37840078ac70efe0d6c6f6885f1c8210a40a38dea801f01247c88009044a37bc05782231bc200b46ed80431b4a021c27b800f06b60d2c42f80f3060217c4377856716c5003e0248def015e37840168ddb0086369411f8417001e374c2148de91bd6051c6f6836f1c8102be1db8299005b010c6d2885f008636940248ddb010e311c62280eb01da09f421284291bd237ac1d583b3075e379c6f78de51bda1d8c18d8f9106de086c6ee846b1ee6193402e8719005a378c1f58cbf1dad012602480c3043e37bc00482111bce08746f082171bba010c6d28ded06da084c0d58dd90efe07d2024c0c3043e37bc00482111bce162c1d682171bba01a410e8de10122010c6d2808706b6084c6ec816d1bda01246f5842b09ee0d2c0d780f31ba6050c05740498086369402a8087028e11942e2802d0dd60122109c06900aa00cc0f4816500ba19343298a190c7a1ebc49882b904520b5c2ab85c48423030c10b8ddd043e37bc00480431b4a37b42c481b51bb21a2415c852b0a5a1a846f286511ec61c646f141f582da010c6d280c3012a02440438de507721c646f18051062600aa061c0c31bce0edc3b18096818700241128ded0ec6025c14b80431b4a37b400480870a160f0c1de834f1bde37ac6f281ad034e03cc06183a6822b1a3c061c1451ba500266ef8ded0186) (q (ReplayFast.packedGroup 6 0x33820bac5c10b92143a0b9c515099241aa094c6130c3204a20b2c46505f104a611d8191198e166c3098619032221c41a1818d0251058616a86bf0ee5056e2d48c3682370b6403e40138026046c596413f88f221fa09acecf0581004e16782cd00261f3415441298e3a12d2091c0fd05f10456036820280fb0be43d986fe8027004c08d82a100fa045444c844b1195045623f850081ab408444c80cd131d01f6167801301aa01f41508115077e05d424282d91e561d642d781031d19045603e80d5059e0b3408d80130542184c08a84850de1045609181290896045440a4129933611d441141238db61e740a68896822b0b640a68475133640cc79540d5859a046c54d40b19526148455e40ad8aee1c5a053c18d1f3d026e3668a2c80fb046c165884280cf24e441380d5137100e6336802f8e6a218c16f8828802705d421482cb0236047c16780db03aa105c166861300260bac35c82ed04fa056411084c502f20e3c0178663007204440b0402f9c3e386c70b8e351c62019c09a80b5076209fa009c2cb023605d408f84a3059e036c20781d5082e0b3430b860d0c2618640f38013098a056c050809b014e04a40568e1b1c2e38a47198daf000601f40178e250502306c3348114815b198c16c80cd08ea255203ec6170c1a386c70b8e331b5e000c09f8057005e01f471880b11982190471a865b0cd605cc18d80ac81630e8c6118e2e80fb0e6c18440138596046c08f82cf01b63b4c0bc806d071e07f410081ff0e3a027c04b8013043e02c470d8e2b1c2e38d47118e311c4e015c0b2807c816300e40918e5d1cb20ab43314013839a004c01cce4f01ea38e2009c067024602c471d8e5d1cc2395472f8e5700ae0c3c01c8012839b387c70d8e2b1c46389c0e68e288ddb142c1a983e10b01198e06680cf128d103e20781d502360b3c16582cd023e1bb4331814d019a2b0c08880db1c35198e331840f03aa0b3c06680db1c3d1bb608d82cb0dda0752184c3a90611198e0ea811b059618643068617059e103c0ad809b0cc51bb623a8a6e8cc7047c06d80cd000604b470d440f83aa046c16784751339075608d82cf081e0b2c08d82cd059e1bb40ea86630f9a225a376c6ed11511bd6439852111791bc68338c6a8ddb11c444c46e982923fba331c8430bae17f439e8f21056a1bd4360845b02c1140623a8b8889370be436986d51e421bcc39c4443829a1cda207c81908e220521dccf251115075642b847110a505d630b860d0c261864833815b0981046e16682cb0e5e0ee40ba8613202a1c4c24f870d07fe186421784bd20ce1304773811b1a6617bc76c8ae1003607548078f7704060e0c0bd840f08832ac423f8860881f103c42e8d9f10b5103e23f8d4e87af226423e8886877f424c06780cd131905d630982cb07724054389810f093e1c34166872f07fe407c16786170c3210bc5b584bd20ce13047738d330baa17bc1e48ed915c2052408d831b0efe0754807801b07c211747bb83830aa2080c0bd81750f5a3fdc7c1850109362a0c2888a7a82eb0efc0ba8f830a0229d424d84810dd105d61eb8d9f135a2a1446d817487af1a6c4d3817514f90efe1df8899110e22f469b88c2877f3e0c28088490a2e11021dcc72f059a0b2c16783b91e6e0f5c23d8b5908ee21041df885287af11ec41183d7088620521dcc2cf12e60b2c3f2878b0be60b3439785ef1e6e0ee423f88b110b222b441790430de222bc376840f05690ee63c585f3059a1cbc16585ef1e6e16f45548b93171a27d44df83b9090a037c83f810f1716144c331478b9e6e1e2c3eb82cd1e711f5e3eb82cf12e91f5e16587d708f61f7a3ebc3ff0fae0f4c242880d18b60b6412787f10d821d4c3ac8f210b5e09bc17c840f02462232406c2cb0fcb419452647d7821e1f5c242878b1e6e0b3416582cf0fca11ec23f8481101e2034554480f859e260a406c7f114991f963f2881b108a21643f8cc5b123a1a623f2c47910a211dc40a87df88f20efc41f47d785961c4c3e8c3ff085d1eb6465847f17651e2e3978b588f1311e424088ae87af208c1eb88248ee70b5415943d788f620341eb880e8e6b0b6416a883a8e5f0b2c6ab85ed0ddf0ffc80a849f0ddd1c9e23f8d7c8e43388407b8e3c8e0f177c2ae8f828deb348c34c43b9972a0ee44fa45398a723c6a378c5e305be1cac2fe84850e7a037c477902887730b5412983b919ad1bbe389842e8ddb0b6c2f186130c321aa47908ebd0da6188417b8551044a166a375cacb14f20fc45fe46e985b20b6c5ea415197d2054446346dba06e316a36bc1231d191b3623f883c8d9706447c646c185b21caa351cb9f0d3b11fc45e469b919e234234cc2d920591a5e52b847f108d1a4e16f8f16855f17742eb8a0484cf0abc13344ef8bbe13ba1f8c15307e11a3e2f08e5089bf0db426f421d8b6a0872120c50b0481004605580108d17423c84f4687805e01721dac3b50f1117962fa85e48ceb151c37446618a8a28da002c603078a18145b19061000908f605487630479197e1d68fae8caf15c481145e58bae179231cc48f160918be16083d1078a332a2e2c3771c0516ce3d68078843b16f42e485c3043916961898f8087e33a343d983f08b2f1544362457d85aa15a22bdc63b05090f961f2856d8d360dea2b4c2531435159e47185fa8acb156476145578ab2) (ReplayFast.packedGroup 6 0xb4c05888af047e0e1a0b6c485196615441e182e8819701a42fa863900d2125414f8421035a05b4065855105d20f0c084c3df0fbe33c2065cf1b0e8a191c2eb8e8505a6032c08488690a42227a065c33d1d0a0b4c78d87450c8e175c065433d8bae11fc4678d7682db1bd444e80cd029a126c16985db192605b408442e9835a17c479981750a1e16d4174406980d20a74068ceb71db501a614f85f500d22adc0348495053e108420e86410bae034455588eb03020cf463340d188fe216c06888548c832acc23f886280d3125414f8421083a01a42f881ad07c23f6c820843f08962dcc5bb8889030203346cc832306f60fe6776874c80d3125414f842107c20fe416986a300d23c6a20ec23b0c810fe646f85d7035a3c6c3a2864707f210740848888883b233c084889e87f306b446f8f1b0e8a191c2eb88a9019704244478f1b0e761be42eb88af0e7a3c842f887650ece032c42082611162421c1fc880101c2415c445818107a609b424285ad083922a678d873b0df21cf42eb81ad07ee360412588a9210d237e46f84af887e12ba46fc4950d470d6c2c288e319261d1432385db0d46233c44c814d019a237a471cb7d08fa2d1242fc349048a025a42cc9690a42267a414c9650a422642393c9630a42261238ac96d0a42269a210c421053a25d2347cab50a422a42245cac50a422a52210c48b0e4e2a94347848b0e4e2aa40d6843708411a3e7c2848b8e4e20a442c848b0d1e2edc2908b008d1f217c2908aee89173dc439381ad0842122c2908af289171c9c5c544219e361cec37c8ebd0bae1c54347848b05a6108244ecbc10a422c1a430cbe50a422c3a42cc8290e4e212e57f8521173d20a62fa8155092a06b441485d71e361d1c2d7884b05a60a4474282f905ee15440a482250b3a0ddc0e3817b1b6a319a425cf1b0e8a191c2eb8727035a05744258f97113a04260668b03029a0424125886090973c6c39d86f91d7a175c393884b111a11a4066814d1c3d212e0d6868f091610862a88175210e038421048298e4e3ec45ca4821952e14845674727853e212c14e87270896057423480d310b2387c2eb88b28f5b1a84115449590521254289851d1746144c28e8820892b125441485210a3a0d2c57d85210bea1eb2468c8bf08fe2e8a45ac619057d208623f88be892b125441088290a3a0a7445a4495853e20a428e849511b614744684495887e20a441085210a3a3f3c24a8c930e8a03340a6864711bf319c4d8810d0306060482648219052147441088a091b7112c5bc48d19f9e2de4467c0d310b317f46338f270e7a13942d68ca2904320a428e8859053a208242cc51d087e034444a44e3931611f44bd40cb887e032c29c4495955e03461fb80d30bb6324c39e863310b1032e0a58c930e763af439e8f210bb63ca47f18c5b09c60344065817d092a3d9c1fd848c90b3216463344e39fc6138c65048b588fe262a42cc4e5082920a646888290bea233c45a482990b222d42918828916b145c45a852310d621661a5885911a322e423f8b9a90b3145c42c88b50bea233e2408b5c90b30a7c42c88cc91630984458829a919b227c23f8b729163415c61948af8be20fd42e5829b1153038420f4859835a17c414e8897130a2aac600888f173e053421f8ebb1ec221643a2824b05a6191c14d80e10211225e23f8d7690e7415c14d486f9f120e1a430c0e1210d217e23c8b3e90b33c6c3a385af1d0a214e2c482f6908b21145cb484b9e7a2aea422c47f116920f66898f191f85136e1458f448803100426d482f81760362414c47f2139208e2b587568fa3127c3e8481f8c52130240dc47d12c10e361c682c0903304ec1d9880f88e23eaa406c1c908551eb623f886e8ee71dcc3d6479b85be094c2eb83091d72347c39e873b0f3604ec47786b5076641cc0fc82848fe3112c4ef45758aea15dc04b43bd8aea0ef438b4223829a088a03ac07501fe369a3f2c08d043e018c0e347df811e05623ebc96b087e25922c9c51d0b251ece16b827a8f5b219c2408ae48f3b2bc42398ae48f170cbc432477388fe1dca3c4c14d019a3142355c29101e1031e06383cc8827093c49784130d550c062a683008e1f1324387477388fa219239cc9e11b0e23e239bc749070d1cd657e8aeb162d03ae0e480ea8e5f18a46ad43cf879e341a076cffd01d9159e28b85668e27127c5a746db849a178c16d8d130ea61d545c38f210c760bfc14346cd832a331a07ccdb301f236b235fc2d5200e3ad22b3c5d90aa6159a35cc62901e7153407946878aa6163a10dc2c107a2086c82f468194821484527431b8636163a336c5870b1a3a42335cadf040919a65898bf71a4a302a037c06f012d198e30784bc855f176c15746418a9a0e4a306c611098914c630285cd0a03101c202802a87b70eb42c583da815b134405684a68087010c1e08732896b0f9c2cf446588fe2eba207ceb308b90ec602e86870062000a1cdc5c713290e5e3c4888308f62d5a064c119080e03221c7c071199900e66248718805f00e4017884e86370e5c29843099d723afc68942ed9d363b9a156c48108fa219a13fc0e5102d08861108d5284cb120459c422188fe3b52101c203086a112c501420393e210fc4ff4201875a09920ffceaf0b123a2a0fecc09182214445ff41d5925224cc2888920839b07ac7e041798d02))) (q (q (ReplayFast.packedGroup 6 0x134433a860305e204fc2e887630be206b43628551197a0c4c14683eb154e3ffc284853106ea031414f81bf210e0b4c0b682fd18c63a140a4894915650bf621f8f0316dd05b6069844b1c66163471440ed85e2145c076815f85fa0b9a076c2f10a4609ac09f80cb002217442fa85f1099e1b140d480050f722a9c31c83c501da007c1898d1900c60e0c14f8c6307da18440af84bd02da2cc2131c47d168106a636281ad000a1d8c13181a8862f034c2258c6685e3032c11982e581960a5623e847f110508ce59a84811129086e2808386827f0bc400880cb052a086c09f82330a2e0b92178c011043604fc18c88788467032c11982f1053a262a178c0110196086c09f847d08e20c645a642338022032c14a821b05e2145c09f823308960b92119c2f10a2e04fc008821b01960a5411982e586322e0a119c0110436032c14a847d08e22d9c06985d71e363d84633873d0b5a05ec319841506460e0417286110b8e134c1198b4a85e304fc00880cb052a1d8c18b81970316234428d839708962bec59a8473170a0ffc24f82f0872f032c008829511a2176418b817b04d6059c6334317827e004410d80cb052a234418b844b166a11cc5c283199a661c3218bc5d90bfa1cf439d871f1d7a0c645d88ba91abe3bbc1be8459062d0c662fe873d0c66034c23e84711e4e16b420a832307020b9430885c709a608cc5a643178e1a2e1209fc0cb00220a5418b8517027d0c5e0658396843717cc2e887630c0613442a38cc70cea135483f8f49092a40fc18c831704c2086a14ac5d10ec6133c0d686c506960d34002834f17da0a3424a8547052a15fa24ac197031600aa14ac2151f26099c3f2428d8ec631c47a48197005509166af848520b508ce3868d45072106a626785f10ba2143c1a481a8814f153c05341af852a03b20d4c5f120c203b484340cb8022152c6ab80cb072609141f0872f0ec618a4545885f035e18a422683c70979032e0088d570c52152c3b180cb0b4641ec12281af0022152c6ab862901962a2c83d853b0e92160c1e0823281d31dcc28d876a819700446ab853b0a96032c0cb86290352166c4a683df07ce0a7c2e887630be6125407481af0e7e3cb462686bd051a1c0a0d4c3df0ec61f72065c0111aae14ec314854b0702331c80b804501960d0c2cd81c707be06a2065c0110a96119c6ab853b198e1d2431480cb20f611346068233878e0e1c26c40cb846609146ab8763019513663b988790a362e0a26ac5d10c0613445f6449b8e3a1c6c04e8e08892b12546268313093507e62f9901c827f04fc0fc449b8a96313436e8466892b134c176448b80c215b2244c3930e5e11be12281ae802300442124429887e112c5b94425912e10866bd888e873702147be837a872b2e9c23e8b66867b112c21f8b748023144c00882e70022144c17ec47f05d311f443f42e78ed6224215ec97708fa261a148c23b00f508d6027834083f322b423f8b8c827f11ec09f41f38b8e0e1a0abc62b0ec61d4426284a102ae025c11a9018834b15142b5859882d33d4c5c5410b85ce025a084d0571989032e1ef809680d318a47f382f8805318a48334011853e032c14e80110052216423b8726805301a424a85f1035a41041a6834f07221c34065829d00221c9c4b384710211004624a8069019600a42f881ad20820d341a783910e1a0044229844b0f3902c63b682f8805300440658b0c8023125403480cb035a0d342f89041002200a41a783910e1a02c42388065951e14845554029819620842f881ad00d21254065802902ea01947eb848b208211bc1cd80b08053032c245849500d23c6c39d8ebd0bae15443108cb309120b4c24280b107fe15c40d6834d1f6617c48208763085e1f74146833c802300a4008810b0be206b4034849502ea019431486f08217125403481ad069e0d342f890410722042a008c495005201a406581ad069a15442b8857302d23c6c7428cb30e8e0b4c16c84850b5e00440d2868108fa23742908a42834b0d342f890410c520e44386876304c2421c04b83e70b46340c45a4011844a08ec0088d5905f905a632b810b8e1a2d42014c069019617c40d682e902ea0af40148065890a10a4818402980d206b47eb85c70be210bc14884950ec601a40d6834f1fae171c3ee85f1085e03a426c826701c23c6c3a385af0e7a3c8431884f704fa399c0858e791d0e1cac7428f1505f201640b481a5076604ec3528c7903f200a403281f30fcd042e78d87450c8e0e54085836709a90e560a482f51cc6187474842e9892a01a40d6834d0ec615442b882bd1d0a32cc78d82d305ba1cf47d98f2105d2421c3ee8425090a15c41a685f1208213dc282833d072a346c6bc816900d6329a19ec3ff0a0a185430785a31a7a0e1a174c0690aa232cc24285cb051a2daa15ec0cb10c211dc425426780a22d1a065c34b00d317d414f806901960a7441482bd04ce10ec3eb42bd92a22562133c495053e032c034829d1052324c39d86f90e2a05b42eb84210c5206b413382e907be167411284c3029226c2133c5d7105212542f890410aa215cc74282d305b222bc19e860704c222c4843905704ce0af430b9082867b2514290894a821314844cc40cb80d20a7c0658fd9092a0a7c03480cb104210840d6816d067a154408482e8867b3c6c39d86f91d7a1a3c2eb8e851eba) (ReplayFast.packedGroup 6 0x34bc2fe817b0e7631c475e8611097a12147af83d68347065c0d1462b80d208ca2fbc43f11b50e9e22883a68afb22fc28988b88ae321e42b4c3b909020e6e23a8b2a852b01a403282330a2e034414a834b02bd0b9e1738ed111250b9e23f848116650a56034823300ca14d42b483730a2e00441c8829508fa21fc7ca839a852b0b9c14a8888877321e41dc456980220e4403482330a2e019429a847f09021dac5948373052b3e4c0bd843f1a5d08ce14a82328a77145c28e88448a732e6c2198bbc8a6b01a4210c535084214741194535852a147444b44f189ca13c228dc5dd0bb22842282c37b068e0d021c0c015070101a60328069083a355a280c66b038d13a669983cc889b3bd45c041699ac205a21d3c44b13e901a603280691aae18a41f083a70a961cbc1e2844c874f0e9c1eb449b88962e9a1d3c3a700d2355c032849b09b305643a644d5829e021c1c843a7854601940348d570c520f84121859d0aa212f42428c610ea63c840088391074e0b9c2898ee51039126e6128b5284d309a416481951e9e02ec00340c984d203220fcc1f9142d100e17882d50806111c23e890d175a327452f4447968a15f4528440393ba2ae42b48a3e85ab36fc23e89ef15460b545284157884e055c04382d9136e11f44dc41579ff211f40ab89cc87e7273c23e89cc82af11f41f6406982ae019400883911aae17741f08629029e0f5c16d8069097a192c36843d787ae099623f8264829f353c23f847d10a101ae035814e815f23ac51680af15590fb651580af1541055e1518156860f09743d9415780ca055c2e8854b1f1e05ec1a5830682af00441c883a71db601946ab83e100220e441f6888f100221d46b584731e42222c3a681570da605246a78abf11310fb60088391049a355c03283e108ea12045958ecb165e2ccc0c084eb06461d340ab837b00c205621d3c5dd08fe11f4765887d1102310c409430780220e446ab872f0aa20e4c1f0839b060e226440a8875037611cc6a7815711150c1e6ab862908ea12045958b3912de18140dd861b1a9e0c1c3a6439b88fe11f443b8fad10250e461c8839793c61204416439188fe11f441542fd99520e6a032c0650ee50ba6167854d11ea063c11d8eb301d30bf410640658a36019407482e911210e062a6823b025221c40c8849b04190cf647785af0d7d0c4e4f58481106d0bf604c81c685e327bc240883a851b23b456480af146901963b98065051a148c11942e581b6000a146c77300ca148c14a41a78d521ad477f40658a7601920a7cd8b13e9052e3148d5680d711fc6d1406580ca1dcc290852317361dcc291852107d9019603580650ee6148421d844716e5019617e806b09ee069c0a580650d3a212a032c14f0faa2dcc03280e51d72347416d830914161cac39d813b0766095435a8efa829f3be416d88d50e560524242814f103e2aea0d3c2a3034d0a2e274806283f32b3c5fc892314fa072c3d441a785fa004403582af051a30047a682f080d701ac229877280d707e42e9806b00261d8c145818f05fa2c642918bfd0a9a069a145c77305fa07e403581e70022148c1458a150fd61fa475c873b1d7a0a8c56582e519ad0a2e0fc85d300d6004c3b1854d031e069e11d88f5041a02640e381a715be29dc12d8007008e0a2c28342e59d721d1c2d78309076634747e1813b1e8507e6172884b0e2a0c4c00881f9142d0c4e008852113c207e62ee824d14fd052e00889f7002207e2035c06b10960bf434e406b867a0e0420b80110bea0bf41cb82a300d60b4c14683130ee619a42918acb0fd61fa40a58b9a86270044146841706261f543e98b9900ca0c2468e872b0abe04ec0a98f011f550c4e77c83091d7215443a3847f1e7e11f4238834d0b5e0bdc112859d11560f7c1c8870d1691052e1848d1d0e56157c189406b80220bf4151828d19920fcc0e485ef082e0e9c03587d50fa6019475c82db0612347439e872b0aa2157c0a581530e3e143c7d584c708b214d21d3cac91a3a053445b406b80220a3466483f3039217bc20b8ef905b60c2475c8d1d0e5615442af873d1e7e11f4238813b0a1e1c7c263853500d61f1c7d5439789ee0a8c008869b07e20e9c1cb84ab08061e6c77c4403946a1e8c3d083091a3a206439543f193aa1e4c3c889f713821b041f8853910323a121f6c47f11710e9e3b9852114ae1e6c03243979b061e6c79f8a7087030b944258715070217dc2238b191646310c47c43818e2a1a7400885210e710cf617e8453074d0c4e09d8153101d0bf6290877285cb1dcc229852105ca0bc6703872685cb0044146824d0bae3004793428f88fa3b2a146c9f703f311fc41841af92ae11e44a941a9811e092205ec0bd01b105b626783131ea904fe14781c681db100c0fc40cb890221b2062cb4309022282008c0cb002204fc06280ed198e06540d4898b131e25fc28b843f02da261a0d4c01101da331c0ca80c505ca145c6fe844b002203b46638195018a04fc6fc816d8022331c0cb867509a2180c2e88763035a1b142a883131d0a0fac16981af210d03b6062813f0196004417885170a4603b414e89870352258a076c29d018a0bc428b8dfd05e203142918011019604fc0d4881a818b04fc008826b05e2145c0768cc702f603142f2833d0bfa1cf479082c704e1031600880ed198e065c0bd85471e92)) (q (ReplayFast.packedGroup 6 0x1316433878b10d512be0bb8f4a811712d41c94045808a022c6ce8062868305dc1a0444782b213121cdd00f0491067e0cf869b065a1a02178c4af1f823a02146c42506560cb41cd419f8cd21094195828d065a1484229819f153207d443a4213805e1204109419f905627b40cf89cc842728a41098f9d0e761ad435e82f1088e190235ec6bd05be0b6c51546bd936e0b644e646b9889e3a72257ce811cda07b4705420f8bee10a410784ae8a2f145c51446ab95122a32261cbab0986297234ec69d19f62e82352c21504911a8e1fb870e8427084c533457b8bc618842bd87548427084c16f89bb145d1a765d88ced175908e611c85748cd73f2410246698cd219ac5ce46999cde3a4c2728e9c8c57151431586978ad61cba347c7d9175d1a066df8ff905b20b6c4dc466d909e294403b88e68cd70ca41968b608cd30cac1968b368b2717dc2c984288a2f2adc10182db095d07f628b81fc8cbb13940a943f187e2036232bce931b860d9c74e42d5829e0b54325c2db072118fe04382208c67021c5ac41a9812a06a2315cef709ae19842b58ea48c1704743c745178c66145c28e8bf284d3112c134425984a6072e0e5855d04b1142628480688bd32d9424088c087d3113c1f440ed804e03b2248c9210a3e24ca1b4c721020203ec70c436586ca12441b7836306d237122cac60309ae10021f4c3e9067216522e4c5450b45100667a84010055129e61184a686cb12442e4836506ba37322e4cdc906d63a8a2cac773092312442ca835f06c2373a2cacdcb06ce3ab207bc0f71b6d157e53c8bfd142a03045de4535899e1f1430583828a03002422e41098d56042226ace651b9e03ec72444919d4e3a841b68dc682ef009c00f80d8811b3ddc0468176827b2efc5e8849117fd01a60348eb11d1e162c7564139827a04e2261c1cb1215119623288c682732ee45f58491027104f65da813d027112d6384874c87370e6c43a44599dc62002228c453163110ee21d8481100510ee3ff847511fd100e42d8111157903a62a6823b035a03a215ac6990dae0ad21f2c17b18ad0e9e521843b14a502be04783e4810f021c1d380af1fbd0e9e057808700ca17d4229844b0406273c1d387f114020d2c4fc86ff0e763af439e871f0aba357c7778ec306fa116438689f2815f021c0328453029e100c3b985dd00ca17ec3a385af07ae02bc8278abe880717742fd87470b5e112c228888d029a2afc5ca43f181761e3a184c6050d7107e62aa8384810f0e4417381f9010e053c0af830907ad0fb617f874a8773099444c43258a6a2a92191c323090211d459d4323a0ee226a0a9c153029a34a456242fb8c5212d2073c5e101cd0a563038cf880db01b452a42818bd218fa0a0c1412089044e2ee811284af152481742558ec642620fcc5f50551054e42d8153115507961658f1e82af112c21f8a52810f021c0c78157000e096c30382cf0ba618ac2a6823b041a011c0e080d9038e02fc28341a1841a082c11881e482af0a8c0fc834b04aa07e4043818f03ce09ac27b80650bea055c47a841d15be05540d04255810e0a7400a892701de0c8c0fc85f5055e055c47a841d15be055412a41a19cfa39cc7538163007a061465c81a083f3021c167818f03f2055a12ac2eb00ca392473e8e9d05021a6c76389d9138a28920fcc54d0476140404c820c810f0a8c04381951f1e055e14e80af852a08ca043c29d054618ac2e984f700ca17d46ab8629010e181c16480af055e186c0ab83e10b2a18e475885f907ae1cf439d85c90e221c7c75e86b503f20b9c0a783910ee6157c16d8cd7028a09520fccfa508fa27940728b3e82af18a403283b909aa0f5a057c06506960f5c37f873d0e221dcc229842505ce053c5e784cb20d621d41c882db033d021e3158d5709ee0c9417582af00ca17d404383e10c721dcc19c85f91d4e3a740fc873d0d361c4412b832d13c5021e157862900ca0ee42fc873d0e8e23bc2d783ed02ae3cd42a880870e9e167424282250986052417d83f2810f021c05743ed8e761ad439e88ef08050ee62fa8ab7095e080c25e82db20090c9627b841706961dcc032833908a607e417885d707e22c5439e871104ae278c83a89e884af019423e832b179627ea0fcc2eb00ca17742fc873d11de07e412b8325015f02bc23e83ec864b0b6c3cd8e95051b0cb41958a4684af0a3434b41f985d601940fc82d519de0ee212ac78517961c8c01e8c5d064a0a14141825504ae015c78943ed87da23a2315c62b0465191e265892f081212621f8c69b07e10a363cd828c8c570a7415182948b93096c1648e4920a61e9c32e453588fe215226dc58b1d310a56032839105ce053c7f083d683ff234c23f87f880d319b40ff406580220e44034842100ca0a521dccbad14be2acc64e890c84d310fc594406580ca1d8c2e481950ba209a429a84cf034631c4305861904f60c1c06c84db017e02ec82a8b6f08ea0ee2134c76300ca172415181950c56145c0af8015034631c430c827b060e03640a780bf017609a482a88430f360f5a319cbfd0a26301a184c55d061117262e4825d04be2b047d1461181ca1d2a2bec44b13f90a5614a80d08a77120429d857c852b0a5429ac62b0a2e057a14ac53500ca355c14a80110c560e443088633089610fc1a588888c6711fc240843f06962ca2308c5dd05ce) (ReplayFast.packedGroup 6 0x4054289885708b63222041c2a30056001c6ab80870136017c15982eb0ba6049c095812d043209dc70e8083000502d60878ab5202a100a02fc5d7010e151436185430de61d642fe86210083114c2a8872f0ee500e61d98f42805b02d40a04007805a063c00382c90056153411d820d008e017c01c80d91eee309417d402d80720a8c02080bd04b60b24040809502a600b418340bd859202fc0154041805601045a982a5054602f426c8632817b00ac01d804185460a9431f802b0a8a00e415182c904b6010405e8279037e03bc0c9875b01923ed4104838c81df182c0139000817b001c151802b0a8a00e412d82c902ee02f41aa40d9854a0a8c0158633059202fe2e982191aad02f6020817705da1dfc1604039854600e404380ab854a088201cc02b0ad600e401dc5450e5e355a01cc2a500560b242e9856b0cc2135c80981b9043206d42278007036e167456b81bd0d9a1614151803b02ba12bc4598e551cca396c6fd8db90072397a01dc2a500560b242e9856b0cc2135c80981b904323bdc0da8007037a07640db86cd04b60a8c227859d15ae1614257803b1c263aa473a8eb11d22374401cc1ef007100ee257815d089e3ce401d82d30c3a0afc15b8e628077113c177803b0d7102360ca85d3059e153c813907f031a0cdc2e385bd03420234335402b80560a94151863e80eb0a94220402b8d9a00aa034c15f00c71564119405f84b60a8c0c781d700f608c40f24041a0121e3a015c02b054a0a8c1eb822102be108402085650465014e7bf85fb0e763af40af8233029e325c1c8402d8e5a3c7a015c2a3054a18fc029818f00c60b3c13d825f005a0d2c07780750aa20a9412e82a302421b8c1a3802b00be01a417582d51ff501d61528053031e018c167827b04be09742e0824b0b960a8c09086e30a92135c301802d0ba60d2c2878717068e03bc0cd81b9037a00ac0cf804b06f62da41da84b709760f4c0878c630a2e080c11082af02ae283c142405380a615dc2a882a3017a0bac031852b005a13dc15282fd069601a403a81bf036a05bc16a8e791d0e38340e68e8280eb154417e806905d614ac1ad8075037206f41ec8dff084e3a1c6e18e6f1d060ec434a87ae80eb1544034857700ea07141bb80aa80d3145c03440ab85fa0bac1ba80ab030a28a2055ce9d1d0e39bc7068e970d3207bc2c6891e80eb154417581c71dbe03c416a80bf00d3083c1104053805a0d2c16282a3017a0bac031852b054a0bf406c80ab04be0d1c0ba80ef1faa06e40de83d900a60dcc16a806900ea244a034c0691d0e39bc3448e8281b300b41a582a305d60a940c981c3037e0b5428283c903623a747438e9f0842162423240bf9c8a397407d8dc2815700b426b80bd00c60a8c13d86190c2611741ec80bf06ee071c055839a817f02fc03084471aad02fe1ec81c7201a141205ec063000e070c2e984d704b6180c0c9875b031210040848d57005a14141f1857507ba001c3ad84d7068e3ed406487fb03b23b12031c063038a00b402f827704e609e426b8603054a0a8c2e980bd01b220bc2f781c1033e17140e0878f05d6054428b891304062adc51080bf044105460c2850908c902fe0ab85f7017e083c26d892c80c7018c2e982a3054a00b413b815102c608b482983c904f2180c1a481a90a92082c0cf81c9044a0fbc25d821304062adc496815714ba10d453242138442108426a41a98352145c0d8c913156e164c11041a984420616175842104263a720b1c34b0059018e0bb823500c505460a8804f068105460168d5704ee09cc090875b04f20a8c03181a9038e04ce0d58ec4817f10a428e85f680f317dc5e3406386f600b2020c3d70c96053a01dc15d1d26397432e8e6e805b0a94016800f054609ac0208063013207140e181bd000e0ce417582d51ce238b47078e891cf63a5401d81ef02c60614300865b026601e2031c3390ee60a94016815105460d9403182c904b61dfc83687010e1a1a6a031c2eb001e1dfc836870d05aa0a3474a4041805a02fc0208063011e05dc1a940bf805a02fc0bb82d706a602540d840bf84f2071c3b984af06ca0edc82e402d805a070c15182a502a207140de863f013202fc0cfc2cf085902fe30185d3042a001c05f85cb0b8205d42bb905f067e026427b877305d614ac16a819f05e239da05fc0070132174c13d86190c2608e43b982eb05aa18e474e8e871c1a39bc05f81ef092108e626b86030bde17341de84230a5d08560208063011e174c26b860302ee3bcc05e41a981561c2c7cc824882a702544928ee882431d6c26b818f00f608e4399402d854a00b411040bf8a4614842af402d867200b415180870ee602fc17582d5035102fe15285d30eb6096c00383650312064c2ca863902120edc0908c62805b09dc13982a3010e1dcc0a88177095e0d9405f82d305aa0afc798815302ee1b1c28687d1005902fe1518773095e02fc17581a988a6195a05fc5d30546021c0bb84af0ee609cc13b8153010e1dcc30184af06ca05dc28386c7017e0ffc30541538eb609e415181c702a6085433f836482a7135c80887330351054615182a507d2070c1b4815d0ee60bac22782d51cba3a740a9851f02a10da6164825b000e01041f840f786d203dc6d8451f8a4614843758be082a3147c0a843e9854a0fa234dc0270c151a064a6906d0b31)))) (q (q (q (ReplayFast.packedGroup 6 0x3bfc2ad814518b9014e00383d70056012c2fa807516ba014a03ac02b009614ec2eb86ff0e76120435a8075057a217441982db0f0e31fc065c0f50e9501d637f87430c8a2f7c1d08f57046500be0158087005e144c2908075015a2d9c05e8aec815b148428980870a8a02b40038a9f12ee279c574841d0e5e3b2c2a88181037501d6290802b010e01d4056c0bd0ee501d63b1802b010e151424485210a26032a017c02b010e00bc1488075015a001c095897c815b001c08980d080eb01d401580870522001c0939081024101d60158087052218a403a80bd09ae19842b590130372058203ac00702ae02b403a8082815b1bfc39e8711015a2c7c06f87fc815b02b415e402f805e0f5a0b0c545150100be01580870a8a18a401786bd1d8615446d486ff0e8e16bc39e88ef1e42001c0688b1f11d21ffc15a88e0805f1bfc39d8ebd0e7a23bc388802b010e1514240847d005e3b0c2a8872f0ee62c6c2d5842b03920ac4420415d8a8a208a015c02b1aad01de008807682a7012c212407780ee0342089cb1f0091037e37f873d0e222c7c2408173100902b62408173102100ae14f80df009610840154077a102012614784588057012c056802b084a001c0688c5702fa060c1c882e70bba093426585fb18fe15c4497873d0e861cec22a871f1fd6191435a872301660c44144848d0dca0e142aa83d68057012c21280ad01e642040038077072217742fd8c7f0e7a1d0c3fb88ef0c8a0b3411b804900f60724015907307ad02b606f823280ef05740898007009602b406880770bea17ec39e87430e3e19142b8845502a6057c173835b0d0e2b4c2128c5703062f7c20686de815b05740568237000e012c03d80d102c2146c6008fcd1a5505867bf85fb02be0f5c2648a3082bb037c5138113000e059c2be8c7f0896262a089c04b084a037c0038f7f0bf21cf4790823307ae03440af839117b22f7c0cc8113074221d20abc6ff0e7a10ec21c897082a71c4c31c41518c5a090c03285c907be15143ab856f0ec61c9206fc5710c5a090c06f876300ca15140a0c5c90b360f9c1ef856f012d037e30280ad0a9a10745e985b11b2a123c3e8849f2012037a056c00700960f5c21285d70282054204ec21f013902562a3809480eb18a403a409d878a1bb204ac095015901b604e806c82a31fdc0ff8c7f01a1050658f80d080bf139c195805f10e904d644988951122075c024412d8aaa0c6a095d081120100b61d9802c824f1204412412188fa2432084c3e1034901d61f08c5e8097012c00a807500963e3c0848cc702423e4c0d686c50f720dd435281c68243331c03a804b0be23e3c08481ad1f261b140b6834d0f720cec352826681b3381410d40b5874e10cc23e8a488097012c06085e50bf61d0c27e8cc705ce057c27f83d68097355c08480d900ea02d4090854f05c213440258127094e1f7c25184bf077604d2093c5f30ddd036605a8cc7070102d608480070182331c05a80db029e0b9c119815f0aa6159c11385790fee38da05acd57024e04242fa80d90c7212d405a40d98a96049c6638109000e01d406085d105ce057c2b885ff01de1cf43a1873b05a20f5c38f84fd1d7a09842ae84ef1abe187c79a819b06fa121416980d9079a16fc4394127998e355c090c3190ae1044612180b4821f0f2c7bd83d282130a7c03ac07506f2355c1198cc700ea03041eb82e70aaa1bfc6738743090a191468840f3800e0342025c2570096081a077c62920f1036658a873b1d7a15c4173886f02bd0326229844b15fd03066638064817f0cbc48740bd8a8a1a5a05bd03b0e82077404a8c22816b152c1c940af88622e72055c67500c9011602281c681371bec20f408d878615b2045c6690e6902163f787710f561e0c3e5837f0fc5020e1fc80af09b101f65ce844517c501de2ec815e80eb331c043405f86520cb443e4007853a001a015c02b008321042408a46805711fc23e883e800f017c0208195005639ac2e18cc71b56001c04682e880bf0a8c1528007005601040ca8cc7010e28a473584c70a963d246d58f8d05d6078c042807500be24dc4658c0f16da01dc700405f80fa017c41c8a23143a0534383405f8106094c02f88c503962302041c8d900be201a03ec9c9109a1aac47b4075810e28a44798ad515b6276c5718259147901061518041000e0b52020c0410155017e0a682f90da623bc23f84c320e501060158d570c520a8c043860301e600ac6ab82a3010e151403a80070c56010402f8a17143e20ec2218d3880bf017c03e80831012230c69c8d9f0e7a0cf43a34083829a07d446a81610a2610fc0878111178640545eb407d917a053446a808b08a1017e5428a7d109e144c0f0404187220a8c01580071aae01d4043862b00fa3dfc255825300be030415980410106026c69c851309921cf45198c8908c2117c1d980b70281026e04385450f36114c04587728107043c44f9015089901060438545029a23540208f8280fb020c4e0882713860534289807c8107021c2a286290106026c0a688491a721cf439d87470e223af42d7883d07c220fc0b987728137235403e844b0a262962041c0870a8a211c0a688d500822e1a03ac083054601d2041c2a30c820a8c0158d5701060c2454d408385460fcc151802b000e355c043862b0136017c06082b3021e02d4041885510ba) (ReplayFast.packedGroup 6 0x12043e040c7880e043c08c806519ce121469980c6823f001c01c80d3023d04a684688ba823f1a3c8488ba4823b093433e8f08822f0e4c1f087c9038a023468a4111800e0aa2085c0950095042600885fa8183091c3798d67018217ea077c4ab1aad03b616f8f8681cf15ac07340d98f7e036203ec9d700f903ae0848fe281d3004437f40e78c4a418c2a28d5c81bf17ec39e87430c6219140f880eb0b21024e01c80d30125028e24a804a812700445d24075877e00ac60040299aae004e014874d0026152c3a480df07961c342e880ef0052024c3d380a3004e007c8448117202e0b2433b81c300e9028e009854b0e92037c1c384a10e1a0d42049c09305420882049c0931e8e03a402585d10a96004c07786290706171c2698321203e1b2c003849502320b4408880a28127012c02880290e9a1aca033c06704e101be80584668027004c014881e8027004c014874c8027004c2a5862900de024c25440138a963d2400380e90ba218a4251838102c604a41a1859b07ce1f0c04b86d90ae604ac07380ed023a042c14f801281cf1f34472854b0c5204a42cd834307ce1f0c36c855101d20e046548f4902c612142e88065010e31b408f8ce70192039a094c4a30f861f72073ce111ca619b2037cb7f20a23baa014c54b0c5200a425c8763090d00a6074854b1a2a0f84073816f00de00a409487c30df904a62a58d1501d2039c037802907be18a42cd876319b101be2a585d10c5212ec0b3823d0606166a014c629097a0f7c014816d028203a42a58275060a0aa47a4812902c60b447e5806f1df905b62a5816d0c523c1425c85d10b763244378416d8a9603a43148d652116121c68a41418a9618a43bc817302da3e3c074854b0c5205040b6862920f505ce68a816d8a9603a425c83e102da05be073873682db152c0b683e1023a006c80b416d81d2012c47284b909d105060a0848682cf17442a580ef0c520f7c09541418122024c2c140e981d218a4825854b028103a6074904b08de1d02085c10b1df9058e0ef8f6f1935035e1df82e4819b033c066893e8177011c05d80d68073268401c41618f5e00cc341415d82aa365205bc211016d055e12681a71e11054e6468c8b0c3505460bd8cc6818305ec0604135848a187a096cce3136504ae0e9892b0c35049e2bc821f1d66140201cc039134904860328ec28163039450d8a0d0c76121436a80b08237178c1428ff51e2d04560c8804a821305ec02540f980ca3372074cd5701bf037c039854b0c520d0c2cc83c10fb9037e2a580df01cf34f47b18bf481bf19d426880bd0a961dba05ec3e11aad02b61ba8adc814730a43808598812b1b3c04a816e811319bc7a14077829a155a03acc631fd237c46fb814d01f101b61dd858080d70044761405382ce03542ac82c6808713bc7ba8043014611aa021c29705c500e64d98511135500be038811480571384003801902f600e401780d10086017c289852100d6359c3548d2f049a014c036847b153a2b9c5ad834b05b600ac59e406d90f6219421b834b10ed014e00c817b1ace3c843698a9f16aa21fc78782db00a500be02180d1007200640bd85f5005e1474289852100da2d7c5ab89eb0ee634bc21b834b168501b6032815d00da3dfc5aa887f049a40aa021c039003200bc28e807700ea144c03280ad00862d9a03bc02f02a21082036c15d13cd00e66ab801902f600e40688c570a3a367c11982f3010e00640af80438c52058408486610ad6135c0d990128073120401c80430a3a144c43180651186057446440438086017e1f28018808711f440a40398bae00640bd803900ca3b24265847d112500e60178521003205ec6cf8421055a057c05e8d56805f00640bd8c5701a100ae75e86b501cd006600c81528027004c1684019800e355c1eb8043007200bc008802b0096175c37f873d0e761c7c75e80d1029e0b9c2b8908118ae012422a818302fa01b4155826105961e7c0af801908fe1eec02f82330aaa33a43ca82991f8e051c1d78cae80bf0b2c20e80e88033175c49784cb02261bfc3a186450e7a1c7c388873b0ebe21d402f8647064e13141288019083a02240fc823280db1bfc3a385af0e7a23bc79085d700ee20fc2098874808700e40178011005603440a7908100921524021806d07ad010e130804280db1bfc3a385af0e7a23bc790806d00ef11fc15a8a4680db1bfc39d8ebd0bae20fc43a824f1a1e049c20584988087081c12b82c30e6201ec036801b023a010c250838b03e500e6003803908fa12040178011009603441eb8d5721021bfc024873d0e861c4438f864500ee0b9c2658bcb1fa604b4262841d046501de37f87430c8a0b2c295829100f608cc09a822508c500e60688077005e00ac008814f2102120423e82e707ae21043b287670bae0b6408d8c891d86190c09d8555007101de068802f0022037c62b817d00ee079c295848108fa0482093c6c905b22032090c3d710821d943b386c905b2046c0e78c891d863da41d9813b15a101de03b802e81bf00ac0a740539e5e2d6a017cd57005e037c029851d00eb220c23f8b3480a700ac06f80f300a613dc1198391029e17742fd873b1d7a1ad403a81138f7a11fc3b040df8096108402980070056120423e84f704660e440a780d10ece17742fd873b1d7a1ad403ac3d7171e09347ee874b19ae)) (q (ReplayFast.packedGroup 6 0x2142c48bfb209a0604045409f8b6a18540088065024e103a042c017006a1a2c00f8075010a022e2068cfc810b005c345801f00e601d41ad847f011610346b98d2d010a0902045c5cf0ba23acc0088128803f01cc1ad803500ea00f400b805d0ca612cc31e8d051ade13940458d79003e027c05485891b2e09045f8852b02c234d2054c5d10b9e2fec15c80111d6634d204fc35b09ee142c29285891b2d022e01a8d05002e01d46b784e500e60d6c01e805d0c9e1294187839d066501d61b98073802e17442e780350ba60ce400c807501b6022a038cc1f09ca30ba036c189019a316462781e918a900be10f806c803f00d40384017802e01cc1ee8d56802f365400f8c3f00e60d6c017803503120dcc6a88d09007a0174326864f1ee619646168d21002e34ec0b0852b048234cc6d0852d1afd005e68481891aa2185c30a81710fc202a404f8ceb041a31a43d28017024a333a00fcc3f00e60d6c01780350312185c307861509ee0dcc453803d00ba193c25280bf158e0d646bf801f061a03640a9841106620e7c634809f1f7a1f8410240d98ba6346205fcc3f005e105c30b860f0c2a04bc0a98c03034d01ce61f804f1b2900de19c8d6e805f00bc01a8c3f1b2a013c453834b02ba3424019835b00ba193c32c86170c1e185401b8073020a054a039c073097240946cd8419196101ce0c48d511ac6185c3078072806f06246a88d630c2e183c30a812f02a600dc03f80738616063c67540379a1206246a885d10c2e18541068c6903de00dc05f8902809f0edc30b860f0c2a1dcc0ca8fe5033e105c027812f02a500be0178035187e34240c48d511b2a3b5c0ca8073004215e469d80858a560582039cc3f1a12358c6cd8da10066051c1d9817280e306240e3402f806a06242da85b90c2e173c30a85b701b201c4039901f005e39fc1e88019010903660cb8189187e00d46848ed7007a33ac07f86530c7a03640e340ff80ba041c0c940d9831235446b182f503a2036469d8c69042e03fa0c7c2f5029d00f60c78c2f007a307a0cbc4b91aad00d60d08034827b0d6c19c40ff813e41c201ac0350346174c07f80db190903fe2e885cf0ba601d201ac1a3032e17442e785d3006a013403a8c14809b174c06d40358312174407f8035036a19e402680b903ce06a464f4035820e041407f835b0ba2173c2db8c7d18de31cc01a81b10366055403c905701e212e41e9819b190e144409e41b38696103434541b1802209541a580f0835306a435086510e3203fc65241a98ec616c42dc85cf045208ac179858902220a6c07f8107196a1bf464a41a38c2e183c30a8c3f1b2a068c0a986790172069e07f8cb0834730fc0828d94833709f4149819b18ed065e3b981a3032e30fa0d1c1a30ee606961b383631871068e3b98c2f032a35ba0d0c051033f17442d2419b9d8201720cbc193032b0dbc53641939ade06461b38d94831f00d40198cfc807f00fc7de418d86ce0d7c61a4169867235b2057c169015d06262e885cf0ba629840e2818901b601d46398c15020e32120c4c6170c1e18542e9818919d505762e7815c831330fc08080db02a504666c48c3f0ee61a341b08d708213178416f867281d71ba417c40b185b602c202fc01100bd03a611f862f09ae0872053cc97014d03660f782288193065c02540b59002164444a40ad9a7e0362053cd1319ae0ecc16d824d0b5e150432482f91ace3bfc09d816c8063098c5ba401b8756046200ac0150036181c13085d10be20c74791401b802a03cc053873d1e42006c07580b48037006c07980a70e7a3c84025817b1fc6291c00a84cf0ba217c4238826d1496092c30285cd080a3c8a00dc0f3014e1cf4790804b02f63f8c00a8d5708fa09b40098a4314b616a42cb83ce802b0054267801b0a8e01bc2f880ad014e1cf4790804b02f603cc136824b077a19d482582710ba200446ab84ab019211cc0c5853116de00c2064c01b1aae12ac267854700de17c405683bd0cea412c053873d1e42012c0bd80f304da092c13885d10022062c2988269006303a4018401b81e6029c39e8f21009605ec13884e10022006c69981a30386355c255803106b63aac6e78ea706f6312c7de8e1080630d6c65e8eab1b9e3ab4018839907a9029e00886ff014e04242ed88e2814f029c00885ff0dfe0d2c06440a78212176400885ff0dfe126a044c0a7011106160538faa82ef029c1004175814e3c4a0b9c0a7203505be053865e82db029c62e4167814e16820b1c0a708d9050605386668257029c3cc4119814e1a42089c0a70cc9043e0538f4281f306045358d6681d3308c33a40cd819a07b40f78d26819b33cc0f58cf6809b19e413c804c80eb0efc0088074818f16b434240c588522efa045c08b18f9029e089847d09021d9a035cc8118f6162c647404394d2314a013c0cd105a034c4054021878a127200dc01b0646006c21985688037123c21f801b119a006417383d702f6132c07c401b9aae019400980c7014e008400d8027080e031400c82e707ae05ec2aa8007204e03440248b8f07220fac074806b1f42339c29a8042814f355c009810f05ce0f5c1198555003205ec03280a309a6029c024800701a22e3c1c880e900d60d1c7d08ce700871cf43a1814702be089c38f84fd0085031e6ab8013066a0b9c1eb82330aaa031c051810f8ed2) (ReplayFast.packedGroup 6 0x1dca01ac24d05b61ab2019c389074900be025810b0cea062c05b402d8bc60b7c34981091fa21884016828680570b6c3548f211d7a1b4c0758cd680430cb43b9401f80be00aa00cc87916561204445401789e613740a0816700b20a0a007c6a91e423af436988530c41002609d810e8007002400c83770ba6036c0048019000606242e7860f0c2a167c0078017082e01e4035875d02aa198c03085d10786025c019811f1b4235442c58d88802f002400c801f06b6003c00181890c2e183c30a812f191e31f403581c3037a31d463b84f102a5003e00181890c2a183c2cd800f000600242e885b50b62173c6ca8cc3190a06f4287811e801f000c00485d10b6a16c42e780170042365400781bd0a1d008600181891145005e00181890c1e18542cd8017005e339400480a10b9e174c0018d970312352c6ca858909c61d8c02d85d106ea0f0c1bb80970066047c08681c30ce214fc010815b14e500ce00185b50b623db2017c0031b2e06246a58d950b120d6c6558057001204dc1ba83771ade36141d681770746022463240178012005c05285b10b6e10bc1bb828a802f000c0c4860f0c2a167c2d885b71b2e352c655842f097a36446c283b300ae051400d858b09ba04e41c38ac709ee26f2001c0090386000c00c8017001206242e886170b9e18542e98033006a04bc20b837706ea34246b88411131a2e740c08155121601840178662806b3654019c0030032005c004837706ea008401a81890c1e18542d185cf082200cc5d78cf70b1a340201ac1890c1e18542d180170b9e174c6a18d6d0b1a04b2019c5d10b9e10442728b9c8043062430786150b4617442e78d4b00423412001c019002e00240c485d10c1e173c30a80031a9634146ca837706ea168c010cd851ade16342728bfa8007174c06d86150312185c010820d0032005c2e8860f0b9e054c001890512260e4c1a581d48043173c00b8019001206242e886170c2a007c0198035009a31d463d84e5173a01f421a8393018a2fec1a5858d00423204102803e806b002430b860f0c2a054c03f8cc319d603f46584033801231f403f8cc319be03f4652401f80120dd400c4003831231d463d81ef000500663b98017001206242e886170c1e173c30a85d30386026410683bf009a035c63a8c7b03de06f400c8153008a124200cc6150312185c10685d10c1e173c0a98c7518f631f400184e503de248200bc00903860062004c009002e02f40194017802e1dcc01a836f0012013c00f40358ee6221461781a5187d00ce004801f8312268a00bcc390ba200dc0c887728013062400481c7002e007c3b985d106f60144824402f871e081200fc5d106b6007c3948017003e30d41ae8c38803f005c017801f15ee3612017c36b06c20d6c4428d6e803f174409e4009803e005c0c485d10b9e174c0048d471b1200e404f8035005e06040f48bfb1a62089c759829f159900be0c48017003e17442e780091b1206d430b86150ba601741028eb30126036c6404009831200bc00f85b90c2e174c0da803303ce002475983d9053e04fc14982bf007a354468481ef18d202ec3da80f6807b06242e885cf0ba6027c049803d01b631ea01ec5d10b9e174c2c68bfb1f7e036c63a400983ce01b401e80090ba2173c2e9811f18ea3cec02380dd19aa02e407d8c988013027c2e985d10b9e00e40c485b50c2a06045fd858d0b0e00246aa403d8312354468481e91a7500ce0da8189005e007c2e885cf0ba600f4759813f052601540498071006611a463a4071831211a463d403380660db42c6904c80ab062400b80551aa234246b18cb10066050c0b78da117e204646bf835b075205ca01ec1b50312005c00f86170c2a081402e8d511a1234ec01e835b02321dfc6d087f31afd00f60c4801f0c2e18540da820500ba00f4017405d8ba2173c04f81d4807b06242da86151aa2342402e8da10013087c004402f836a007c61f809f0b9e17440c48c27002e30d42c68bfb0fea174c01c86170c2a307c0388fbf0302083410283151d6630c409f8293075230ac60b8143021d007e017801f002e00f42858d891b4201cc0da8d0880e7174402e835b06c22c2a02ec0330ba6162c27185d1209a01740c08655173613b423b83da807b007c61f402f803e06246a8401f836a00bc0c4801f184e005c6a3836d09ee33dc26f8653035a12cc039402f8312007c00b8d470b0e142c6aa401f802e007c2c4858d0a16363200fc4f7003e005c01781ad06b6173c01e80738a5200ac292403d8c121a8411782f3022100d60da8d00805f17443b9818d06da05a200fc0170ba2007c3b9818d0e51007e00b8c350b1a30e42e7834b00f1005e0c485d10b9e00d400b807300ea007c6138c3900e2071c017850b069631042c4853917f500be01a8189002e01d400f8c2700e2071c2e885cf013e2fec2c4802f1881007e00b807300ea00d40c485d10b9e007c6a58cf71a8613940e3803d013e2fec04283451aae173c04f85e9031217440fe809d0ab23552042c1890d16104463d83b70ba634641ac403d8ec617442e7834b03563b14057401f806a06240e3801f00e60d6c01a8075007a005c02e86530966021427b850b011616246868d7309ca0064293408b869613dc1ad87630a5204cc5c84085803e01cc1ad803500ea00f400b85d10b9e174c01c868b013e))) (q (q (ReplayFast.packedGroup 6 0x1024021826e800301b40068059003a0004264824d0ac215642ef82db00121d2c04c80970da63fac20d803f00650036000824d00da0b6c77f8157005e1adc31d8f210daa359c17b8131001900d601080050d450076000824d1ad6060435786a909ea1ad43cb84f91dfe01b2005c3b70efe0d4c18f82c08003002c00085510ab2019c2ae80730a8a01ac00e803500e200fe0238d56806b13dc20b808e803b019c2a2872f01de0192005c0010ab21574014805d0aa2151c81d81c900161aa431b9073009e0074268874100d2342c037803500e201dc01f403589ee105c563400b82a2359a000c4f7001600d412686a9048e1ad40008efe806b00a46b3817b198e066434e400b8aba15642ef8551001600041238f510332223a000c5df0ac2000402c84fb033a00d43a582db0daa1d5417c8cd70276093425680f51e121aa424c841b08ae061201ac2db049a1adc324863b1e423fac3ac86d51ace3c240598cd705f205fc09d812b02ea12c41fd83fd095a125a005c2db049a047477f802f023618ec0a484850daa0bdc1128131095a002c0118be08017052c2cd8545116d00062ae85590aa200040058067010e0152005c02900ba336c0284001849a15642ef82db006a015c000800b051219ec31d81870daa18043d682f6806b15442ac855d00f600d403b82db049a15842ef80091dfe1d2c27d80e10132121404b86d31fd60fd4217409785f2027417b407b849a15742b085590bbe154403d8096813330ec04e8c3c80f700a416d80870efa01ea04bc2db012e026466d878100f5026616d87e900f5025e16d87ed00f7002450d4035806a2f144888cdb177900d60148087121d00ce126807105b615842ac85df0aa2025c01984f9050a00243ed80870eed00ce03885df05b6025c12685590aa200cc17b86d31e4209bc01a80d3010e240a01ac0d316f100ce03885df0ab2158416d809701320164004874b033a1324126855d044a027417c8c3b006a1b4c0a2817b1e4223bc7f5826f016600cc5e2891100f6298c22f8789018500ce2b080710bbe0b6c04b855901320164004874b013a30ec12682f90da63c8413784c91fd600d42a88033010e11e447e409d826e043a004c6490c761d6436a862305f2002417b40998992093416d85df050a1aec27e8502812f13241268d6b01f21aa427c8d40812b09343a987550eb23c8431d85af04de36ec3a540338766106c0a280b30e22060c0be845718a6125c18881630e09003626480950306025c0c082db049a178c04c8059001a0a2408e857b0d6e1aec2ac855d0c6a3fac27e822b0b66140c34f86a70c7a1394002905909da12b42058457090607dc0194099812a04ec126810f192e1d4c3aa8f210c760fb204bc3b31a261d4c3aa8f210c76032c784409585b6093466b8a0d18761d4c79082fe811f0d5c04780e8812727e40698940802311fc008402781aa009c16d806c811b02341ab407580f23fb2012c485004701e4260401d804a008c00e820903b6117201cc07500fa01e46ab401b8072006a001c0e70005024608b8002811b00e4492408b807206ba044c1fb0005021e1808002810b1f2400140839b26000a03fcf1d000501f6782800280f3189c00140778bda000a03ac5eb000501ce01c8ac880e300e4192406d8072053a035c0390f6101a601c87b680cf00e4565406580722b12030c03902b1017e01c895e80bb00e456c405b807224ea02ac03911d9014601c88f0809f00e451d4049800607ec04640478f9a000a020c0cf04fe009a008cd5704ca00e40018007008a004420b814f008e1f240258041009224fc03b8986809b000c3e4808f07c6122a025c00300721f240414047808a00440238049807201140a78f510721011e01c8007029e24fc16d80e5029a004c55f82810da9010601c814f0082262a022c2a1000500462408d5708ea2ca400180390c4e004437840419ea227f201ec5df0bc200c201cc2a7000500be12685e302c900b60638a0c803f0a043aa401b800e256a00cc3710ee500562248772802710f43b94011893e0062007c32b0ee5000e0018220800b14543b94003803e04546ab801f009605ec1eb85d700060c5c079400387ae007c002814f001e151c001801f000a053c14f804b02f6001c00980f3008e1aa475e8041002201a407683908023007c009800f0096025426885470ef603cc00f8013001e00140a78007053e012c0bd80470bea15043a38041049e3c6c35486370d6a3af4255802f08aa0d2c1348203090200b2007c005029e0a7c00f804b02f6019437f873d1e4203cc6b38390800b007c009800f00ca1bfc39e87430e761c7c3228ebd000a171c267869d003600445d18ba9026a0062002c2f3010e007c01c80150d8a0d34002834f007a15fc04880a280731a74119801b82420b7402280650dfe1d0c32284fd0e7a1c7c179808704fa16442c78775120e242400d84cd09de1b9c299401188ea02d2007c01f0026003c1cb801f009605ec2eb80110072120402480df1129003e06480f30bae004c06082db0d861b543aa82f91a26335c0a48551090a40ec3a084bf03923ad4025817b03162e3c00780ab14b602b4767401f803e1092023cd671fc6019a007c5d71ace003c5c7401f800e007c068404580ca339a001c003057500fe0018294807b000c5f64039966a037c47d40378a32) (ReplayFast.packedGroup 5 0x2200fc00100d9006e0068d57029602240254019803a00340a5801701a2022400f80210032006a010cbc1000201c200fc06d00022e7c21a8bc0803701b40008b9e8033179c12683f701ca360404d400983321bdc01080090829000600086da802f00a4006401385b63c240ab86a91d7a1ad46898cd70e9600041d9814502da005c6c78562801b001c022800d01aa004c00680d3003600644fe800d0026034c03680951a26000401c8ba28033006c009800d01a601b400f802301ea04040818397012a344c3a580a70c761b8436a82f70b12162c00c4023801a004c036801b1aae011c17c81790daa18ec01c806d01261844018401f9aae006c009800d01a601b403c8047010a013400f824d012a325c0588030803f01b43c68093000205e4078814901ea040c0118e450db2392a009c013003e011402d802f127d007e009827d0037009c0064013807e004c6ab804d00c200fc6ab803304fa003404280d51db6010402980cf102e009421a8fba8027003406a8033003e03946ab80470026006c012802c803f355c023800d12fe033c40b4013802a004c4bf401b9aae011c019827d01e200e400f801b135a265c01b80e5011a391a00dc0331aae011c01c801f001a014c01c814900562e1c00d402b84fa03c40a4802b02f201c2015c0e50055007e4da89a913260004072801f12b900ce0198045127d00ce0228e68805f11f449e897c801b001c00680d0805713dc0008037129a3932006c00d003b01141c8400d80da3c243548f210d6a1b4c006801d001a00ac21a8d5708fa011c5a2402b801a3c2479086d30d521ad41dc801d8e960b6c091400d801a3c2435486b51aae011c00e80e50e96088c44c401d9aae12ac78486a90d6a3af45be8b790f9e1d2c0ab85e319ae0b6c670801d01c6124c22b816b0225003678486b10a7a1aa435a824d08e2355c23b8047001a10542d383f70512238c00ecf090d521ad475e874b19ae344c07183b3030900362048d5700f23c2435486f9005601f42ea800d01ca107a006cd57008e238a005c14b0e5e0f846a48cd100910006000855d008a20d42a8800b0076018a005c001008a156418980070aba13dc2a8814b001a002c29b400d8aa2021c01480450002157400e8a13114a235c0028f4101a627ea005c54500150006003800d000215742ac85510a6e017c2a2802f0e5e022a017c00d0002156402f855d0a6e00762a2814b09ee1544005c00b0b31003601f8001000e003416d8559003a264c6ab80e5002600b414084850daa0be40a48022803b0004003800d0aba14dc27b814b0a8a1a02006c0010aba001c29b85590aa200ec27140098816)) (q (ReplayFast.packedGroup 2 0x600380008007001c00b8011001a00040af842500da03440018045000a161406880d308fa20ac0098886800b0ee443a8d4d072e003c12686db09d615440c0808708b10006068801d049a179c00c801b000200d400f83b880030074068800500da000401f8b7c800b006400d801d01a2034c00a8005049a) (ReplayFast.packedGroup 1 0x3680390002000c1ca8d57001a020c1f0807f008a345401e85c100ea024400586190c1a15142a883c7029202047c18c3b1385))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28092 : (runProg 6 (evenMask 217) (s28092,get4 s28092 0) p28092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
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
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h12 h23 h28 h30 h46 h64 h78 h79 h84 h92 h99 h102 h106 h108 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s28092 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4927 u78 78) u106 106),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1119,(R (R Z5472 u106 106) u127 127),Z1119,Z1119⟩,⟨(R u121 Z2123 121),Z5863,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6973,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z5008 u78 78) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1358,Z5578,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6150,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3489,Z7652,Z3489,Z3489⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5267 u102 102) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u92 Z1638 92),Z5673,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2635,Z6382,Z2635,Z2635⟩,Z3742⟩,⟨⟨Z882,(R Z5374 u106 106),Z882,Z882⟩,⟨Z1885,(R Z5762 u106 106),Z1885,Z1885⟩,⟨(R Z2876 u127 127),(R Z6668 u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4241⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4949 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z1175 71),Z5503,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2214 u35 35),Z5976,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7080 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5026 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5604 u102 102),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨Z2429,Z6192,Z2429,Z2429⟩,⟨Z3547,(R Z7808 u108 108),Z3547,Z3547⟩⟩,⟨⟨(R Z651 u79 79),Z5301,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1704 65),Z5703,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,(R Z6442 u116 116),Z2680,Z2680⟩,Z3806⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z5403,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u46 Z1935 46),(R Z5779 u106 106),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z2929 u116 116),(R Z6710 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩,Z4397⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4969 u78 78) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1225 84),(R Z5521 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2253,Z6026,Z2253,Z2253⟩,⟨Z3331,Z7204,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z424 65),(R Z5049 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1497,Z5629,Z1497,Z1497⟩,⟨(R (R Z2503 u108 108) u110 110),Z6252,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3591⟩,⟨⟨(R u7 Z720 7),Z5322,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5720 u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2770,Z6500,Z2770,Z2770⟩,Z3861⟩,⟨⟨(R u84 Z1008 84),Z5425,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2019 71),(R Z5806 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6818,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4520 u102 102)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4989 u78 78),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u121 Z1274 121),Z5551,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z6080,Z2310,Z2310⟩,⟨Z3385,(R Z7475 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z5224 u102 102),Z493,Z493⟩,⟨Z1569,(R Z5651 u127 127),Z1569,Z1569⟩,⟨Z2560,Z6328,Z2560,Z2560⟩,Z3660⟩,⟨⟨Z811,(R Z5352 u102 102),Z811,Z811⟩,⟨Z1831,(R Z5741 u102 102),Z1831,Z1831⟩,⟨Z2842,Z6592,Z2842,Z2842⟩,(R (R Z4079 u78 78) u102 102)⟩,⟨⟨Z1073,(R Z5453 u127 127),Z1073,Z1073⟩,⟨Z2073,Z5840,Z2073,Z2073⟩,⟨(R u57 Z3030 57),Z6892,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4936 u78 78) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1126,Z5483,Z1126,Z1126⟩,⟨(R u46 Z2141 46),(R Z5868 u127 127),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3195 126),(R Z6988 u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R (R Z5012 u78 78) u106 106),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R Z1365 u28 28),Z5582,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,Z6160,Z2404,Z2404⟩,⟨Z3501,(R Z7703 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5273 u106 106),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u92 Z1649 92),(R Z5686 u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u99 Z2656 99),(R Z6394 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3756⟩,⟨⟨(R u84 Z892 84),(R Z5378 u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1897,(R (R Z5767 u106 106) u127 127),Z1897,Z1897⟩,⟨Z2885,(R Z6682 u116 116),Z2885,Z2885⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4953 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u23 23),(R Z5508 u127 127),(R (R (R Z1203 u8 8) u20 20) u23 23),(R (R (R Z1203 u8 8) u20 20) u23 23)⟩,⟨(R u99 Z2233 99),Z5988,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u126 Z3304 126),(R Z7124 u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z5035 u78 78) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 (R Z1443 u76 76) 92),(R Z5610 u106 106),(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6216,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3563,(R Z7814 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z657,Z5305,Z657,Z657⟩,⟨Z1723,(R (R Z5708 u102 102) u106 106),Z1723,Z1723⟩,⟨(R Z2691 u20 20),Z6452,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3823⟩,⟨⟨(R u84 Z948 84),Z5409,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1981 7),(R Z5783 u106 106),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2941 57),Z6719,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4974 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1232,(R Z5533 u102 102),Z1232,Z1232⟩,⟨(R u12 Z2257 12),Z6036,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3339,(R (R Z7288 u108 108) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z436,(R (R Z5055 u78 78) u127 127),Z436,Z436⟩,⟨(R u126 Z1533 126),Z5639,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u57 Z2509 57),Z6276,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3608⟩,⟨⟨Z758,Z5332,Z758,Z758⟩,⟨(R u99 Z1797 99),(R Z5726 u102 102),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u126 Z2807 126),Z6516,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3866⟩,⟨⟨Z1023,Z5429,Z1023,Z1023⟩,⟨Z2030,(R Z5815 u127 127),Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R Z6861 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4993 u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1280 121),Z5559,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2344 u110 110),(R Z6094 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3422,Z7513,Z3422,Z3422⟩⟩,⟨⟨Z535,(R Z5236 u102 102),Z535,Z535⟩,⟨(R Z1600 u79 79),(R Z5658 u102 102),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6340,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3672⟩,⟨⟨(R u1 Z825 1),Z5356,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1835,(R Z5750 u102 102),Z1835,Z1835⟩,⟨(R Z2851 u23 23),Z6606,(R Z2851 u23 23),(R Z2851 u23 23)⟩,(R (R Z4084 u78 78) u106 106)⟩,⟨⟨Z1077,(R Z5460 u102 102),Z1077,Z1077⟩,⟨(R Z2077 u102 102),Z5850,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u57 Z3034 57),(R Z6897 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4940 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1161 71),Z5494,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z5872 u127 127),Z2151,Z2151⟩,⟨(R u126 Z3201 126),(R (R Z7032 u108 108) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5016 u78 78) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 Z1373 92),Z5589,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2413,Z6168,Z2413,Z2413⟩,⟨Z3517,(R Z7729 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z609,Z5282,Z609,Z609⟩,⟨(R u1 Z1668 1),Z5693,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2667,Z6404,Z2667,Z2667⟩,Z3776⟩,⟨⟨(R u84 Z903 84),Z5384,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1920 u102 102),(R Z5771 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6690 u108 108),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4345⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4960 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1209 84),Z5513,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2243,Z6006,Z2243,Z2243⟩,⟨Z3319,(R Z7159 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R Z5040 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5615 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2461,(R Z6226 u116 116),Z2461,Z2461⟩,⟨Z3569,(R (R Z7851 u108 108) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u46 Z665 46),(R Z5309 u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1734,(R (R Z5712 u102 102) u106 106),Z1734,Z1734⟩,⟨(R (R Z2740 u54 54) u61 61),Z6474,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3829⟩,⟨⟨(R Z969 u67 67),(R Z5414 u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u7 Z1993 7),(R (R Z5787 u106 106) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R Z6746 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4980 u78 78) u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1245 57),(R (R Z5541 u102 102) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2261 12),Z6048,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3353,(R Z7366 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z454 12),Z5209,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R Z1547 u78 78),Z5643,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2538 121),(R Z6288 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3614⟩,⟨⟨Z774,Z5340,Z774,Z774⟩,⟨(R u99 (R Z1813 u67 67) 99),(R (R Z5731 u102 102) u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2825,(R Z6526 u116 116),Z2825,Z2825⟩,Z3881⟩,⟨⟨(R Z1047 u23 23),Z5434,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2044,Z5826,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6880 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5000 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5566,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6108,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3433,(R Z7537 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5244,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5664 u106 106),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R Z2610 u116 116),Z6352,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3696⟩,⟨⟨(R u65 Z849 65),(R Z5365 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1843 u35 35),(R Z5754 u106 106),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨Z2857,(R Z6622 u116 116),Z2857,Z2857⟩,(R Z4116 u78 78)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5464 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2081,Z5855,Z2081,Z2081⟩,⟨(R u121 Z3059 121),Z6903,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4719 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4944 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1169 71),Z5499,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z5964,Z2196,Z2196⟩,⟨(R u126 Z3208 126),(R Z7051 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5020 u78 78) u106 106) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1386,(R (R Z5598 u102 102) u106 106),Z1386,Z1386⟩,⟨Z2425,Z6178,Z2425,Z2425⟩,⟨Z3524,(R Z7789 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z644,(R Z5291 u127 127),Z644,Z644⟩,⟨(R u65 Z1695 65),(R Z5697 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2672,Z6432,Z2672,Z2672⟩,Z3795⟩,⟨⟨Z915,Z5391,Z915,Z915⟩,⟨(R u46 Z1926 46),(R Z5775 u106 106),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R Z2925 u116 116),(R Z6700 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩,Z4372⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4964 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1220 84),Z5517,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u12 Z2249 12),(R Z6014 u108 108),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3324,(R Z7184 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z415 65),(R Z5044 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1484,(R Z5624 u127 127),Z1484,Z1484⟩,⟨Z2489,Z6236,Z2489,Z2489⟩,Z3575⟩,⟨⟨(R u7 Z713 7),Z5313,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R (R Z5716 u102 102) u106 106) u127 127),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2758,Z6484,Z2758,Z2758⟩,Z3854⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R Z5421 u106 106),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u71 Z2012 71),Z5799,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2953 121),(R Z6789 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4472 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4984 u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1253 57),(R Z5546 u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u46 Z2297 46),Z6058,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3373,(R Z7430 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),Z5220,(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,⟨Z1557,Z5647,Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z6304,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3619⟩,⟨⟨(R (R (R Z805 u76 76) u78 78) u79 79),Z5346,(R (R (R Z805 u76 76) u78 78) u79 79),(R (R (R Z805 u76 76) u78 78) u79 79)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z5736 u102 102),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2830,Z6572,Z2830,Z2830⟩,Z3886⟩,⟨⟨Z1064,Z5439,Z1064,Z1064⟩,⟨(R Z2054 u8 8),Z5832,(R Z2054 u8 8),(R Z2054 u8 8)⟩,⟨(R u57 Z3020 57),Z6887,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5004 u78 78) u102 102),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u92 Z1328 92),Z5574,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6124,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3446,(R Z7601 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u12 Z550 12),(R Z5257 u127 127),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5668 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2620,Z6360,Z2620,Z2620⟩,Z3716⟩,⟨⟨(R u65 Z856 65),(R Z5369 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R Z5758 u106 106),Z1857,Z1857⟩,⟨(R Z2872 u127 127),(R Z6658 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z4221⟩,⟨⟨Z1107,(R Z5468 u106 106),Z1107,Z1107⟩,⟨(R u57 Z2095 57),(R Z5859 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6928 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4922 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4929 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1123,Z5479,Z1123,Z1123⟩,⟨(R u121 Z2125 121),(R Z5865 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6976,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5009 u78 78) u102 102),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R Z1362 u28 28),Z5579,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2370 46),Z6152,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3491,(R Z7656 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z559 12),(R Z5268 u106 106),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1640,Z5676,Z1640,Z1640⟩,⟨(R Z2637 u35 35),Z6384,(R Z2637 u35 35),(R Z2637 u35 35)⟩,Z3747⟩,⟨⟨Z884,(R Z5375 u106 106),Z884,Z884⟩,⟨Z1888,(R Z5763 u106 106),Z1888,Z1888⟩,⟨(R Z2877 u127 127),Z6672,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4950 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1177,Z5504,Z1177,Z1177⟩,⟨(R u99 Z2226 99),Z5980,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7091 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5027 u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5607 u102 102) u127 127),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2432,Z6200,Z2432,Z2432⟩,⟨Z3548,(R Z7810 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z653,(R Z5302 u127 127),Z653,Z653⟩,⟨Z1712,(R Z5704 u127 127),Z1712,Z1712⟩,⟨Z2683,(R Z6444 u116 116),Z2683,Z2683⟩,Z3818⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z5405,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1937,(R Z5780 u106 106),Z1937,Z1937⟩,⟨(R Z2930 u116 116),(R Z6712 u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4399⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4971 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1226 84),(R Z5522 u106 106),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2254,Z6028,Z2254,Z2254⟩,⟨Z3333,Z7227,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5050 u78 78) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1498,(R Z5631 u127 127),Z1498,Z1498⟩,⟨(R Z2504 u110 110),Z6260,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3593⟩,⟨⟨(R u7 Z722 7),Z5323,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5722 u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2771,Z6502,Z2771,Z2771⟩,Z3862⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z5426,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5810 u127 127),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2958 121),(R Z6852 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4524 u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4990 u78 78) u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u121 Z1276 121),Z5556,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z6084,Z2332,Z2332⟩,⟨Z3386,(R Z7483 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z499 12),Z5227,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R Z1574 u23 23),(R Z5652 u127 127),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2564,Z6332,Z2564,Z2564⟩,Z3663⟩,⟨⟨(R u1 Z814 1),(R Z5353 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1832,(R Z5744 u102 102),Z1832,Z1832⟩,⟨(R Z2848 u23 23),(R Z6594 u116 116),(R Z2848 u23 23),(R Z2848 u23 23)⟩,(R (R Z4080 u78 78) u102 102)⟩,⟨⟨Z1074,(R (R Z5454 u102 102) u106 106),Z1074,Z1074⟩,⟨Z2074,Z5841,Z2074,Z2074⟩,⟨(R u57 Z3031 57),Z6893,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4937 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1127,Z5484,Z1127,Z1127⟩,⟨(R u46 Z2143 46),Z5869,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3197 126),Z7001,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5013 u78 78) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1366 u28 28),(R Z5583 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2407,(R Z6162 u116 116),Z2407,Z2407⟩,⟨Z3503,(R Z7723 u108 108),Z3503,Z3503⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5275 u106 106),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1656,Z5689,Z1656,Z1656⟩,⟨(R u99 Z2658 99),(R Z6396 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3757⟩,⟨⟨(R u84 Z894 84),(R Z5379 u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1911,(R Z5768 u106 106),Z1911,Z1911⟩,⟨Z2888,(R Z6684 u116 116),Z2888,Z2888⟩,(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4955 u78 78) u102 102),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z5510 u102 102),(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z2234,Z5994,Z2234,Z2234⟩,⟨(R u126 Z3305 126),(R Z7141 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z5036 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R Z5611 u106 106),Z1447,Z1447⟩,⟨Z2454,(R Z6218 u108 108),Z2454,Z2454⟩,⟨Z3564,(R (R Z7838 u108 108) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u46 Z659 46),(R Z5306 u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1724,(R (R Z5709 u102 102) u106 106),Z1724,Z1724⟩,⟨Z2719,Z6460,Z2719,Z2719⟩,Z3824⟩,⟨⟨(R u84 Z950 84),Z5410,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1986 7),(R Z5784 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),Z6720,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4976 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1235,(R Z5534 u102 102),Z1235,Z1235⟩,⟨(R u12 Z2258 12),Z6040,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3341,(R Z7289 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z443 12),(R (R Z5056 u78 78) u127 127),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u126 Z1535 126),Z5640,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2512 57),(R Z6280 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3609⟩,⟨⟨(R u12 Z764 12),Z5334,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u99 Z1799 99),(R Z5727 u102 102),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u126 Z2809 126),(R Z6518 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3868⟩,⟨⟨Z1032,(R Z5430 u127 127),Z1032,Z1032⟩,⟨Z2031,Z5819,Z2031,Z2031⟩,⟨(R u121 Z2963 121),(R Z6874 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4548 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4996 u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1288,Z5562,Z1288,Z1288⟩,⟨(R Z2345 u110 110),(R Z6096 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3425,(R Z7518 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5237 u106 106),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1602 u79 79) u127 127),(R Z5661 u102 102),(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6342 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u1 Z827 1),Z5361,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1836,(R (R Z5751 u102 102) u127 127),Z1836,Z1836⟩,⟨Z2852,Z6608,Z2852,Z2852⟩,(R Z4088 u78 78)⟩,⟨⟨Z1079,(R Z5461 u102 102),Z1079,Z1079⟩,⟨(R Z2078 u102 102),(R Z5851 u127 127),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3046 121),Z6898,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4941 u78 78) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1163 71),Z5495,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2154 46),Z5956,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 Z3203 126),(R Z7033 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5017 u78 78) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u92 Z1375 92),Z5590,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2415,Z6172,Z2415,Z2415⟩,⟨Z3519,(R Z7772 u108 108),Z3519,Z3519⟩⟩,⟨⟨Z621,Z5283,Z621,Z621⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5694,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2668,Z6408,Z2668,Z2668⟩,Z3780⟩,⟨⟨(R u84 Z904 84),Z5387,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1921 u102 102),(R Z5772 u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6692 u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4347⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4961 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1215 84),Z5514,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2245,Z6008,Z2245,Z2245⟩,⟨Z3320,(R Z7163 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5041 u78 78) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5616 u106 106) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,(R Z6228 u116 116),Z2463,Z2463⟩,Z3570⟩,⟨⟨(R u46 Z670 46),Z5310,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1735,(R (R Z5713 u102 102) u106 106),Z1735,Z1735⟩,⟨(R (R Z2741 u54 54) u61 61),Z6476,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3830⟩,⟨⟨(R u84 Z997 84),Z5415,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1997 7),(R (R Z5788 u106 106) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),Z6749,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4455⟩⟩,⟨⟨⟨Z87,(R (R Z4981 u78 78) u106 106),Z87,Z87⟩,⟨(R u57 Z1248 57),(R Z5542 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2262 12),Z6052,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3357,(R (R Z7393 u108 108) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z456 12),(R Z5212 u106 106),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1553,Z5644,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6292,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩,⟨⟨(R u12 Z777 12),(R Z5341 u102 102),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5732 u102 102),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2826,(R Z6528 u116 116),Z2826,Z2826⟩,Z3882⟩,⟨⟨(R Z1049 u23 23),Z5435,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2047,Z5828,Z2047,Z2047⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6884,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4565 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5001 u78 78) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1317 92),(R Z5571 u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6110,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3437,(R (R Z7562 u108 108) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5245,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1606,(R Z5665 u106 106),Z1606,Z1606⟩,⟨Z2611,Z6354,Z2611,Z2611⟩,Z3708⟩,⟨⟨(R u65 Z851 65),(R Z5366 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1845 99),(R Z5755 u106 106),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2858,Z6626,Z2858,Z2858⟩,Z4197⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5465 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2082 u102 102),(R Z5856 u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u121 Z3060 121),Z6905,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4720 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4945 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1171 71),Z5500,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2202,Z5968,Z2202,Z2202⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z7064 u108 108),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5021 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1393,(R Z5600 u102 102),Z1393,Z1393⟩,⟨Z2426,Z6184,Z2426,Z2426⟩,⟨Z3528,(R Z7791 u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z5296,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5699,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2674,(R Z6434 u108 108),Z2674,Z2674⟩,Z3799⟩,⟨⟨Z917,Z5395,Z917,Z917⟩,⟨Z1928,(R Z5776 u106 106),Z1928,Z1928⟩,⟨(R Z2926 u116 116),(R Z6702 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4380 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4965 u78 78) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1221 84),Z5518,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2250,(R Z6016 u108 108),Z2250,Z2250⟩,⟨Z3325,(R Z7198 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),(R Z5045 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1487,Z5625,Z1487,Z1487⟩,⟨Z2500,Z6240,Z2500,Z2500⟩,Z3577⟩,⟨⟨(R u7 Z714 7),Z5314,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5717 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2761,(R Z6486 u116 116),Z2761,Z2761⟩,Z3858⟩,⟨⟨(R u84 Z1002 84),Z5422,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2013 71),Z5800,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2954 121),(R Z6791 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4513 u102 102) u106 106)⟩⟩,⟨⟨⟨Z141,(R Z4985 u78 78),Z141,Z141⟩,⟨(R u121 Z1268 121),(R Z5548 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u46 Z2299 46),Z6060,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3375,(R Z7440 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R Z5221 u127 127),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,⟨Z1560,Z5648,Z1560,Z1560⟩,⟨(R u121 Z2548 121),Z6308,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u79 79),Z5347,(R (R (R Z806 u76 76) u78 78) u79 79),(R (R (R Z806 u76 76) u78 78) u79 79)⟩,⟨Z1818,(R (R Z5737 u102 102) u127 127),Z1818,Z1818⟩,⟨Z2833,Z6580,Z2833,Z2833⟩,(R Z4056 u78 78)⟩,⟨⟨Z1067,Z5441,Z1067,Z1067⟩,⟨(R Z2055 u8 8),(R Z5834 u127 127),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4609⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z5005 u78 78) u102 102),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1339,Z5575,Z1339,Z1339⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6126,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3469,(R Z7603 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z5258 u102 102) u106 106),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5669 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2626,Z6368,Z2626,Z2626⟩,Z3718⟩,⟨⟨Z864,(R Z5370 u102 102),Z864,Z864⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5759 u106 106),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2873 u127 127),(R Z6660 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4224⟩,⟨⟨Z1108,(R Z5469 u106 106),Z1108,Z1108⟩,⟨(R u57 Z2097 57),Z5860,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6942 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4923 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4932 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1124,(R Z5480 u127 127),Z1124,Z1124⟩,⟨(R u121 Z2126 121),Z5866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6978 u108 108),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5010 u78 78) u102 102),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1363 u28 28),(R Z5580 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,(R Z6154 u108 108),Z2401,Z2401⟩,⟨Z3498,(R (R Z7683 u108 108) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z561 12),(R Z5270 u106 106),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u92 Z1644 92),Z5678,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u99 Z2651 99),(R Z6386 u108 108),(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3752⟩,⟨⟨(R Z885 u20 20),(R Z5376 u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1893,(R Z5765 u106 106),Z1893,Z1893⟩,⟨Z2878,(R Z6674 u108 108),Z2878,Z2878⟩,(R Z4276 u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4951 u78 78) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1182,(R Z5505 u127 127),Z1182,Z1182⟩,⟨(R u99 Z2230 99),Z5984,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u126 Z3301 126),(R Z7103 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z5032 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5608 u106 106),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6202,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3550,(R Z7812 u108 108),Z3550,Z3550⟩⟩,⟨⟨Z654,Z5303,Z654,Z654⟩,⟨Z1715,Z5705,Z1715,Z1715⟩,⟨(R Z2689 u20 20),Z6448,(R Z2689 u20 20),(R Z2689 u20 20)⟩,Z3821⟩,⟨⟨(R Z943 u23 23),Z5406,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1947 u54 54),(R Z5781 u106 106),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u57 Z2939 57),Z6713,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4405⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4972 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1227 84),Z5524,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u12 Z2255 12),Z6030,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3335,(R Z7261 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z428 65),(R Z5052 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,Z5632,Z1499,Z1499⟩,⟨(R (R Z2506 u108 108) u110 110),Z6264,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3594⟩,⟨⟨(R u7 Z723 7),Z5328,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 Z1793 99),(R (R Z5724 u102 102) u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R u126 Z2800 126),Z6512,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3863⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),Z5427,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5811,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2960 121),Z6858,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4991 u78 78) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1277 121),Z5557,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,(R Z6086 u108 108),Z2336,Z2336⟩,⟨Z3388,(R (R Z7484 u108 108) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z503 12),Z5231,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1579 u23 23),(R (R Z5653 u102 102) u106 106),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2576,(R Z6334 u108 108),Z2576,Z2576⟩,Z3665⟩,⟨⟨(R u1 Z817 1),Z5354,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,(R Z5745 u102 102),Z1833,Z1833⟩,⟨(R Z2849 u23 23),(R Z6596 u116 116),(R Z2849 u23 23),(R Z2849 u23 23)⟩,(R (R Z4081 u78 78) u106 106)⟩,⟨⟨Z1075,(R Z5458 u102 102),Z1075,Z1075⟩,⟨Z2075,(R Z5842 u127 127),Z2075,Z2075⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4648 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4938 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1128,Z5485,Z1128,Z1128⟩,⟨(R u46 Z2147 46),(R Z5870 u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3199 126),(R Z7005 u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5014 u78 78) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1370 92),(R Z5586 u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2409,(R Z6164 u116 116),Z2409,Z2409⟩,⟨Z3505,(R Z7727 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5276 u106 106) u127 127),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨(R u99 Z2659 99),Z6398,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3763⟩,⟨⟨Z897,(R Z5380 u106 106),Z897,Z897⟩,⟨Z1914,(R Z5769 u106 106),Z1914,Z1914⟩,⟨Z2897,Z6686,Z2897,Z2897⟩,(R Z4332 u106 106)⟩⟩,⟨⟨⟨Z35,(R (R Z4956 u78 78) u106 106),Z35,Z35⟩,⟨(R (R Z1206 u8 8) u23 23),(R Z5511 u106 106),(R (R Z1206 u8 8) u23 23),(R (R Z1206 u8 8) u23 23)⟩,⟨(R u99 Z2235 99),Z5996,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u126 Z3306 126),(R Z7143 u116 116),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z387,(R Z5037 u78 78),Z387,Z387⟩,⟨Z1461,(R Z5613 u106 106),Z1461,Z1461⟩,⟨(R u46 Z2458 46),(R Z6220 u108 108),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3566,(R (R Z7844 u108 108) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u46 Z661 46),Z5307,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1726,(R (R Z5710 u102 102) u106 106),Z1726,Z1726⟩,⟨Z2735,Z6462,Z2735,Z2735⟩,Z3825⟩,⟨⟨(R u84 Z952 84),(R Z5411 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1987 7),(R (R Z5785 u106 106) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6733,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4977 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1239 57),(R Z5535 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2259,Z6044,Z2259,Z2259⟩,⟨Z3351,(R Z7292 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z452 12),(R Z5198 u106 106),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u126 Z1541 126),Z5641,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),Z6284,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3610⟩,⟨⟨(R u12 Z770 12),Z5336,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u99 Z1805 99),(R Z5729 u102 102),(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u126 Z2813 126),(R Z6520 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3875⟩,⟨⟨(R Z1044 u23 23),(R Z5432 u102 102),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2041,Z5820,Z2041,Z2041⟩,⟨(R u121 Z2964 121),(R Z6876 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4552 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4997 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5563,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2346 u110 110),Z6100,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3427,Z7531,Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),Z5241,(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R (R Z1603 u79 79) u127 127),(R (R Z5662 u102 102) u127 127),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨(R Z2607 u116 116),(R Z6344 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3691⟩,⟨⟨(R u65 Z840 65),(R Z5362 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1837,(R (R Z5752 u102 102) u127 127),Z1837,Z1837⟩,⟨Z2854,Z6610,Z2854,Z2854⟩,(R Z4092 u78 78)⟩,⟨⟨Z1082,(R Z5462 u102 102),Z1082,Z1082⟩,⟨(R Z2079 u102 102),(R Z5852 u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u121 Z3047 121),(R Z6899 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4709⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4942 u78 78) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1165 71),Z5496,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2160 u58 58),Z5958,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3204 126),Z7038,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5018 u78 78) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u92 Z1377 92),Z5591,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2418,Z6174,Z2418,Z2418⟩,⟨Z3521,(R Z7774 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z623,Z5286,Z623,Z623⟩,⟨(R u65 Z1692 65),Z5695,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,Z6416,Z2669,Z2669⟩,Z3783⟩,⟨⟨(R u84 Z905 84),Z5388,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1923,(R (R Z5773 u106 106) u127 127),Z1923,Z1923⟩,⟨Z2907,(R (R Z6694 u108 108) u116 116),Z2907,Z2907⟩,Z4355⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4962 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1217,Z5515,Z1217,Z1217⟩,⟨(R u12 Z2246 12),Z6010,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3321,(R Z7169 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R Z5042 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5619,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2467 46),Z6230,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3572⟩,⟨⟨(R u7 Z707 7),(R Z5311 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1741,(R (R Z5714 u102 102) u106 106),Z1741,Z1741⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6478 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3833⟩,⟨⟨(R u92 (R u84 Z998 84) 92),(R Z5416 u127 127),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2007 71),Z5793,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2951 121),(R Z6760 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4456⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4982 u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5543 u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2295,Z6054,Z2295,Z2295⟩,⟨Z3359,(R Z7407 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z459,Z5214,Z459,Z459⟩,⟨Z1554,Z5645,Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6294,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨(R Z782 u8 8),Z5344,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z5733 u102 102),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨Z2827,Z6530,Z2827,Z2827⟩,Z3883⟩,⟨⟨Z1053,Z5437,Z1053,Z1053⟩,⟨(R Z2052 u8 8),Z5829,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3018,Z6885,Z3018,Z3018⟩,(R Z4567 u106 106)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5002 u78 78) u102 102) u106 106),Z247,Z247⟩,⟨(R u92 Z1325 92),Z5572,(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6114,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3439,(R Z7563 u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z547 12),(R Z5246 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1614,(R Z5666 u106 106),Z1614,Z1614⟩,⟨(R Z2612 u116 116),Z6356,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3713⟩,⟨⟨(R u65 Z853 65),(R Z5367 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1848 99),(R Z5756 u106 106),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2863,Z6628,Z2863,Z2863⟩,(R Z4213 u106 106)⟩,⟨⟨Z1103,(R Z5466 u106 106),Z1103,Z1103⟩,⟨Z2083,Z5857,Z2083,Z2083⟩,⟨Z3071,Z6906,Z3071,Z3071⟩,Z4721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4946 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1172 71),Z5501,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,Z5972,Z2212,Z2212⟩,⟨Z3231,Z7073,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z363 71),(R Z5022 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5601 u102 102),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2427,Z6188,Z2427,Z2427⟩,⟨Z3545,(R (R Z7792 u108 108) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z5299,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5700,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2677,(R Z6436 u108 108),Z2677,Z2677⟩,Z3800⟩,⟨⟨Z932,(R Z5396 u127 127),Z932,Z932⟩,⟨(R u46 Z1929 46),(R Z5777 u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R Z2927 u116 116),(R Z6704 u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4392⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4966 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1222,Z5519,Z1222,Z1222⟩,⟨(R u12 Z2251 12),Z6020,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3326,(R Z7200 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5046 u78 78) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1495,Z5626,Z1495,Z1495⟩,⟨(R (R Z2501 u108 108) u110 110),Z6244,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3579⟩,⟨⟨(R u7 Z716 7),(R Z5316 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u102 102),(R Z5718 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2766,(R Z6488 u116 116),Z2766,Z2766⟩,Z3859⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),Z5423,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5804,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2955 121),Z6794,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4515 u102 102) u106 106)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4986 u78 78),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u121 Z1270 121),(R Z5549 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2304 46),Z6068,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3382,(R Z7457 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z5222,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1563,(R Z5649 u127 127),Z1563,Z1563⟩,⟨(R u121 Z2550 121),Z6316,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3633⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u79 79),Z5348,(R (R (R Z807 u76 76) u78 78) u79 79),(R (R (R Z807 u76 76) u78 78) u79 79)⟩,⟨Z1829,(R Z5738 u102 102),Z1829,Z1829⟩,⟨Z2836,Z6584,Z2836,Z2836⟩,(R Z4060 u78 78)⟩,⟨⟨Z1070,(R Z5442 u127 127),Z1070,Z1070⟩,⟨Z2061,(R Z5836 u127 127),Z2061,Z2061⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4624⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z5006 u78 78) u102 102),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1341,(R Z5576 u127 127),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6138,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3472,(R (R Z7628 u108 108) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u12 Z553 12),(R Z5259 u102 102),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5670 u106 106),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2631,Z6370,Z2631,Z2631⟩,Z3719⟩,⟨⟨Z873,(R (R Z5372 u102 102) u127 127),Z873,Z873⟩,⟨Z1871,(R (R Z5760 u106 106) u127 127),Z1871,Z1871⟩,⟨Z2874,Z6664,Z2874,Z2874⟩,Z4229⟩,⟨⟨Z1110,(R Z5470 u106 106),Z1110,Z1110⟩,⟨(R u57 Z2100 57),(R Z5861 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6950,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4925 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4935 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1125,Z5482,Z1125,Z1125⟩,⟨(R u121 Z2128 121),(R Z5867 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6983,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5011 u78 78) u102 102) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1364 u28 28),Z5581,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2402,Z6158,Z2402,Z2402⟩,⟨Z3500,(R Z7701 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z564 12),(R Z5272 u106 106),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1646,(R Z5679 u127 127),Z1646,Z1646⟩,⟨(R u99 Z2655 99),Z6392,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3754⟩,⟨⟨(R Z887 u20 20),(R Z5377 u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1895,(R Z5766 u106 106),Z1895,Z1895⟩,⟨Z2884,Z6680,Z2884,Z2884⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4952 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1197,(R Z5507 u127 127),Z1197,Z1197⟩,⟨(R u99 Z2232 99),Z5986,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u126 Z3302 126),(R Z7114 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5034 u78 78),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5609 u106 106),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6212,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3551,(R (R Z7813 u108 108) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u46 Z656 46),Z5304,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1720,(R Z5707 u127 127),Z1720,Z1720⟩,⟨(R Z2690 u20 20),Z6450,(R Z2690 u20 20),(R Z2690 u20 20)⟩,Z3822⟩,⟨⟨(R u84 Z947 84),(R Z5407 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1977,(R (R Z5782 u106 106) u127 127),Z1977,Z1977⟩,⟨(R u57 Z2940 57),Z6717,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4407⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4973 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1228,(R (R Z5532 u102 102) u106 106),Z1228,Z1228⟩,⟨Z2256,Z6032,Z2256,Z2256⟩,⟨Z3337,(R Z7263 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),(R Z5054 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1530 126),(R Z5637 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2507,Z6272,Z2507,Z2507⟩,Z3596⟩,⟨⟨(R u7 Z725 7),(R Z5330 u106 106),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 Z1794 99),(R Z5725 u102 102),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u126 Z2803 126),Z6514,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3864⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5428,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2023 71),Z5814,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6859 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4529 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4992 u78 78) u106 106),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5558 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2342 u110 110),Z6092,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3390,(R Z7508 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z519,(R Z5234 u127 127),Z519,Z519⟩,⟨Z1590,(R Z5656 u102 102),Z1590,Z1590⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6336 u108 108),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3670⟩,⟨⟨(R u1 Z823 1),Z5355,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,(R (R Z5746 u102 102) u127 127),Z1834,Z1834⟩,⟨(R Z2850 u23 23),Z6600,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R (R Z4083 u78 78) u106 106)⟩,⟨⟨Z1076,(R Z5459 u102 102),Z1076,Z1076⟩,⟨Z2076,Z5848,Z2076,Z2076⟩,⟨(R u57 Z3033 57),Z6896,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4939 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1158 71),(R Z5487 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2149 46),(R Z5871 u127 127),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3200 126),(R Z7007 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5015 u78 78) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 Z1372 92),(R Z5588 u106 106),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2411,Z6166,Z2411,Z2411⟩,⟨Z3506,(R (R Z7728 u108 108) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z599,Z5279,Z599,Z599⟩,⟨(R u1 Z1666 1),(R Z5692 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),Z6400,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3775⟩,⟨⟨(R u84 Z901 84),(R (R Z5381 u106 106) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1919 u102 102),(R Z5770 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6688,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4959 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z5512,(R (R (R Z1207 u8 8) u20 20) u23 23),(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨(R Z2238 u108 108),Z5998,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3318,(R Z7148 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R Z5039 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1464,(R Z5614 u106 106),Z1464,Z1464⟩,⟨Z2459,Z6224,Z2459,Z2459⟩,⟨Z3568,(R Z7845 u108 108),Z3568,Z3568⟩⟩,⟨⟨Z663,Z5308,Z663,Z663⟩,⟨Z1729,(R (R Z5711 u102 102) u106 106),Z1729,Z1729⟩,⟨Z2738,Z6472,Z2738,Z2738⟩,Z3826⟩,⟨⟨Z961,Z5412,Z961,Z961⟩,⟨(R u7 Z1992 7),(R Z5786 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6744 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4437⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4978 u78 78) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1242 57),(R Z5536 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u12 Z2260 12),Z6046,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3352,(R Z7303 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z453 12),Z5208,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 Z1544 126),(R Z5642 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),(R Z6286 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨(R u12 Z771 12),Z5337,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u99 Z1808 99),(R Z5730 u102 102),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u126 Z2816 126),Z6524,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3880⟩,⟨⟨(R Z1046 u23 23),(R Z5433 u106 106),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2042,(R Z5822 u127 127),Z2042,Z2042⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6879 u108 108) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4553 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4999 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5565 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6102,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3428,(R Z7535 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z5243,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5663 u106 106),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2608 u116 116),Z6348,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3694⟩,⟨⟨(R u65 Z843 65),(R (R Z5363 u102 102) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1838,(R Z5753 u106 106),Z1838,Z1838⟩,⟨Z2855,(R Z6614 u108 108),Z2855,Z2855⟩,(R Z4096 u78 78)⟩,⟨⟨Z1088,(R (R Z5463 u102 102) u127 127),Z1088,Z1088⟩,⟨(R Z2080 u102 102),Z5854,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z3058 121),Z6900,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4943 u78 78),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1167 71),(R Z5498 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,Z5962,Z2189,Z2189⟩,⟨(R u126 Z3206 126),(R Z7049 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R Z5019 u78 78) u106 106),(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨Z1384,(R Z5597 u127 127),Z1384,Z1384⟩,⟨Z2423,Z6176,Z2423,Z2423⟩,⟨Z3522,(R Z7787 u108 108),Z3522,Z3522⟩⟩,⟨⟨Z625,Z5290,Z625,Z625⟩,⟨(R u65 Z1694 65),Z5696,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,Z6428,Z2671,Z2671⟩,Z3789⟩,⟨⟨(R u84 Z906 84),(R Z5389 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1925,(R Z5774 u106 106),Z1925,Z1925⟩,⟨Z2914,(R Z6698 u108 108),Z2914,Z2914⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4963 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1219 84),Z5516,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2248,Z6012,Z2248,Z2248⟩,⟨Z3322,(R Z7172 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z405 1),(R Z5043 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1475,Z5623,Z1475,Z1475⟩,⟨Z2488,Z6232,Z2488,Z2488⟩,Z3574⟩,⟨⟨(R u7 Z710 7),(R Z5312 u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,(R (R Z5715 u102 102) u106 106),Z1754,Z1754⟩,⟨Z2757,(R Z6480 u108 108),Z2757,Z2757⟩,Z3835⟩,⟨⟨(R u84 Z999 84),(R Z5420 u102 102),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5796,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R u121 Z2952 121),(R Z6762 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4460⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4983 u78 78),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5545 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u46 Z2296 46),Z6056,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3372,(R Z7419 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z5218,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1556,(R Z5646 u127 127),Z1556,Z1556⟩,⟨(R u121 Z2544 121),Z6300,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3617⟩,⟨⟨Z804,Z5345,Z804,Z804⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5735 u102 102),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2828,Z6532,Z2828,Z2828⟩,Z3885⟩,⟨⟨Z1058,Z5438,Z1058,Z1058⟩,⟨(R Z2053 u8 8),(R Z5831 u127 127),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R u57 Z3019 57),Z6886,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4571 u106 106)⟩⟩,⟨⟨⟨Z267,(R (R Z5003 u78 78) u102 102),Z267,Z267⟩,⟨(R u92 Z1326 92),Z5573,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6118,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3443,Z7597,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z548 12),(R Z5248 u106 106),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5667 u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6358,Z2613,Z2613⟩,Z3715⟩,⟨⟨(R u65 Z854 65),(R Z5368 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1851 99),(R Z5757 u106 106),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2864,Z6656,Z2864,Z2864⟩,Z4217⟩,⟨⟨Z1105,(R Z5467 u106 106),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z5858,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3079,Z6920,Z3079,Z3079⟩,(R Z4921 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4947 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1174 71),(R Z5502 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2213 u35 35),Z5974,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7078 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z5023 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5603 u102 102),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2428,Z6190,Z2428,Z2428⟩,⟨Z3546,(R Z7793 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z5300,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5702,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2678,Z6440,Z2678,Z2678⟩,Z3803⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z5397,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1931,(R (R Z5778 u106 106) u127 127),Z1931,Z1931⟩,⟨Z2928,Z6708,Z2928,Z2928⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4968 u78 78) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1224,(R Z5520 u127 127),Z1224,Z1224⟩,⟨(R u12 Z2252 12),(R Z6022 u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3327,Z7203,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z422 65),(R Z5048 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1496,Z5628,Z1496,Z1496⟩,⟨(R (R Z2502 u108 108) u110 110),Z6248,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3589⟩,⟨⟨(R u7 Z719 7),(R Z5317 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u106 106),(R Z5719 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2767,Z6492,Z2767,Z2767⟩,Z3860⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z5424,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u71 Z2018 71),Z5805,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),Z6795,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4516 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4987 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u121 Z1271 121),(R (R Z5550 u106 106) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2308,Z6070,Z2308,Z2308⟩,⟨Z3384,(R Z7464 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),Z5223,(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,⟨Z1566,Z5650,Z1566,Z1566⟩,⟨(R u121 Z2551 121),Z6318,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3635⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5349,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1830,(R Z5740 u102 102),Z1830,Z1830⟩,⟨Z2839,(R Z6588 u108 108),Z2839,Z2839⟩,(R (R Z4077 u78 78) u102 102)⟩,⟨⟨Z1072,(R Z5444 u106 106),Z1072,Z1072⟩,⟨Z2064,(R Z5837 u127 127),Z2064,Z2064⟩,⟨(R u57 Z3029 57),Z6890,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4633⟩⟩,⟨⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5007 u78 78) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1355,Z5577,Z1355,Z1355⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6148,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3488,(R Z7639 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u12 Z555 12),(R Z5260 u102 102),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u92 Z1637 92),(R (R Z5671 u106 106) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2634 u35 35),Z6380,(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3722⟩,⟨⟨Z881,(R Z5373 u106 106),Z881,Z881⟩,⟨Z1879,(R Z5761 u106 106),Z1879,Z1879⟩,⟨(R Z2875 u127 127),(R Z6666 u116 116),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4240⟩,⟨⟨Z1116,(R Z5471 u106 106),Z1116,Z1116⟩,⟨(R u121 Z2121 121),(R Z5862 u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6955 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R Z4926 u78 78) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28092 ok28092)
