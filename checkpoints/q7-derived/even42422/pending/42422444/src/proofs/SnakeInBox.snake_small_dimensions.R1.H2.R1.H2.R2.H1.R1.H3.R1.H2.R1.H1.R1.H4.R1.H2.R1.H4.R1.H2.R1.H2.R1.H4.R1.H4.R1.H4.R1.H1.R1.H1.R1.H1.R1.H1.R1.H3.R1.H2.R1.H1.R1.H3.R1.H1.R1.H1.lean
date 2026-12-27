import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32396 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7084324429206577840156) (lf 155653) (lf 155653)) (node (lf 12013854883) (lf 1103472077786349576) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 882786897804951572) (lf 7449731147) (lf 7449731147)) (lf 16040943791)) (node (node (lf 1302673) (lf 1867876) (lf 1302673) (lf 1302673)) (node (lf 4228259887) (lf 1103489671583268896) (lf 4228259887) (lf 4228259887)) (node (lf 188022797254726) (lf 118758262505508) (lf 188022797254726) (lf 188022797254726)) (lf 140204310388959)) (node (node (lf 10671546515) (lf 9150638997438796218412) (lf 10671546515) (lf 10671546515)) (node (lf 4362592287) (lf 1103496271203270726) (lf 4362592287) (lf 4362592287)) (node (lf 140202699612319) (lf 972886383914434622) (lf 140202699612319) (lf 140202699612319)) (lf 3326247)) (node (node (lf 121506572181645) (lf 128657491050586) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 882780300735184904) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 61029942616103) (lf 3440993))) (node (node (node (lf 2483101701) (lf 119857237147676) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642884) (lf 101164466003980) (lf 125355869642884) (lf 125355869642884)) (node (lf 53331750363153) (lf 8191210135125922136086) (lf 53331750363153) (lf 53331750363153)) (lf 1007715)) (node (node (lf 5436088337) (lf 136354072559706) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 1103503965503078436) (lf 16040452263) (lf 16040452263)) (node (lf 52232909840411) (lf 891803992664358950) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 14564139157) (lf 8486457142587358347328) (lf 14564139157) (lf 14564139157)) (node (lf 1441187619047604256) (lf 16443441256) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212113) (lf 8191264204709729747014) (lf 123710025212113) (lf 123710025212113)) (lf 3506485)) (node (node (lf 6375596055) (lf 139654620758136) (lf 6375596055) (lf 6375596055)) (node (lf 126457663250626) (lf 6272559594774731063308) (lf 126457663250626) (lf 126457663250626)) (lf 1071983720075411622) (lf 3539307))) (node (node (node (lf 13221666949) (lf 9150638988642703196188) (lf 13221666949) (lf 13221666949)) (node (lf 129204227498147) (lf 1103489670777962516) (lf 129204227498147) (lf 129204227498147)) (node (lf 745555) (lf 999900282681540634) (lf 745555) (lf 745555)) (lf 2007269)) (node (node (lf 5570207763) (lf 139654620758136) (lf 5570207763) (lf 5570207763)) (node (lf 1466531) (lf 134702523826218) (lf 1466531) (lf 1466531)) (node (lf 999920078253801626) (lf 882809992917844030) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260685)) (node (node (lf 87421711769747) (lf 9371999937318829768768) (lf 87421711769747) (lf 87421711769747)) (node (lf 1597507) (lf 675614717875765256) (lf 1597507) (lf 1597507)) (lf 6778806339) (lf 3211591)) (node (node (lf 10625612834976808796176) (lf 9150639019429028773972) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 110514274869385) (lf 7231817308207136849932) (lf 110514274869385) (lf 110514274869385)) (lf 109412288176133265261609034) (lf 3424633))) (node (node (node (lf 1206988890464952324) (lf 125357211287616) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 97318390292645) (lf 1103490770423824406) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531274456545656852) (lf 882793494874718240) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 1040507)) (node (node (lf 1946329093) (lf 8043735273822407524396) (lf 1946329093) (lf 1946329093)) (node (lf 12819259547) (lf 134705074077790) (lf 12819259547) (lf 12819259547)) (node (lf 1008927827197329564) (lf 1071965575314260038) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3326235)) (node (node (lf 51129505521685) (lf 8634085142770878251080) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235375299) (lf 855785093397463048) (lf 15235375299) (lf 15235375299)) (lf 59930430971973) (lf 3293521)) (node (node (lf 123708011454621) (lf 8634103170363527299168) (lf 123708011454621) (lf 123708011454621)) (node (lf 12175328519692063694914) (lf 972881982512414732) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 1957999) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 105563585773596) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 1103490769484300296) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 972891878654083092) (lf 14027448523) (lf 14027448523)) (lf 17114718415)) (node (node (lf 1695903) (lf 2080894) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 1103503965234642976) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 882806693175001126) (lf 136904298930389) (lf 136904298930389)) (lf 140204243271902)) (node (node (lf 14563860629) (lf 8633977051981774651456) (lf 14563860629) (lf 14563860629)) (node (lf 12953575599) (lf 134703462809670) (lf 12953575599) (lf 12953575599)) (node (lf 9371954918371161129118) (lf 118760007335998) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3260715)) (node (node (lf 8117414157133615939724) (lf 126458870415456) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 891787499989942280) (lf 1630279) (lf 1630279)) (lf 13208364209916567371846) (lf 3391845))) (node (node (node (lf 4630618117) (lf 128653330300956) (lf 4630618117) (lf 4630618117)) (node (lf 1324114368627269666) (lf 1103496267310956556) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12396644407632502259728) (lf 936831192845123606) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023669)) (node (node (lf 11879456909) (lf 128657893703776) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 1103478676869480486) (lf 35737416605713) (lf 35737416605713)) (node (lf 104576584825608357357895706) (lf 999890383721447462) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3514795)) (node (node (lf 14564139145) (lf 8265123235300205346880) (lf 14564139145) (lf 14564139145)) (node (lf 106115691421857) (lf 5460866824533992112136) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709890961617) (lf 118760544206918) (lf 123709890961617) (lf 123709890961617)) (lf 3424567)) (node (node (lf 12819112095) (lf 8634058127770183745620) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 7231790286609372577804) (lf 40136939708425) (lf 40136939708425)) (lf 66527500755045) (lf 3285391))) (node (node (node (lf 145136608681988) (lf 116559775957036) (lf 145136608681988) (lf 145136608681988)) (node (lf 15771984035) (lf 134704671129620) (lf 15771984035) (lf 15771984035)) (node (lf 14295916739) (lf 891797395594592282) (lf 14295916739) (lf 14295916739)) (lf 17114783975)) (node (node (lf 10403094675) (lf 8633941012189639344172) (lf 10403094675) (lf 10403094675)) (node (lf 20669825044) (lf 1103486374122078256) (lf 20669825044) (lf 20669825044)) (node (lf 6510321755) (lf 104465953521726) (lf 6510321755) (lf 6510321755)) (lf 3211535)) (node (node (lf 120407060603027) (lf 123158724870216) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644342851) (lf 7231844327605877866504) (lf 6644342851) (lf 6644342851)) (lf 15772459235) (lf 3457353)) (node (node (lf 10625756967207516209168) (lf 8486511200076538052698) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 119311039013061) (lf 828750301761896460) (lf 119311039013061) (lf 119311039013061)) (lf 131407411962059) (lf 3539321))) (node (node (node (lf 95118293049477) (lf 139650862661696) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 134700241584150) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510599237781) (lf 936836690403262496) (lf 121510599237781) (lf 121510599237781)) (lf 1007709)) (node (node (lf 10537312403) (lf 9150539918246993887276) (lf 10537312403) (lf 10537312403)) (node (lf 104466222563482) (lf 1103490773108179006) (lf 104466222563482) (lf 104466222563482)) (node (lf 6510338127) (lf 118761215950928) (lf 6510338127) (lf 6510338127)) (lf 3522845)) (node (node (lf 10478164982626875768844) (lf 9150620998433449492552) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 55531042021381) (lf 936849886690279432) (lf 55531042021381) (lf 55531042021381)) (lf 13134568226422340206660) (lf 3424597)) (node (node (lf 123708011454609) (lf 9371999954911015813216) (lf 123708011454609) (lf 123708011454609)) (node (lf 119860593516738) (lf 6051225691885624573972) (lf 119860593516738) (lf 119860593516738)) (lf 69826438324303) (lf 94568469331996)))) (node (node (node (node (lf 1597573) (lf 8633941003393546321948) (lf 1597573) (lf 1597573)) (node (lf 10773348923200854310916) (lf 134699302060040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13893198023) (lf 828753600967917590) (lf 13893198023) (lf 13893198023)) (lf 140203773485231)) (node (node (lf 1140957193) (lf 126458065109076) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 134702523777060) (lf 11879702699) (lf 11879702699)) (node (lf 16711885013) (lf 118759605190694) (lf 16711885013) (lf 16711885013)) (lf 3162371)) (node (node (lf 12416376969) (lf 123158187999296) (lf 12416376969) (lf 12416376969)) (node (lf 140200686117023) (lf 134703731245130) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690051105) (lf 972891881875308612) (lf 53332690051105) (lf 53332690051105)) (lf 3211569)) (node (node (lf 2214846491) (lf 126459138850916) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106405347394) (lf 999917873659625480) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 131407143526567) (lf 3457383))) (node (node (node (lf 9463472261) (lf 8634031075386093895708) (lf 9463472261) (lf 9463472261)) (node (lf 15436464295) (lf 1103512759985618956) (lf 15436464295) (lf 15436464295)) (node (lf 15101206729) (lf 828750302701420570) (lf 15101206729) (lf 15101206729)) (lf 2023651)) (node (node (lf 14026940553) (lf 128658162139236) (lf 14026940553) (lf 14026940553)) (node (lf 1369129474381430800) (lf 1103489671985922086) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 121510733439179) (lf 7674737340853250474026) (lf 121510733439179) (lf 121510733439179)) (lf 3211529)) (node (node (lf 972878684649324680) (lf 8412724209487914467392) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115557171377) (lf 5682263782215928414216) (lf 106115557171377) (lf 106115557171377)) (node (lf 1013431976714764496) (lf 8191291228506517274698) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408193)) (node (node (lf 14966579355) (lf 8486511196778003169364) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874309) (lf 972858892767887372) (lf 57729796874309) (lf 57729796874309)) (lf 1621353597059760200) (lf 3359091))) (node (node (node (lf 145140366835721) (lf 126455380754476) (lf 145140366835721) (lf 145140366835721)) (node (lf 26941055131661) (lf 1103512760522489876) (lf 26941055131661) (lf 26941055131661)) (node (lf 981901281160872082) (lf 7674593220167616217120) (lf 981901281160872082) (lf 981901281160872082)) (lf 25233924200)) (node (node (lf 12013723795) (lf 116559775957036) (lf 12013723795) (lf 12013723795)) (node (lf 20804255766) (lf 1103503966308384816) (lf 20804255766) (lf 20804255766)) (node (lf 6510321693) (lf 118760410644548) (lf 6510321693) (lf 6510321693)) (lf 3326223)) (node (node (lf 14698143899) (lf 136352864600136) (lf 14698143899) (lf 14698143899)) (node (lf 13356277955) (lf 6125057697579801018376) (lf 13356277955) (lf 13356277955)) (lf 15504007331) (lf 3244363)) (node (node (lf 12953329823) (lf 8634103167064992415834) (lf 12953329823) (lf 12953329823)) (node (lf 972891882211819716) (lf 828753600296828940) (lf 972891882211819716) (lf 972891882211819716)) (lf 130857656139978) (lf 3391869))) (node (node (node (lf 94568470151309) (lf 125357748158536) (lf 94568470151309) (lf 94568470151309)) (node (lf 846773498580123812) (lf 1103490770692259866) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 9003002018649834406036) (lf 936849888569327652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2007229)) (node (node (lf 14295474325) (lf 9150566939844758159404) (lf 14295474325) (lf 14295474325)) (node (lf 1581245) (lf 1103490773510832196) (lf 1581245) (lf 1581245)) (node (lf 8523604059) (lf 14497022056) (lf 8523604059) (lf 8523604059)) (lf 3277089)) (node (node (lf 86322065875085) (lf 123159530176596) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907571876035) (lf 7231979435594699227144) (lf 125907571876035) (lf 125907571876035)) (lf 125909316706469) (lf 3408215)) (node (node (lf 2885984291) (lf 9150639028225121796196) (lf 2885984291) (lf 2885984291)) (node (lf 1053962173398212802) (lf 972862191839690772) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 13503584176538450182222) (lf 116558702215196)))) (node (node (node (node (lf 106663500726404) (lf 8412616103305648078876) (lf 106663500726404) (lf 106663500726404)) (node (lf 125355869642914) (lf 1103472078054785036) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040714439) (lf 882806692101259286) (lf 16040714439) (lf 16040714439)) (lf 1949872)) (node (node (lf 2214731785) (lf 123159932829786) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1103492970386636836) (lf 11745452199) (lf 11745452199)) (node (lf 16711885001) (lf 972881984257245222) (lf 16711885001) (lf 16711885001)) (lf 3227907)) (node (node (lf 12416458901) (lf 136352327729216) (lf 12416458901) (lf 12416458901)) (node (lf 1581121) (lf 1103503968455868496) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348640) (lf 118760409989188) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3375413)) (node (node (lf 2080595991) (lf 136354877866086) (lf 2080595991) (lf 2080595991)) (node (lf 113263121064130) (lf 5682263784414951669772) (lf 113263121064130) (lf 113263121064130)) (lf 131407143297191) (lf 3359083))) (node (node (node (lf 10000375941) (lf 8486529180390187106332) (lf 10000375941) (lf 10000375941)) (node (lf 10994736874783114616866) (lf 738671711003901972) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1008921229322158224) (lf 828753601236353050) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1859763)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460909) (lf 118758396878886) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 118759605272624) (lf 122610245001371) (lf 122610245001371)) (lf 3326217)) (node (node (lf 1270031589472165906) (lf 9371972915721065496640) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 869299194305118368) (lf 6051207670890045292552) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1013430876934635680) (lf 130856380121192) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 8634103163766457532500) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532526851584983048) (lf 7305586270103599759372) (lf 12101532526851584983048) (lf 12101532526851584983048)) (lf 59930565173323) (lf 3539315))) (node (node (node (lf 109960827576452) (lf 109964048269376) (lf 109960827576452) (lf 109960827576452)) (node (lf 59926672416781) (lf 1103475377260806166) (lf 59926672416781) (lf 59926672416781)) (node (lf 51132995510293) (lf 118759605141536) (lf 51132995510293) (lf 51132995510293)) (lf 136905708437720)) (node (node (lf 7748434236364146507923) (lf 126455380754476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819341467) (lf 108864000188486) (lf 12819341467) (lf 12819341467)) (node (lf 14832853149) (lf 936857586492899398) (lf 14832853149) (lf 14832853149)) (lf 3162395)) (node (node (lf 18143888236565) (lf 8634031099575349706824) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 7305658325498614562824) (lf 13624729795) (lf 13624729795)) (lf 1876069) (lf 3178833)) (node (node (lf 12953329821) (lf 9371981937213971415130) (lf 12953329821) (lf 12953329821)) (node (lf 972891882211803272) (lf 118759604977676) (lf 972891882211803272) (lf 972891882211803272)) (lf 1071985919098699946) (lf 3506557))) (node (node (node (lf 385055) (lf 139651399532616) (lf 385055) (lf 385055)) (node (lf 846773498580074636) (lf 1103472079396962336) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376022087) (lf 972881984123027492) (lf 6376022087) (lf 6376022087)) (lf 69826438225983)) (node (node (lf 1237015) (lf 9371954890327439704108) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 118760410144836) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195679) (lf 7305793463174249873470) (lf 123710025195679) (lf 123710025195679)) (lf 3309861)) (node (node (lf 88521223348365) (lf 136353669906516) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 7305793433487435923464) (lf 125907571875973) (lf 125907571875973)) (lf 134155788124324) (lf 3440987)) (node (node (lf 11476967587) (lf 16443179131) (lf 11476967587) (lf 11476967587)) (node (lf 6376005711) (lf 7305631310497920057364) (lf 6376005711) (lf 6376005711)) (lf 13503584176538181550126) (lf 126454307012636))))) (node (node (node (node (node (lf 286725) (lf 94568469331996) (lf 286725) (lf 286725)) (node (lf 15235080355) (lf 134702523547656) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 7674737328758622568468) (lf 6375989319) (lf 6375989319)) (lf 17114718439)) (node (node (lf 1433745) (lf 1884262) (lf 1433745) (lf 1433745)) (node (lf 7449485359) (lf 1103490771094913056) (lf 7449485359) (lf 7449485359)) (node (lf 188022797254678) (lf 828755801064947750) (lf 188022797254678) (lf 188022797254678)) (lf 140204310388927)) (node (node (lf 10604437650) (lf 9371999926323713490988) (lf 10604437650) (lf 10604437650)) (node (lf 8523358271) (lf 134704671539270) (lf 8523358271) (lf 8523358271)) (node (lf 1144037465621479630) (lf 891817186803892286) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3162411)) (node (node (lf 6936696433977169445004) (lf 136354072559706) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412670170696942895236) (lf 7453376393276635529224) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 57731273252903) (lf 3490145))) (node (node (node (lf 4630585349) (lf 123155772080156) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1103486371706159116) (lf 1368103) (lf 1368103)) (node (lf 12396644407632502259728) (lf 7674737329858134196246) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1007699)) (node (node (lf 5436219409) (lf 139652607492186) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 134701181108260) (lf 16040583343) (lf 16040583343)) (node (lf 50033349713947) (lf 936839988938145830) (lf 50033349713947) (lf 50033349713947)) (lf 3350935)) (node (node (lf 12416458889) (lf 8634031095177303195712) (lf 12416458889) (lf 12416458889)) (node (lf 175926222913568) (lf 130856380227694) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179345) (lf 972891882009526342) (lf 123710025179345) (lf 123710025179345)) (lf 3522869)) (node (node (lf 6375858207) (lf 8265123246295321624660) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 6493920523659648335884) (lf 1646665) (lf 1646665)) (lf 1108012517094375590) (lf 3162479))) (node (node (node (lf 13221798021) (lf 9371999917527620468764) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 1103490770289606676) (lf 15772000427) (lf 15772000427)) (node (lf 680003) (lf 101165405372442) (lf 680003) (lf 680003)) (lf 2007253)) (node (node (lf 1812127763) (lf 105564659515436) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 1103489672254357546) (lf 1466515) (lf 1466515)) (node (lf 990912328639266970) (lf 891817192172601406) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293453)) (node (node (lf 10671595675) (lf 9372062987713613070400) (lf 10671595675) (lf 10671595675)) (node (lf 4765294659) (lf 5903651732698609958920) (lf 4765294659) (lf 4765294659)) (lf 6778806307) (lf 3227975)) (node (node (lf 10625756950164884652048) (lf 9371999948313946046548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 119311039013063) (lf 7305604284502109274124) (lf 119311039013063) (lf 119311039013063)) (lf 109412288176133265261609002) (lf 3449251))) (node (node (node (lf 1206988891270283277) (lf 126456722931776) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 103915728511147) (lf 1103496267982045206) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311307530437) (lf 7674737335355692335136) (lf 119311307530437) (lf 119311307530437)) (lf 1007723)) (node (node (lf 5704491029) (lf 8265096202707324796972) (lf 5704491029) (lf 5704491029)) (node (lf 12819194011) (lf 16443179112) (lf 12819194011) (lf 12819194011)) (node (lf 1826911) (lf 936859785516154954) (lf 1826911) (lf 1826911)) (lf 3391773)) (node (node (lf 10478164982626875818004) (lf 9150593976835685220424) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8338874188302428700867) (lf 882806691161735176) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 59930430971941) (lf 3342673)) (node (node (lf 12953329809) (lf 9150612004428334268512) (lf 12953329809) (lf 12953329809)) (node (lf 120410416439491) (lf 882782499758440460) (lf 120410416439491) (lf 120410416439491)) (lf 69826438324327) (lf 3441023)))) (node (node (node (node (lf 1161964990027153412) (lf 7822284264148849655836) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 6778298403) (lf 134704671031304) (lf 6778298403) (lf 6778298403)) (node (lf 14027448519) (lf 999917874464931860) (lf 14027448519) (lf 14027448519)) (lf 17114718383)) (node (node (lf 1695919) (lf 119860995244116) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 134700912672800) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 891813892429758502) (lf 15101272277) (lf 15101272277)) (lf 140204243271870)) (node (node (lf 10805764233) (lf 9150485886046581620800) (lf 10805764233) (lf 10805764233)) (node (lf 12953575583) (lf 1103512763877933126) (lf 12953575583) (lf 12953575583)) (node (lf 1144037465621381278) (lf 7674737355146901635140) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3457325)) (node (node (lf 8117414155484147122316) (lf 128657893703776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 6912811079) (lf 972891877848776712) (lf 6912811079) (lf 6912811079)) (lf 13208364209916567371814) (lf 3424613))) (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (node (lf 11678310562) (lf 134704671064076) (lf 11678310562) (lf 11678310562)) (node (lf 123709085573321) (lf 118757322981398) (lf 123709085573321) (lf 123709085573321)) (lf 2007267)) (node (node (lf 14026940557) (lf 136354475212896) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 134702523793446) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 104576584816600607743361050) (lf 8781650069469870669862) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3547567)) (node (node (lf 828750302433935496) (lf 8412697187890150195264) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 106115691389105) (lf 5682227753418909384712) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890961569) (lf 1071975471858434118) (lf 123709890961569) (lf 123709890961569)) (lf 3522871)) (node (node (lf 14966595743) (lf 9150566961834990714964) (lf 14966595743) (lf 14966595743)) (node (lf 57729796874311) (lf 7305577262904345001996) (lf 57729796874311) (lf 57729796874311)) (lf 57731273498697) (lf 3309935))) (node (node (node (lf 1188989885118226436) (lf 119858310889516) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1053937981860438178) (lf 118757188919316) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14295916691) (lf 828752502127362080) (lf 14295916691) (lf 14295916691)) (lf 139654621749478)) (node (node (lf 12013707411) (lf 109962706092076) (lf 12013707411) (lf 12013707411)) (node (lf 20669825044) (lf 1103489672657010736) (lf 20669825044) (lf 20669825044)) (node (lf 6241869909) (lf 891820490707484740) (lf 6241869909) (lf 6241869909)) (lf 3244303)) (node (node (lf 14698127515) (lf 125357748158536) (lf 14698127515) (lf 14698127515)) (node (lf 5033746499) (lf 7305631303900850290696) (lf 5033746499) (lf 5033746499)) (lf 15369789635) (lf 3490121)) (node (node (lf 10805829789) (lf 8634085152666482901082) (lf 10805829789) (lf 10805829789)) (node (lf 114912455598217) (lf 7231844329804901122060) (lf 114912455598217) (lf 114912455598217)) (lf 131407411962027) (lf 3187075))) (node (node (node (lf 774704907479523460) (lf 1638472) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915460059277) (lf 1103472078994309146) (lf 103915460059277) (lf 103915460059277)) (node (lf 119311307415701) (lf 828753601907441700) (lf 119311307415701) (lf 119311307415701)) (lf 893021)) (node (node (lf 14295408787) (lf 8265123224305089069100) (lf 14295408787) (lf 14295408787)) (node (lf 104466222497946) (lf 134704671473726) (lf 104466222497946) (lf 104466222497946)) (node (lf 8523620447) (lf 999913478834339920) (lf 8523620447) (lf 8523620447)) (lf 3178785)) (node (node (lf 88521223397525) (lf 9150639012831959007304) (lf 88521223397525) (lf 88521223397525)) (node (lf 11953868501719538221060) (lf 118759604944904) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 13134568226422340206628) (lf 3490133)) (node (node (lf 8265006124671624773776) (lf 9372063005305799114848) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128656686538946) (lf 828747003763834900) (lf 128656686538946) (lf 128656686538946)) (lf 69826438324271) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 9150449837458353291292) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 1103463281961631756) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966972619) (lf 972868789043773462) (lf 14966972619) (lf 14966972619)) (lf 9372022478413690945710)) (node (node (lf 2214731789) (lf 128657088397396) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 1103486373316771876) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930377) (lf 999900283486847014) (lf 136904298930377) (lf 136904298930377)) (lf 3187075)) (node (node (lf 14563860617) (lf 125357211287616) (lf 14563860617) (lf 14563860617)) (node (lf 17114325167) (lf 1103512764146368586) (lf 17114325167) (lf 17114325167)) (node (lf 53332689952801) (lf 8191291225207982391364) (lf 53332689952801) (lf 53332689952801)) (lf 3244337)) (node (node (lf 2214846487) (lf 128658162139236) (lf 2214846487) (lf 2214846487)) (node (lf 127007083520195) (lf 118756383457288) (lf 127007083520195) (lf 127007083520195)) (lf 127008828350631) (lf 3228009))) (node (node (node (lf 10000343173) (lf 9150566931048665137180) (lf 10000343173) (lf 10000343173)) (node (lf 126455515504802) (lf 1103466581033435156) (lf 126455515504802) (lf 126455515504802)) (node (lf 123709085524113) (lf 7231844337501482516506) (lf 123709085524113) (lf 123709085524113)) (lf 2023635)) (node (node (lf 11879587985) (lf 136354743648356) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 1103490771497566246) (lf 11879702701) (lf 11879702701)) (node (lf 121510733373595) (lf 891806191687614506) (lf 121510733373595) (lf 121510733373595)) (lf 3227913)) (node (node (lf 972878685320429704) (lf 8634085138372831739968) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 106115557105825) (lf 5903624711100845686792) (lf 106115557105825) (lf 106115557105825)) (node (lf 1013431976714764448) (lf 118761215295568) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3440961)) (node (node (lf 12819095703) (lf 8634085149367948017748) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 8191020978444014092300) (lf 44535120437257) (lf 44535120437257)) (lf 1621361843598311496) (lf 3391859))) (node (node (node (lf 9731907717) (lf 128654404042796) (lf 9731907717) (lf 9731907717)) (node (lf 24741897609229) (lf 1103469879702585366) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 828759099197227040) (lf 1744981) (lf 1744981)) (lf 3080313)) (node (node (lf 14161207443) (lf 119858310889516) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 134702926594110) (lf 16711688377) (lf 16711688377)) (node (lf 6241820701) (lf 999906881764573252) (lf 6241820701) (lf 6241820701)) (lf 3178773)) (node (node (lf 14698111123) (lf 139651399532616) (lf 14698111123) (lf 14698111123)) (node (lf 13624713411) (lf 7231862342004387381256) (lf 13624713411) (lf 13624713411)) (lf 15772442819) (lf 3260747)) (node (node (lf 15100813471) (lf 9150612001129799385178) (lf 15100813471) (lf 15100813471)) (node (lf 936859236700815496) (lf 972868788372684812) (lf 936859236700815496) (lf 936859236700815496)) (lf 130857656139946) (lf 3416479))) (node (node (node (lf 253969) (lf 126457259802696) (lf 253969) (lf 253969)) (node (lf 792728653582860428) (lf 118757591572506) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9002984002601856041108) (lf 118759605174308) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1810621)) (node (node (lf 14295408773) (lf 9371927868729675431980) (lf 14295408773) (lf 14295408773)) (node (lf 1548461) (lf 1103492972534120516) (lf 1548461) (lf 1548461)) (node (lf 8523604047) (lf 130856380727406) (lf 8523604047) (lf 8523604047)) (lf 3326241)) (node (node (lf 103914386186389) (lf 125358553464916) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182403) (lf 7305766411889671651336) (lf 125908377182403) (lf 125908377182403)) (lf 134155788370116) (lf 3490135)) (node (node (lf 2886000675) (lf 9371999957110039068772) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 6051252713483388846100) (lf 1695823) (lf 1695823)) (lf 13503584176538450182190) (lf 119857237147676)))) (node (node (node (node (lf 1089541) (lf 8633977032190565351452) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 1103473177566429196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040845519) (lf 999900282413105174) (lf 16040845519) (lf 16040845519)) (lf 15973613744)) (node (node (lf 3288473609) (lf 125358956118106) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 1103496268921569316) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867454554312) (lf 7674737338654227218470) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3252619)) (node (node (lf 14563942549) (lf 8043735284817523802176) (lf 14563942549) (lf 14563942549)) (node (lf 35738356162593) (lf 134704133898320) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600452128) (lf 1071975471724216388) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3391797)) (node (node (lf 4228112411) (lf 139653412798566) (lf 4228112411) (lf 4228112411)) (node (lf 1035941177416278210) (lf 5903624713299868942348) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 135805189808295) (lf 3391851))) (node (node (node (lf 11074117765) (lf 8634103132980131954716) (lf 11074117765) (lf 11074117765)) (node (lf 1342130966160039970) (lf 134702523645972) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 1728595) (lf 891813891624452122) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 1204243) (lf 139653412798566) (lf 1204243) (lf 1204243)) (node (lf 11879686289) (lf 1103503965637296166) (lf 11879686289) (lf 11879686289)) (node (lf 120410684874907) (lf 999900284157935664) (lf 120410684874907) (lf 120410684874907)) (lf 3178765)) (node (node (lf 10404368998033204142098) (lf 8634112159970596012096) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 869299194305052832) (lf 7305586267904576503816) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1859683) (lf 1071978764487688286) (lf 1859683) (lf 1859683)) (lf 3195205)) (node (node (lf 1318945) (lf 9150611997831264501844) (lf 1318945) (lf 1318945)) (node (lf 12101532530700077023240) (lf 972859992279531532) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 61030076801099) (lf 3252619))) (node (node (node (lf 1155085) (lf 1572928) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 1103478675795738646) (lf 59926403915789) (lf 59926403915789)) (node (lf 1531274456545771588) (lf 999900283084193824) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 136905708437688)) (node (node (lf 1220629) (lf 128654404042796) (lf 1220629) (lf 1220629)) (node (lf 12685041819) (lf 134703731900490) (lf 12685041819) (lf 12685041819)) (node (lf 15101305045) (lf 118760544862278) (lf 15101305045) (lf 15101305045)) (lf 3195163)) (node (node (lf 18143888236557) (lf 9150539933640156676168) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 7674593206973476683784) (lf 14161600707) (lf 14161600707)) (lf 57731139264581) (lf 3211601)) (node (node (lf 15100813469) (lf 9150639022727563657306) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 999900281742016524) (lf 1663051) (lf 1663051)) (lf 7315742821) (lf 3539325))) (node (node (node (lf 647199) (lf 1736788) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 1103473178908606496) (lf 1433647) (lf 1433647)) (node (lf 6376022039) (lf 7305793448880598712356) (lf 6376022039) (lf 6376022039)) (lf 1720444884832075870)) (node (node (lf 2080563219) (lf 8634103141776224976940) (lf 2080563219) (lf 2080563219)) (node (lf 12684992669) (lf 1103503967650562116) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862863) (lf 972885284402790462) (lf 140202833862863) (lf 140202833862863)) (lf 3162407)) (node (node (lf 103914654638221) (lf 139652204838996) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377182341) (lf 7674728314962298044424) (lf 125908377182341) (lf 125908377182341)) (lf 1892455) (lf 3490139)) (node (node (lf 12013838499) (lf 16443441275) (lf 12013838499) (lf 12013838499)) (node (lf 7449747535) (lf 972865490374623252) (lf 7449747535) (lf 7449747535)) (lf 16040943847) (lf 128653330300956))))) (node (node (node (node (node (lf 548869) (lf 8633850931400998748188) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 101164197568520) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 972886381095862292) (lf 7449731143) (lf 7449731143)) (lf 16040911055)) (node (node (lf 1695889) (lf 1917034) (lf 1695889) (lf 1695889)) (node (lf 3154468903) (lf 1103496268653133856) (lf 3154468903) (lf 3154468903)) (node (lf 1540282755110715414) (lf 828759099599880230) (lf 1540282755110715414) (lf 1540282755110715414)) (lf 140204310257855)) (node (node (lf 10805764245) (lf 109964048269376) (lf 10805764245) (lf 10805764245)) (node (lf 69823350956079) (lf 118760544362566) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008928926708908190) (lf 936853183077679166) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195179)) (node (node (lf 8117288054694580748428) (lf 139652607492186) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1026937276495052932) (lf 7674737322161552801800) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 61029808365607) (lf 3514795))) (node (node (node (lf 1409392645) (lf 125354795368476) (lf 1409392645) (lf 1409392645)) (node (lf 6912532515) (lf 1103489670241091596) (lf 6912532515) (lf 6912532515)) (node (lf 1513254010252492816) (lf 972886381230080022) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 811091)) (node (node (lf 9731940489) (lf 125359358771296) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 1103512761596231716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 104576584825608357357961290) (lf 999917875672891430) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3416479)) (node (node (lf 14563942537) (lf 9150539929242110165056) (lf 14563942537) (lf 14563942537)) (node (lf 106115691421881) (lf 134705073422430) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025179297) (lf 936857581124190278) (lf 123710025179297) (lf 123710025179297)) (lf 3359031)) (node (node (lf 10805829787) (lf 8412697198885266473044) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 828743704692031500) (lf 44535120453701) (lf 44535120453701)) (lf 1108016365720617126) (lf 3211631))) (node (node (node (lf 7231862348606289805445) (lf 105564659515436) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452195) (lf 1103492969312894996) (lf 11745452195) (lf 11745452195)) (node (lf 679955) (lf 7674737332057157451802) (lf 679955) (lf 679955)) (lf 17114800375)) (node (node (lf 5570224147) (lf 7822284272944942678060) (lf 5570224147) (lf 5570224147)) (node (lf 2523172) (lf 118758665314346) (lf 2523172) (lf 2523172)) (node (lf 999919527894007962) (lf 118760007991358) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326221)) (node (node (lf 120407194837147) (lf 116561655005256) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033730115) (lf 828747002958528520) (lf 5033730115) (lf 5033730115)) (lf 7181492323) (lf 3293511)) (node (node (lf 87046201075363972919820304) (lf 9372062998708729348180) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912455614601) (lf 972862191302819852) (lf 114912455614601) (lf 114912455614601)) (lf 109412288167125515646877738) (lf 3473785))) (node (node (node (lf 1206988891270258692) (lf 128655746220096) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 97318390292621) (lf 134704671146006) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 972886381901168672) (lf 117112149942421) (lf 117112149942421)) (lf 1007707)) (node (node (lf 5704425477) (lf 8412670155297269645356) (lf 5704425477) (lf 5704425477)) (node (lf 12013887643) (lf 134706147819630) (lf 12013887643) (lf 12013887643)) (node (lf 6510338139) (lf 118760813297738) (lf 6510338139) (lf 6510338139)) (lf 3440925)) (node (node (lf 10478164982626875817996) (lf 8634103157169387765832) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1613893) (lf 891813890416492552) (lf 1613893) (lf 1613893)) (lf 57731139018789) (lf 3375445)) (node (node (lf 15100813457) (lf 9371972933313251541088) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 7674737324360576057356) (lf 129207314800843) (lf 129207314800843)) (lf 61030076833871) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 8412580074508629049372) (lf 1204357) (lf 1204357)) (node (lf 3020201989) (lf 118756383612936) (lf 3020201989) (lf 3020201989)) (node (lf 14966989007) (lf 7305631311597431685142) (lf 14966989007) (lf 14966989007)) (lf 140203773485287)) (node (node (lf 113261375897744) (lf 123159530176596) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449468967) (lf 1103473179177041956) (lf 7449468967) (lf 7449468967)) (node (lf 136903762026697) (lf 909828290939273254) (lf 136903762026697) (lf 136903762026697)) (lf 140204243140798)) (node (node (lf 12416458903) (lf 116561118134336) (lf 12416458903) (lf 12416458903)) (node (lf 17114341567) (lf 134704671572042) (lf 17114341567) (lf 17114341567)) (node (lf 1144036915530023070) (lf 972886384317087812) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522861)) (node (node (lf 8117414157133615890572) (lf 136354475212896) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 6912794691) (lf 8191291192222633558024) (lf 6912794691) (lf 6912794691)) (lf 13208337187768711561254) (lf 3457381))) (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (node (lf 126455515504802) (lf 1103503963892465676) (lf 126455515504802) (lf 126455515504802)) (node (lf 14027448521) (lf 1071975468637208598) (lf 14027448521) (lf 14027448521)) (lf 2007251)) (node (node (lf 10805715081) (lf 139653010145376) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 101166210834470) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 122610379350219) (lf 999900283755282474) (lf 122610379350219) (lf 122610379350219)) (lf 3383707)) (node (node (lf 972865490509791368) (lf 8486484164185122619456) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 106115691389089) (lf 5903588682303826657288) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709890896033) (lf 999907975907491910) (lf 123709890896033) (lf 123709890896033)) (lf 3350935)) (node (node (lf 10671579287) (lf 9371927890719907987540) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 7453151215494289850380) (lf 44535120453641) (lf 44535120453641)) (lf 66527500755017) (lf 3342703))) (node (node (node (lf 1188989885118226436) (lf 123156845821996) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1417261) (lf 1103503964429336596) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 828753601639006240) (lf 14698569923) (lf 14698569923)) (lf 2039929)) (node (node (lf 14161191059) (lf 8486403088396713525292) (lf 14161191059) (lf 14161191059)) (node (lf 4228177943) (lf 1103490772168654896) (lf 4228177943) (lf 4228177943)) (node (lf 6241869853) (lf 909834889216999492) (lf 6241869853) (lf 6241869853)) (lf 3260687)) (node (node (lf 10671579283) (lf 126457259802696) (lf 10671579283) (lf 10671579283)) (node (lf 5570617411) (lf 7674566185375712411656) (lf 5570617411) (lf 5570617411)) (lf 15369789603) (lf 3162443)) (node (node (lf 106113677910173) (lf 9150593986731289870426) (lf 106113677910173) (lf 106113677910173)) (node (lf 119310502109321) (lf 7305631306099873546252) (lf 119310502109321) (lf 119310502109321)) (lf 131407411765419) (lf 3219847))) (node (node (node (lf 85771571798148) (lf 116561655005256) (lf 85771571798148) (lf 85771571798148)) (node (lf 103915728511141) (lf 134702523695130) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330671253) (lf 972868789983297572) (lf 121510330671253) (lf 121510330671253)) (lf 208915397443676)) (node (node (lf 117108525670547) (lf 8412697176895033917484) (lf 117108525670547) (lf 117108525670547)) (node (lf 103366039781530) (lf 118760007491646) (lf 103366039781530) (lf 103366039781530)) (node (lf 6510338079) (lf 114361558171728) (lf 6510338079) (lf 6510338079)) (lf 3211553)) (node (node (lf 88521223397517) (lf 9372062992111659581512) (lf 88521223397517) (lf 88521223397517)) (node (lf 11953940559313576148996) (lf 999900281473581064) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 13134568224772871192612) (lf 3539285)) (node (node (lf 1335331) (lf 9150621013826612281444) (lf 1335331) (lf 1335331)) (node (lf 128657491869899) (lf 7231817312605183361044) (lf 128657491869899) (lf 128657491869899)) (lf 69826438291535) (lf 109961632350236)))) (node (node (node (node (lf 1597587) (lf 9371810766343270563868) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 1103466580496564236) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 972870988067061782) (lf 16040714443) (lf 16040714443)) (lf 16040730801)) (node (node (lf 3288473613) (lf 136353669906516) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 1103489671851704356) (lf 12819243183) (lf 12819243183)) (node (lf 15101272265) (lf 101166210678822) (lf 15101272265) (lf 15101272265)) (lf 3195139)) (node (node (lf 14564139159) (lf 126456722931776) (lf 14564139159) (lf 14564139159)) (node (lf 17114325151) (lf 134704671621200) (lf 17114325151) (lf 17114325151)) (node (lf 53332555735073) (lf 936856481612562500) (lf 53332555735073) (lf 53332555735073)) (lf 3309873)) (node (node (lf 4228128799) (lf 136354743648356) (lf 4228128799) (lf 4228128799)) (node (lf 127007486189767) (lf 999873891047030792) (lf 127007486189767) (lf 127007486189767)) (lf 135805726941383) (lf 3309929))) (node (node (node (lf 11074084997) (lf 8412724189696705167388) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1103469879568367636) (lf 1400875) (lf 1400875)) (node (lf 14027399313) (lf 7305631313796454940698) (lf 14027399313) (lf 14027399313)) (lf 2023603)) (node (node (lf 14027071633) (lf 139653278580836) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 1103492970520854566) (lf 12953460911) (lf 12953460911)) (node (lf 122610245066955) (lf 882806693846089776) (lf 122610245066955) (lf 122610245066955)) (lf 3260681)) (node (node (lf 972878685320413320) (lf 9150593972437638709312) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 106115288670369) (lf 7305577260705321746440) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714698912) (lf 999913473465630800) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3506497)) (node (node (lf 14966579351) (lf 9150593983432754987092) (lf 14966579351) (lf 14966579351)) (node (lf 57729259970569) (lf 666609717644263436) (lf 57729259970569) (lf 57729259970569)) (lf 1621361843598295112) (lf 3424627))) (node (node (node (lf 13490004101) (lf 136350985551916) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 1103472078725873686) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995625029) (lf 7305703374689027883040) (lf 51132995625029) (lf 51132995625029)) (lf 25233924200)) (node (node (lf 12013756563) (lf 123156845821996) (lf 12013756563) (lf 12013756563)) (node (lf 16644571321) (lf 134703329247300) (lf 16644571321) (lf 16644571321)) (node (lf 15101305051) (lf 107764488405060) (lf 15101305051) (lf 15101305051)) (lf 3227925)) (node (node (lf 981871590655615122) (lf 8265096218100487585864) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 14161584323) (lf 7305649318299359805448) (lf 14161584323) (lf 14161584323)) (lf 15772442787) (lf 3293515)) (node (node (lf 123708011454623) (lf 9371972930014716657754) (lf 123708011454623) (lf 123708011454623)) (node (lf 972888033719779464) (lf 882806691430170636) (lf 972888033719779464) (lf 972888033719779464)) (lf 130857655943338) (lf 3441021))) (node (node (node (lf 385041) (lf 128656283091016) (lf 385041) (lf 385041)) (node (lf 846773498580123788) (lf 1103503964831989786) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002017000365523092) (lf 999900283352629284) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16376365244)) (node (node (lf 117108525670533) (lf 8634085127377715462188) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548445) (lf 1103496271069052996) (lf 1548445) (lf 1548445)) (node (lf 123710025195727) (lf 122058139566174) (lf 123710025195727) (lf 123710025195727)) (lf 3178789)) (node (node (lf 121506572230805) (lf 126458065109076) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377215173) (lf 7674701293364533772296) (lf 125908377215173) (lf 125908377215173)) (lf 134155788370084) (lf 3359067)) (node (node (lf 6644097059) (lf 9372063007504822370404) (lf 6644097059) (lf 6644097059)) (node (lf 5436465227) (lf 828750302298767380) (lf 5436465227) (lf 5436465227)) (lf 13503516619794991923246) (lf 123155772080156)))) (node (node (node (node (lf 872488965) (lf 9150485866255372320796) (lf 872488965) (lf 872488965)) (node (lf 125355399856260) (lf 1103475376589717516) (lf 125355399856260) (lf 125355399856260)) (node (lf 1712209) (lf 101165136936982) (lf 1712209) (lf 1712209)) (lf 15973613744)) (node (node (lf 5435957257) (lf 126458467762266) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 134704671260708) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 972886382303821862) (lf 1794139) (lf 1794139)) (lf 3260675)) (node (node (lf 12416360585) (lf 8265096213702441074752) (lf 12416360585) (lf 12416360585)) (node (lf 175926223028272) (lf 134705074339934) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401323032608) (lf 999906876395864132) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3424565)) (node (node (lf 6375596059) (lf 136355146301546) (lf 6375596059) (lf 6375596059)) (node (lf 126457260597442) (lf 6051198665889813790732) (lf 126457260597442) (lf 126457260597442)) (lf 1108016365720846534) (lf 3441003))) (node (node (node (lf 13221601413) (lf 9371972895929856196636) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 101165002874900) (lf 11745468587) (lf 11745468587)) (node (lf 696403) (lf 936849887898239002) (lf 696403) (lf 696403)) (lf 1108019663920054450)) (node (node (lf 1543675923) (lf 136355146301546) (lf 1543675923) (lf 1543675923)) (node (lf 12953460881) (lf 134701315325990) (lf 12953460881) (lf 12953460881)) (node (lf 999920078253867210) (lf 101166881767472) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195149)) (node (node (lf 1270064574955225115) (lf 9150620994035402981440) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 869299194036617376) (lf 7674521149379438624776) (lf 869299194036617376) (lf 869299194036617376)) (lf 6913040483) (lf 3227973)) (node (node (lf 53330676293663) (lf 9371972926716181774420) (lf 53330676293663) (lf 53330676293663)) (node (lf 114912455614661) (lf 6051225687487578062860) (lf 114912455614661) (lf 114912455614661)) (lf 61030076801067) (lf 3375481))) (node (node (node (lf 9887652997286160605188) (lf 116561118134336) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11068532859376786292772) (lf 134702523662358) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1531274456545771540) (lf 101165808025632) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 1121531563521802424)) (node (node (lf 1946329107) (lf 136350985551916) (lf 1946329107) (lf 1946329107)) (node (lf 12684976283) (lf 134704134553680) (lf 12684976283) (lf 12684976283)) (node (lf 15101304989) (lf 999907981276201030) (lf 15101304989) (lf 15101304989)) (lf 3244315)) (node (node (lf 15944730714125) (lf 8634058121173113978952) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 747672311913824264) (lf 15235342531) (lf 15235342531)) (lf 59930162520101) (lf 3244369)) (node (node (lf 106113677893777) (lf 9371999951612480929882) (lf 106113677893777) (lf 106113677893777)) (node (lf 1486237360290619458) (lf 101164465848332) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 7315742765) (lf 3359103))) (node (node (node (lf 647215) (lf 1785946) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 134702523744288) (lf 3288719403) (lf 3288719403)) (node (lf 5570617367) (lf 882795693897973796) (lf 5570617367) (lf 5570617367)) (lf 1720444884832075838)) (node (node (lf 188435) (lf 9150611975841031946284) (lf 188435) (lf 188435)) (node (lf 1564735) (lf 134703328591940) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 882809987549134910) (lf 140202833862815) (lf 140202833862815)) (lf 3227943)) (node (node (lf 121506840682637) (lf 123159932829786) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026937276696404162) (lf 972885280778911752) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 57731273482311) (lf 3318163)) (node (node (lf 15235063971) (lf 1103464381204840456) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 828753600833699860) (lf 5302214727) (lf 5302214727)) (lf 17114718443) (lf 136349911810076))))) (node (node (node (node (node (lf 286739) (lf 7379562406379015110684) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 1103489669972656136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 891794097059708948) (lf 7449862223) (lf 7449862223)) (lf 16040911023)) (node (node (lf 1433759) (lf 2031736) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 134704671227936) (lf 4228243499) (lf 4228243499)) (node (lf 123709622493385) (lf 855785095410728998) (lf 123709622493385) (lf 123709622493385)) (lf 140203773386943)) (node (node (lf 12416376981) (lf 7822320312737077985344) (lf 12416376981) (lf 12416376981)) (node (lf 69823350956063) (lf 1103503967784779846) (lf 69823350956063) (lf 69823350956063)) (node (lf 1144037465621479582) (lf 999917877283504190) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3244331)) (node (node (lf 8117414157133615939732) (lf 125359358771296) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026937276696404100) (lf 972886380290555912) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 61029808136231) (lf 3375461))) (node (node (node (lf 2483134469) (lf 126454307012636) (lf 2483134469) (lf 2483134469)) (node (lf 6912598055) (lf 1103492968776024076) (lf 6912598055) (lf 6912598055)) (node (lf 1513262256791076880) (lf 891795196571336726) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 203417839222866)) (node (node (lf 10805715085) (lf 126458870415456) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1103475378334548006) (lf 1450033) (lf 1450033)) (node (lf 104576584825608357357961242) (lf 118758396723238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3449251)) (node (node (lf 14564139169) (lf 9371900858127027437632) (lf 14564139169) (lf 14564139169)) (node (lf 106115691421873) (lf 134706147213416) (lf 106115691421873) (lf 106115691421873)) (node (lf 123710025113761) (lf 999917877820375110) (lf 123710025113761) (lf 123710025113761)) (lf 3408183)) (node (node (lf 10805829783) (lf 8486484175180238897236) (lf 10805829783) (lf 10805829783)) (node (lf 57729259987013) (lf 7010429357724455305228) (lf 57729259987013) (lf 57729259987013)) (lf 9076870067985174806694) (lf 3244399))) (node (node (node (lf 1122313) (lf 1409068) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 1103496267847827476) (lf 15772016811) (lf 15772016811)) (node (lf 14698586323) (lf 972886381498515482) (lf 14698586323) (lf 14698586323)) (lf 16712130791)) (node (node (lf 10134659219) (lf 8043645201829859950636) (lf 10134659219) (lf 10134659219)) (node (lf 2523156) (lf 134702523875376) (lf 2523156) (lf 2523156)) (node (lf 1810525) (lf 999903583229689918) (lf 1810525) (lf 1810525)) (lf 3162383)) (node (node (lf 10537361555) (lf 119860189937736) (lf 10537361555) (lf 10537361555)) (node (lf 5570601027) (lf 7305604282303086018568) (lf 5570601027) (lf 5570601027)) (lf 15504023779) (lf 3342663)) (node (node (lf 10625756967207516225552) (lf 8412724223781565628506) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119310502125705) (lf 6051252709085342334988) (lf 119310502125705) (lf 119310502125705)) (lf 109412288176132714901618730) (lf 3506553))) (node (node (node (lf 95118293082253) (lf 136352327729216) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460059301) (lf 1103503964563554326) (lf 103915460059301) (lf 103915460059301)) (node (lf 121510599237829) (lf 891800694129475616) (lf 121510599237829) (lf 121510599237829)) (lf 1007725)) (node (node (lf 10182981046450943836164) (lf 8634031084182186917932) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 104466222563498) (lf 1103489673596534846) (lf 104466222563498) (lf 104466222563498)) (node (lf 69825498701915) (lf 111063023288394) (lf 69825498701915) (lf 69825498701915)) (lf 3490077)) (node (node (lf 10478164980977407000588) (lf 9150611991234194735176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 55531042054213) (lf 909828288926007304) (lf 55531042054213) (lf 55531042054213)) (lf 59930162274341) (lf 3391829)) (node (node (lf 15101075617) (lf 9150639026026098540640) (lf 15101075617) (lf 15101075617)) (node (lf 129207314768067) (lf 999917873928060940) (lf 129207314768067) (lf 129207314768067)) (lf 61030076833839) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 8486367050803601473564) (lf 1335429) (lf 1335429)) (node (lf 6778363941) (lf 1103503963624030216) (lf 6778363941) (lf 6778363941)) (node (lf 16040730831) (lf 972867689532129302) (lf 16040730831) (lf 16040730831)) (lf 140203773485263)) (node (node (lf 1187857) (lf 125358553464916) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 1103475378200330276) (lf 7449600047) (lf 7449600047)) (node (lf 14564368585) (lf 936849888703545382) (lf 14564368585) (lf 14564368585)) (lf 140203706269886)) (node (node (lf 14563942551) (lf 119859653066816) (lf 14563942551) (lf 14563942551)) (node (lf 140200686117039) (lf 118760812798026) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843297) (lf 891820485338775620) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 1302559) (lf 139653010145376) (lf 1302559) (lf 1302559)) (node (lf 6912860231) (lf 936823496263729160) (lf 6912860231) (lf 6912860231)) (lf 131407143526599) (lf 3539301))) (node (node (node (lf 4630814725) (lf 8412670146501176623132) (lf 4630814725) (lf 4630814725)) (node (lf 15436406946) (lf 134699570495500) (lf 15436406946) (lf 15436406946)) (node (lf 15101206735) (lf 6051252716781923729434) (lf 15101206735) (lf 15101206735)) (lf 2007219)) (node (node (lf 11879456905) (lf 126459138850916) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 1103486373450989606) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610379350171) (lf 101166479114282) (lf 122610379350171) (lf 122610379350171)) (lf 3178761)) (node (node (lf 972878685320429716) (lf 8634058116775067467840) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691323553) (lf 7305541231908302716936) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709622460577) (lf 8781650087062056714310) (lf 123709622460577) (lf 123709622460577)) (lf 3375425)) (node (node (lf 12819095707) (lf 8412724220483030745172) (lf 12819095707) (lf 12819095707)) (node (lf 57729259986953) (lf 7674512144379207122956) (lf 57729259986953) (lf 57729259986953)) (lf 66527500738633) (lf 3482023))) (node (node (node (lf 145140366778372) (lf 125355869110316) (lf 145140366778372) (lf 145140366778372)) (node (lf 26941055131685) (lf 134700107366420) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 7305658338692754096160) (lf 14698569875) (lf 14698569875)) (lf 25233924200)) (node (node (lf 10403111059) (lf 8633977040986658373676) (lf 10403111059) (lf 10403111059)) (node (lf 20804255782) (lf 134704671359024) (lf 20804255782) (lf 20804255782)) (node (lf 6510321749) (lf 936856486981271620) (lf 6510321749) (lf 6510321749)) (lf 3293455)) (node (node (lf 120407194820755) (lf 128656283091016) (lf 120407194820755) (lf 120407194820755)) (node (lf 5570650179) (lf 720650714149552136) (lf 5570650179) (lf 5570650179)) (lf 15772475619) (lf 3195211)) (node (node (lf 123705863954589) (lf 9371954915616207143002) (lf 123705863954589) (lf 123705863954589)) (node (lf 119311039013001) (lf 972865489837752332) (lf 119311039013001) (lf 119311039013001)) (lf 129207851638955) (lf 3375485))) (node (node (node (lf 94567664820356) (lf 119860189937736) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318390243469) (lf 1103489671180615706) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406084) (lf 882806693040783396) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2007261)) (node (node (lf 10537312389) (lf 8634058105779951190060) (lf 10537312389) (lf 10537312389)) (node (lf 104465551409306) (lf 1103503967247908926) (lf 104465551409306) (lf 104465551409306)) (node (lf 69825498701855) (lf 122060287705182) (lf 69825498701855) (lf 69825498701855)) (lf 3244321)) (node (node (lf 121506840682651) (lf 119860995244116) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111478853827) (lf 101164197412872) (lf 117111478853827) (lf 117111478853827)) (lf 13134568226422339960868) (lf 3359063)) (node (node (lf 2617548835) (lf 9371981942711529554020) (lf 2617548835) (lf 2617548835)) (node (lf 128657491845314) (lf 7305604288900155785236) (lf 128657491845314) (lf 128657491845314)) (lf 69826438291503) (lf 1277980)))) (node (node (node (node (lf 1597603) (lf 109961632350236) (lf 1597603) (lf 1597603)) (node (lf 94569074278532) (lf 1103469879031496716) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966972615) (lf 972874286601994262) (lf 14966972615) (lf 14966972615)) (lf 1949904)) (node (node (lf 5435957261) (lf 139652204838996) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 1103490771363348516) (lf 16040468655) (lf 16040468655)) (node (lf 16711950553) (lf 1071957877524906022) (lf 16711950553) (lf 16711950553)) (lf 3219847)) (node (node (lf 10805747849) (lf 128655746220096) (lf 10805747849) (lf 10805747849)) (node (lf 1144019871287591070) (lf 118761215451216) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401457348688) (lf 999917877686157380) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326257)) (node (node (lf 6375612447) (lf 139653278580836) (lf 6375612447) (lf 6375612447)) (node (lf 127007486173379) (lf 5534689831825006821388) (lf 127007486173379) (lf 127007486173379)) (lf 135805726941351) (lf 3342697))) (node (node (node (lf 13221568645) (lf 9150593952646429409308) (lf 13221568645) (lf 13221568645)) (node (lf 1342097980676988962) (lf 1103472078591655956) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 15101206673) (lf 972865490777276442) (lf 15101206673) (lf 15101206673)) (lf 1859795)) (node (node (lf 14027202705) (lf 128658296356966) (lf 14027202705) (lf 14027202705)) (node (lf 106114751766673) (lf 134704671277094) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066907) (lf 936849889374634032) (lf 122610245066907) (lf 122610245066907)) (lf 3293449)) (node (node (lf 1269787) (lf 8634103152771341254720) (lf 1269787) (lf 1269787)) (node (lf 869299194305118384) (lf 972858892499451912) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1013431976446263456) (lf 122060287049822) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522881)) (node (node (lf 14966841503) (lf 8486529211176512684116) (lf 14966841503) (lf 14966841503)) (node (lf 57729796874249) (lf 8781316788803793485836) (lf 57729796874249) (lf 57729796874249)) (lf 1925227) (lf 3506547))) (node (node (node (lf 13490069641) (lf 139649520484396) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416805) (lf 1103473178237517846) (lf 59926672416805) (lf 59926672416805)) (node (lf 46734814781461) (lf 882806692772347936) (lf 46734814781461) (lf 46734814781461)) (lf 136905775325369)) (node (node (lf 14161240211) (lf 125355869110316) (lf 14161240211) (lf 14161240211)) (node (lf 12819341483) (lf 134703463465030) (lf 12819341483) (lf 12819341483)) (node (lf 14832853205) (lf 909835988728627270) (lf 14832853205) (lf 14832853205)) (lf 3277077)) (node (node (lf 1286173) (lf 8412670170690432434248) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 828753600028393480) (lf 15235326147) (lf 15235326147)) (lf 8634112179769926238370) (lf 3342667)) (node (node (lf 10805813393) (lf 8634112174264247173210) (lf 10805813393) (lf 10805813393)) (node (lf 972891882211819656) (lf 936849886958714892) (lf 972891882211819656) (lf 972891882211819656)) (lf 129207784521898) (lf 3473789))) (node (node (node (lf 647185) (lf 136352864600136) (lf 647185) (lf 647185)) (node (lf 846771849111306380) (lf 134700510019610) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834291348) (lf 101166076461092) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2089087)) (node (node (lf 954848892909928580) (lf 9150593961442522431532) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559213) (lf 134704671522884) (lf 12953559213) (lf 12953559213)) (node (lf 140202833862875) (lf 130854232637544) (lf 140202833862875) (lf 140202833862875)) (lf 3195173)) (node (node (lf 121506572230797) (lf 128657088397396) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111478853765) (lf 855758702970912776) (lf 117111478853765) (lf 117111478853765)) (lf 1099004218327990436) (lf 3391835)) (node (node (lf 11208532131) (lf 9372063010803357253738) (lf 11208532131) (lf 11208532131)) (node (lf 5436465223) (lf 7231844334202947633172) (lf 5436465223) (lf 5436465223)) (lf 13503584176538449985582) (lf 125354795368476)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284114751620) (lf 134702523580428) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53331750412361) (lf 972881983183503382) (lf 53331750412361) (lf 53331750412361)) (lf 1704112)) (node (node (lf 3288604689) (lf 128657491050586) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 118758262661156) (lf 12819226791) (lf 12819226791)) (node (lf 51133398212635) (lf 8191246172719034187814) (lf 51133398212635) (lf 51133398212635)) (lf 3293443)) (node (node (lf 14563844233) (lf 8412670166292385923136) (lf 14563844233) (lf 14563844233)) (node (lf 175926223028256) (lf 122060287205470) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212121) (lf 7674755370644922777670) (lf 123710025212121) (lf 123710025212121)) (lf 3473717)) (node (node (lf 4228112407) (lf 139653681234026) (lf 4228112407) (lf 4228112407)) (node (lf 126457663258823) (lf 6124985642184786214924) (lf 126457663258823) (lf 126457663258823)) (lf 1108016365720846502) (lf 3457387))) (node (node (node (lf 11074183301) (lf 9371981903129110954012) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 1103486372243030036) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 118759605092378) (lf 6107603027) (lf 6107603027)) (lf 2040053)) (node (node (lf 1812111379) (lf 139653681234026) (lf 1812111379) (lf 1812111379)) (node (lf 864788446912544912) (lf 1103512761730449446) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867162) (lf 972886382974910512) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244301)) (node (node (lf 1270064574955216914) (lf 9150639008433912496192) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 869298094524989600) (lf 972859992011096072) (lf 869298094524989600) (lf 869298094524989600)) (lf 7181475939) (lf 3162439)) (node (node (lf 53330676293661) (lf 9371981933915436531796) (lf 53330676293661) (lf 53330676293661)) (node (lf 119310502125765) (lf 828747003226963980) (lf 119310502125765) (lf 119310502125765)) (lf 61030076604459) (lf 3408249))) (node (node (node (lf 1206980094371930116) (lf 123158187999296) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 11068532857727317475340) (lf 1103489670912180246) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12544200348022960848916) (lf 7305793446681575456800) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 136905573990584)) (node (node (lf 5704425491) (lf 139649520484396) (lf 5704425491) (lf 5704425491)) (node (lf 12819259563) (lf 16443441336) (lf 12819259563) (lf 12819259563)) (node (lf 14832803997) (lf 108864000032838) (lf 14832803997) (lf 14832803997)) (lf 3277083)) (node (node (lf 18143888187405) (lf 9150566955237920948296) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161633475) (lf 7305676339897124077576) (lf 14161633475) (lf 14161633475)) (lf 55531981545509) (lf 3260753)) (node (node (lf 123705863938193) (lf 9372063002007264231514) (lf 123705863938193) (lf 123705863938193)) (node (lf 1486246156383641666) (lf 7305766414088694906892) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 7315693613) (lf 3383707))) (node (node (node (lf 1216014783430770704) (lf 1835104) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 3288719399) (lf 101165808181280) (lf 3288719399) (lf 3288719399)) (node (lf 6375923735) (lf 891802893152731172) (lf 6375923735) (lf 6375923735)) (lf 1720444884831944766)) (node (node (lf 253975) (lf 9371972904725949218860) (lf 253975) (lf 253975)) (node (lf 4362592303) (lf 1103512763743715396) (lf 4362592303) (lf 4362592303)) (node (lf 140202699612367) (lf 7674737351848366751806) (lf 140202699612367) (lf 140202699612367)) (lf 3309863)) (node (node (lf 103914386137229) (lf 125358956118106) (lf 103914386137229) (lf 103914386137229)) (node (lf 954873085387358340) (lf 8191237149027105013768) (lf 954873085387358340) (lf 954873085387358340)) (lf 61029942616135) (lf 3408225)) (node (node (lf 11476983971) (lf 1103469878763061256) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 101165002719252) (lf 6375989323) (lf 6375989323)) (lf 16040943823) (lf 139648446742556))))))
set_option maxRecDepth 524288 in
private def p32396 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11ba23ac64308e9196e31f865a9d97191c6da4d7d86b235f26b5c0351ad53b261518e149c8339040244ec7817e056409c4ec58aa60062385c7af0e15061617b82708307061433981829d870a0404f831b05551b7e0cd86df027135ce2938d729d83029c0364ebf849a01ba75ec759084d3aee14082ae8dbf1b7c11d4eb98a4a3ade0d5850a8e1317f434746df8e121b7a3abc72d0ead3ad635d86d98f961b62759c01507093ac60d88e9c9d5f005400683cb07053ab606480189d57069c0464ea9802e0e12753c1f704353a9604080850a193a8e14e8612894700d402c449f8946127c6a746cd881a186a03fc6cd00fd1bfe04986fe9d4302dc74fc40b01193a7605b8e9b881a023237dc6fb00c11b5e3d486d69d330c6c0e04e978e7e1aba74ac6a11ce13a4e36d87409d230d2c7324e8f93ba13ac4e54e8d8eb210a2745c7410e9f1f343a74e8985220232363c07f0d8e1f2c357804d00060882743c2bb01193a16149808c9d070ecc21148078636201a740c40d0a1939fe20d850c9cfb16ec6a74e7b88120fb273cc01d00c11b3e03f86cf1cef1df43d585f89ceb1acc3834e7381360ff434d4e7187ea0d2c737c3ad072139b604d84030b061a6a365c6cb00fd39ae14e85a30c251b2e3658e698d660132733c3c308711b46368807e9ccb16fc1f04e638a2635a2730c6b30eb91a6e1d7869a9cbf1b1c03f4221844208a23d9c7d30f66189a72ec50f0851396e1a8846b06fd396601080489caf0ae419d4e558d661c4a729c0231ca30ed40254e4f86360ac2726c513085137c6005807f1be21a52725c2970c251cf63dd873c9c9307e413a47478e5a1d1a37dc6fb00fd391e0fc82168d931b2403f4df380fe37cc09c4d6980fe10a46b486c69c8b0a5c30b4e439c560c8a720ce11038138fe048805d1c7b012c71dc6b30d7d38e6264844109ca129a71bc4e513c91c263d487089c6b0ae410b4e338ec61cb43624e31881638be1a883989c5b02a413782be9bff02a41378dfe9c571f043994e29852608aa713c6510cda1efc3e987d09c4b0a4c6ee47818f021462711c7e10eef1f4c3bb4e21854e387e2f086188f831f0c3e04e1d8d9e01fa70dc4310a7138663b987850fc91d9e3e987668cff13ac33f46a58d4a19b270bc5a91a991f763ef87dd0e393856207808c9c2708e4382c07f1be21c12381c7cb0e051bf63dd86fc9c231bbc359c7bb0d65383e18c82b09c1b0b146e7cdcf0ca11c46382871105591af63e686bc9bc7378c1564d4f8c4e19b46a787b08d5b1ab433f4de98c4e37a43c34dff807601aa3a2c7cd0e091bfe0c8815b00fe017c37dc6c70f961aea351c09504aa0ab2350c74700fe1a8c36846938df61bfc34986a10d5e1d146ff47438d9601fa34dc07f0d8e1b2c349869b0d5e1d0c6ffcdff0099382e3dd87429c131bfc3be87449c0f07cc1144e058d7a1c463e687109c0710240464e0180fe1b3c15787158d421c526ffc005072137f601080991bf701246f0c07f1bc21aba6fcc29f045537de3d486de9beb1f2c37d46db8f9a1b6a39fc7cb0e7d37ce36d8df18f9a1b223a9c6df0f521d4a6f7c6eb038537b604082be8d2f030c03f86c70d921a4c34b86eb0db637ae0e184e5027537a63ef87b09bcf1a8437f479b8fa61e6a6f2c0a10381088637f807f0d421b3a10cc219001e08826f1c07f0e1e37863e586c69bbf0a7c6eec1f70455376e33e8d470c9d37661a8839c9baf00446eac017042d357601b8d5c9ba719f4356c7dd0d5a1f3e3e7866c8e57180c34546ab8d561caa6e8c201040618f232ec4910c7e0b4c32e46598c7e123432c4dcf8f7e1c6e3e9871a9b9b02d40f54dcb871612026e1c08b0a15146e336851b1b861f42354c7830d521cd418f4dc983fa0062397c72f0e4b1f7c3924dc7893236d26e2c7671b871f4c3bf4dc1837e0c7a38ec6610cfd1a9e38e831f0d4e1cca6dfc7dd0fbe1c626dec2c71aff19b46bf871c9b77107430b47b58f6a189a3b4c7c30ed136e6322868a8eeb1f7c3ba4db781660afa6dac63f0cb136ce0f085389b63189c3bc87c30f6936be24087650edf1f7c3b74dad85d20bac160824a9b571f0c38e4da98676369e15e82b50119155e00980150aad3696102829d0495368e17c86749b430a641254d9f8c9e367628b87818f821f0c3c045738c8215ca6cdc303059d366621e845a9b2f003400a837e9b2b07ec0fc82ec9b270ba41768d9183f2363e14d824a9b1b0c341744d6786b2359a6c5c41106b20fc26c4cb8b07562e1a6c3c2f305d9361604080850a09360e17b86749b0319b43c58d7f8f861f520fec1fb03fa18f26bec411073135ee32285029af3196432383a09aef185c30f82971aeb106c0464d73881a35c60d585048cbf0fd421344938926197a6b7c63f0cbd35b604381ea9ad702bc02c4d698f961d626b3c41107d1359629686749ac7148433a4d6186a635626afc40b077a141e1a8839a8a07141c04485029abb02c41e580589ab7102c1e2839a9ab310241f44d5788160f141cc4d558cda0c743e887d30e611a963e886a51aa71efc3294d518cda1dd46a7c7df0f9d3536328856b1a971efc3c4c7d30f1135262cc8232885710ac219808c9a8f1ef46a2c7df0fb9350e06b81549a8318dc31985a30b3a0a841154d3f8892112c00c423383fe0a641194d3d8992199427284410949) (ReplayFast.packedGroup 6 0x409e6a5864ea04b14fc2b64e239c46129a811c3e90bb1408605a80a7175d407e2df8710a03b007402f501b89420f7280cc199018604e280bc295057d40567308424a0271e0c3ea50118b7e17da807c29b0119403605e80c31731402e34a86b0a01310142bf8390a00f06b406781029fd310447f45005815201ba801c7e10a8a1eca800c4971add3ffe29e856a9ffb10f422e4ff7887a3fda7fdc4eb0cfe14647fcc7830fc93fde33f845d0ed21f8a7fac4db0ce93fce26d846e9fe315cc1b2845a9fdf0bf419c4fed85360c5a7f5c44708dd3fa61ac839a82cf1ba40b34fe78c7e0e1e17d867486fb0df400883869fcb0d4c1bf4fe39b6a18c42ba4fe18e460b127efc76b0fa93f760dd85329fb7139c26485189fb3135c22384709faf111c23a4fd58296062a7e9c37508ed3f460598531035635da7e7c30305a13f363dc879f0b893f2e31b85750ae6010c1aa837e9f93090c6c34fc785ea19d27e2c5490ba13f0e31786749f83078419c4fbf85fa0ba27dec4d91f713eee3b384eb0efe145a7dcc14b097d3ede1ba85728953139c2544fb58ed61f1c3294fb38a9a152c00c4fb1888e12f2743c2b31d0d3ebe17986749f07132c7c14fad8c16182404681cf086e14d2715c60b0119077e715831e839f077c0e7808c9f57122c2984fa981e211c27d3c79f0f713e9617e831e9f47090c2e94fa18242061a7cfc5490ae93e7612182e69f370c347cb4f998572186a7cbc5fd0d153e5614e8f9383f2092a7c8c68505d105960df81649f1f38e47c6c7791f171f043294f89881a3e1e21b808c9f0b14fc2e24f83887e12aa7c0c4010f093dfe053808c9efb003410b4f7b86a20efc1cc4f1183823c4402e4f79807a01b27bbc03f04393c9e05a8f269eeb0d2c1d78e969ee706ac05a8e9a9ee3057c02e4f6f8c820872728c023013639427b6c54f0ba13dae26e818c9ed3008c1d48e9787223a5c0254f6789f602327b2c57f0be93d8e24a85369ec3017478881c28473026c14281f304713d7e04b802900c13d7601e806e9d8b15547624d31893a1412690c40d0a15347e69083f90806347a690cd3107ee34827adc015019603341d0858f8b1e165431e4f5989be19d21aec35d06b618f26f9c2871be51be637c800a9eaf37f41bf4333866619d27aac40b07353d4e1e1839e9ea30f0c1cc4f4f8f521de42524f4d8c121a227a5cdf70d82017a7a4c15b03813d1e1fc87849aff35fc1644f39803a3ce27a2c1b301193d0e19582be9e830cc433a4f3f803a0ecc7974f3d80963cee35c876308513ce60ad805e9e6f183c3444f358a9215ca799c5fd0ba93cc614b82be9e5f3bf40254f2d8a7a15b2795c08b08713ca624e813e9e4f149c0f54f23850e1b643818f23000e08ea792c03900d93c6e054803b1e353c8e0cd81389e431b6c37681c09e3f0c2c0464f1d852a06dc74e4f1b84de01ba78cc1b71e113c5e2ff808c9e2b031c0814ec983663b22789c1c300be3c4635e86ec9e1f37f41c14f0d882e0e82785c27f0b0217d2784c2a31ae93c1e20b839e9e0b15242eb4f039c22070a780c351082e0e6277fc01d00913bf635886bd00bd396e0208e5a9df7102c1cc4ef9858a1c6c398831c9def102c21c4ef582fe19d2779c0ab030201b2778c35106fd3bbe00b83809ddb18fc33a4def8f0a37ba775cd95042d3ba60ab80f68daf039c36b869c9dcf0d441d0423984a2007411c4ee5807601b2771c1fd043d141e20c85069dc31a7c38c4edf86860e4276ec40b07413b6e0bc806c9db300c40364ed78862187a76ac2a31da710640464ed18d0e142a767c68705460c5a766c0a700dd3b062408e958ee61ec2741c03b1ceb02ac0364e6f8186064435d8e6d8db204e272fc05d0d7e393e35980489c9b02ac0374e0986a20e0a11cc2391cea01220bec66d0e6e0c7a0bdc17b02fa19d26fec35706aa18f26edc19d0f0935e601d8ec08fbf0fec21247db859e1c9438c471184fa093c0f8871104711f663ea87830a2d1f5e05a84388fa738241c84697833a1a5a356c6610d591f4613f8e6c8f9b0ff474a47cb832637f236fc2870dbd1f0e04e8e828f770fe472647b58502393a3d7c63f1af11eb61fb8e6e8f5719846ed44938c7e124a2e3c6630b8d171633185c48b87198c2e145c18cc61702254c6650951129633284a48cf7198433d44ab8cca12aa253c665094d19f6330867c8f531f0c3da47298f861ca23c5c7c30f151e8e3e987d08dc71f4c37146998f761a623c9c7bb0f251b563dd86d48f0b1f2c72f46918f961a423a6c7cb0f451ce63e5874c8e6f1ce439b47238e721c8a386c7390e191ba639c86e88f071e143c1477b8f0a1dea3b9c7850ee51dae3c2876a8e971e143a546e78f0a1b9a3cfc7af0f3d1e463d787908e931ebc3a4478d8f5e1e3234fc7df0d3d1e663ef87988e5b1cb43d647978e5a1e5a3b1c72d0ec51df63be87aa8f2b1df43ca46f98efa1be2378c7a90de11a563e686948e771f3439d46f78f9a1bda336c7db0cd91f563ec866c8fa31f4433647b98fae19b23dbc7d50cd9189e3dc86268f631edc313469f8f62189a005c69f00151a7634e800a8d331a6400546958d2a002a348c6910015390604c8e409d8f06447634e398cca38e233fc6610cfd15d6320857488e3190c23845798c8215e22bbc6410aed11de321847688e7190c239446f8c86)) (q (ReplayFast.packedGroup 6 0x3c4e0498f129ecb10147b24f6783623d9a7adc4191eb51f3604e87cca1e310748784027804e44225bdc3af16f543ee87d90fea15f067485750918bb642428b9c09700bd40de14a90369ee300947b844a9899212a279fc0971e7d45c614382368f7702843dd47b5813e1ed2732c4011cc93a461fe8e909c7f007471f516189b245828a6c4d7229944ee1fa913aa26b06c489a516f83624472897c0a9225d443e012910ea04b176c812516d86061c72767c1b71d9d42962678ffca08702ac8214f2783563c9a73cc0911cf136361788d8c9de700c48524da580723bca2e5c5cb1b4945ae8ad916700dd45a61f683eb088e0d4c23a4fb987da0fac1af8fb8a2cf003c00891658496022c1f551638b0e0aba8b0c14b0981457e0a5915d897e18ec176515b81060214125801707d5456620d829d0119455e20b8f7aa2ab03c423a51538c6a0b9a8a8c4870a61453e0f0908ca29b052c89e514b852608c28a4c013001a08728a3c1f7045d3c5631c85a29d87026c1574ebf9e2a04d274bc0ab00e11a4e1278ec2855f3a5c34941bd8eba0a0c3a18429037a3afc1574caf883606dc3438508986f00fc07b4bcf99ce33dc2df8cae978b2f145e78c36a28b136c2385143816e02cc29b50f1875a342a6c4d0f11b1143de17682611b25255e8788b929033255c0718818a1e343dc8784ff781c63fda8a0c36710d5397e00e8e5e9e1302947844ed9814a3b6289fc1f9043544f622384bea2770d141ee5139862e0bc41764da183fe368272fc0911cbd44de01783b10aca0db289ac41309721422899c7e9041e1fda1c3c4dd070d44c61218270a25f099401e806aa13714f484d864ea17f161c85f512d84fe37ea895c6af009144a6265843f08b5449e3b3877f0a39449633d8d470ca53c4e0128f12a18307bc86051238386441688286f2a243379c1145013a026147288fc5fb0b41098e13182bea23b12e40aa511b8a5219d288cc2170aed445e321863f09353c460af80931e2144362fc832b22192f160af81591789343e3198db48e6b0c8c28e87830e69342e68583b3076a3492685cd0b076e343a88ac3b515e1444e16290571b31443e0af910ea22307cc34a510f8126017a886c677062d442e07386d50db93ad60168eb49e27057c7894b7b87562dea884c25500c1441e14686faa20b1d8c213510385ea0552880c723059543fe68683b51a5143f658190fb87520ebc68c50f983e6088287bc3af075a34ca703c2851c0d43d681486509b9f373c1634ebd8f0a3af282dc4cb20b53c0e7818e58a1e71c6c16350f19a460edc6944b7b874e2dea877c6770a1543b629f85db0ad543ae2a385748e971d2c3e350e99f021aba873c53d0ad1169638d82ca8b43169431885a0a1cb0ea46674c3584da085a5e6c4bd02a92f0e5e18c3502ba2f325e1c15f02b22f0a5a1c6410ce92cce1a583dc96631efc596c71b05892cae5958b331652056c5984b2b96562cb40ae8b429657057c0ac8b2aa1c743545b250e18ece437e3bf84cf0a313a5e00480031d2d437615f861ea1970bd486550db8046012c86cc36d0e761ac286bc2f705720cfa86ac3ad0766332a869ce590d5e089c3c24f6986863da269dcee1058934be83282c499573954156436b8e760daa654c6451b69327e6978ca9193e15fc6554d2f9a7634b42c08d2e9a77160c2c38d3aa1a30c0c38e90cf863a433639b87e6a19713640a58186a19319d426f837ea18f098415f50c5861a0bc419d50c389b219d274ac5470b45372e74a8dcaa0ab19c482a45cf8b9a173c2ce50c184fe0882349c693045142d617982e89d6b025c0ce815d0942017c75a90b4a17f0a3411450bd89be11ba734ce690eb942ee20c839aa173021404186870c2542de1a983e8a16b02fc0ae813aa1670a0c04a8742a163374411550af894204fa856c3610c7942ae25c8d66a15301041c0838508d60f5a853c0d3020542960528058a147077c32a50a18c7a427e20a85c906c20faa84ec7b90f3e17022adc7190e461a7c3e4855b0c9d426e3df87890ad142661788674a12f180c84ac6490d113b761ea8edd07b1424e2248380a1230d9c847c53f0ad1423626e8534a11706a480744578c4a115c2b64ff7899e3fda844c5470ae53f962ba857300863f92252c4c909ce12921bcc37106f20062759c00d1d65421e181831ea10b122c7ec508396ae32241d48c8aa103320c64685bf192d41fe3db8dab058941f626886a4a0f732bc5ee8251197941e62a28d4e8e5719243955077850a1e1283ac6450cb541ce323865aa0e3404c28c506f8f621dac22d506d8a0a1a3a5fac5fb0c312fae5fa8beb02b62e92835c2c720d31c8c833c7c90ca541963c6871ea0c7036c0c5506197e6056c5ce416782ce19b282fc53f0ad5417626786a4a0b710fc22e5059858e415e391876ca0ab3dbc13b4f7587fa3dd27d3cfa70b85414e16886530d561f22828c4e7094d38ee00e804b1c7639e2827c1d9067141360ed81889fbf3f7c22d504b8bfa186a5e7c15d179d411614990449ba719842ee85e31ba5412631e820505d9411e13e8e1ca08b07dc11650439c9a0bec036504183de1a4281fc0b3066a0afa81ec3ff0f0940ee14581a30e8540e6054826500dd40de059903583520232819c0b3206306ac046502f88320e7a816c2910ba2092a815cbdd004a2ffa814c7dd0f79) (ReplayFast.packedGroup 6 0x18bc32082e705fa198c4b985db213a38846aa4813854e18620b4c97b23d225c20b3c2f3233e12c4915816722a646bc17e8315064205a440980e31082204432987bf0f921c6c39b82c5063a08241538270902741ac8e589e68b7b194c3df843d0f6505a617984b1233e48ac0b39153062a0c840b485bd0cc6204a190c4d523720234743843704ea3dfc29a416982ce12c417991af02d20c842dec6411f5e12cc17686350c723d348df83ea864316f419089348b7b27848d9416985e6454c18a85bd0c823ebc25982ed0c6a18e47a683eb06a63a1c2bb82750412016c07182c90e421b9c0b481bf10fd16f633180e3240a43846de4167a33e48442de919f02ce198c41191ab0c82204e82e86a51055171e2ed891282cf198c17984b10b8e13548d5915d0c8204dc0a880e320d6438433681670dd2016c0b18275037614d42048e868b8f16f4902898c8b7b467c25885bd0ff6467c17992290b8e481449f45c78b8e26722dec2f30962467c914921b244a205440986530f7a0b542de522b8106022c15983eb04ea32b6008806c8b7b3514331843d09d61a7c33d85bd195948a615c827104ea00ec03692278156187a912c82b105a488e32987bd1a8a4886181867ea43712c490d92051231486e2e380e3037e26848dac3032391171e17985c6a367469c33191998cda038c8cc51a78bb6261a190c91921c2198c17981bf0cda038c39b86e9230a05a409b805b05d609d417e8320a1c3176c4ca45c7a34e0a9c2e3921a86430a9c19050a18bc236ea82ec5db1049278633189131063176c82e45c7841209c2258c235233e0bcc1ed89e10c8246ac8709097214246bc7d784b1096646cc17e91b5106225c4486881f12f2370439887330f361f0439489750a8a171c327921f8b020b3a8dad1b3243e46d442089e701c6472a90fc23507b646d4415909701c624644c68999037e1514163871f0e361e7c39885c724330c7c2f082fd0d1d46d63f791b5054e216c8d3887ea36b190411f823d21be0fac00a8361243246d431a90b509360b5418a8683011a040c30d80b5016204ca870c9e1047e438290ec3eb242b102420a8616a1c3485487082610aea0d8484f83eb0812185a90dc0e3238148661bc85730af20d8410a8018a42f08241625215a42a43ac00a826121be0faa90ac5470aea15cc10a921386a600628d5c4d51f5d469e0df8e42a1bf10248d54cbb889e054c25f49e1997627844bb823507b63f3265dc2f321be46bc15c823f047a469c65d90e0a34f278411a919f07b6484a4f0c2f3233e469c4dc883b01c648144f88eed09aa2784163920f8e421dac85251a792e60bcc86f91af047e08f48cf83db241e32ec41289971322038c8d34cbba41632ea907d19f241b2654412920581c641aa8d3c235234e46443ce51af861a46bc34684b31cd718d46c64cbb8c8e39ac65d520388120faa735c415213e08ac73550e18c3e18642048ea2a1bf08d48cf82f307b6437c85090e11f9a484c4bb493ba13624ea870d20d12e5428631f864522fe3bb434482df0962428286fc23507b6437c4b98fcd12ed437e8cf82f307b6483c77684d5046a43847e68829122e3f344c590df133d438611a90e1126e27cc4f0883b21bf10f40df84eb240a437a870c913046a438441a9203107a13ac3f0916ca1c3038c4c38997037e13ac87090a4a41f08d48cf83db241e484e7e692119052038c835899ca41f08d48cf83db241b265432987bf087a4812905c359241310441f552078c7642d2902c76708ba038c41492038f363e14412519f89b2052c8cf5153a2a61a32900c5db0f4547fe18189aca3fb06940d482eaa3f719047d751f985aa04aa8fbc6630a7e176c6c0cd810ad54276331853f0bb642728fac5ad115d47068e08652a3e7190c7d751f189e21ab28e5c841127e06fc8e551ef9ff2145a8f6c089062d3ab6237847106a63ab28f5c353092211ba8f4c1bf23cf0c0c0ef51e5816201628f1c0db058d478621e87a89c87390c3294f858bb63e128efc3030cf947760e5808ca3b7198c2a287b3231947661b091bf86a615ca102c20503f215d27c6cf8d237d475e77082c6860b0c1437d51d586ca15ca8e9c1ad019e05526d8c5451b61474682b845ca39f0bf48ce51cd84120d942bb51cb85fa472635382c6a38f151c65b51c5837e05a28c3d18708b932ee11585a0996f191c2ce4c53996e314c2898cbaa38707441698338a38316943df51bf887e12928dec45b09020e9428b4d898c8a3d324abcd8912ad46ee6a2867ea37346b47a651b7808608728dac63d05be1a328d9c68d0c6a42d28d8c011043946be34691ad8c5219d28d5c4150c353afe75f8132a3530adc13c5029a052194a8d3c5450bc6171a8d2c1f90aed468e07190a4a24f038c0df91272149468607c8482a33f12fc3168fae906326cc4188923138246760df81df83be194a8cdc2150aed466639182c6a32f293451f867914a146563d4879ca327069404651919b560b1a8c7c6611c4d46363df8650a31704bc1e6812aa313038c2309187a0ae0b2a8c2c1bf02c5460e21e8d4ea3030a7430c517f8c8a1a328bec0c901ed45ee0d281eaa2f32a2c592851316353f3633185db0a7e3f320b3c0e302cd45de33086a4a2eb0b5456f5109887a41e2809c1bf202543fe04e8f3c9ec3024c7b04df3833637ca84dc5a92135))) (q (q (ReplayFast.packedGroup 6 0xbf4175478b9f7246f22b6cdab0f160b24925856c9f7349247dc524d89ae4262924c167248b135c3219098a3e7135c223846f1fb242761a9804107013ee60b384d7213a3ee23d0cfaf0f4142768f987a09f73059c22384d7097e45347dc909d1d5a491a90ccd7d0b4142760b3914d1f7220ac7dc891902ce111c26b84bf1d5a49247dc83db131a176c3319245037e1e8c84e8731243149264ca8fb9a492059c8a69251088e135c25f8ead249a490426b844724a611bc7ec836501b644cc7dc9024a4a7490429f866b091e200c40b820f24a54936920853f0cd6134446a820f24aa3f6492680db1f714956247894924a716bc6a64305837e194c3df87c70f921b8c3c18737230a059428c851d1b8203841fc84ef012e0c12928d24911ae493e33186a4a49b135c223846f06ca40947d5c20f10993ab67d583eb002e00442458eac9f5710247d5524b86ca036c23a524982ce135c8f95247905613444c65245a1c2198c3ea8783037e146427589a0a487027c86047dd8606194c8f387bd0a221f72920c98709a2209291fc91109a2202291ec4d7088e48ee021803f08e93efe38e81371f7d48e61818d54a46748cc4b752378bb625ca8d2d1a5049548d61818ef8a04f176c813908ea46713244b852318bbe1e8a422c20f108948be83c899aa45b08ac2d3522b86ce253a8d2c54d2349428633d90a10a2d48a690d89dd120627dc33292278bbe1a9290dc4cb099e272a90ac5e30cf5484621f8fde9aa71ecc6a951d18996133c4be51b5837e46d28e5c6290c5616720b3c167237b48541f651bb88fe2eca8dcc64522fe362434483eb213e0d7c25f82e10c7946be2188f62a0b312646b74461a0b211828cfc2d30cb54666275867aa2cb054418a84bf0c661a32832c65305fa46ec3de4fb9a0ca0b2a7c5c1bf06453916722861e9c97392c30f47738f061dcc3b5843d09d646f270bc6391b252cc629d82090ae928e621e89e1a3a20b1a4c9c53f0cc60b1438f87190f1a1a7c22a9024900b083c2e0cb310ca512c632987bf0f121c6c81284590595115e2b2864e84bb1914344416782ce09742e087a1096225dc46b83db100a25cc29f88d108ae25e2402c8d7212e25cc29f88d112ea083c70b47a1902a3882258c16704ba20143d0882907b6201425888d7104a14fc401882b08af083c3228457058912c641284b111ae198c3db8dab22ca200a402c4d905ea46e47dc47a184ba17040b387a101c6134c4c991b302ae236c163820f100a1c8c1f5866d002e0054008821f01ee28e23d0c1670f41207e2f0861688af115c38f47a191ae198c26991988f3b038c16345c185e246ba22bc79f0d1217842e0425d88ae059c12e887b098e1e743208815213238823ced04d09a620a426386690cd60f6c412853f0f3a20ac31f8eed213220141f5835f06c212fc16d843d0c7a191c8ca89e08f3b134c41284b189a6200c107853f096219ac7c5879d0b8235342f085af0c2e10c440b445788ae25dc0b3881f08ae059c3d0519d883a178430d47a187b6482c46b866312f61ee43cf87a112e642742f086170c3210241f580171c5216844ba516b854e18726bfc0af057d115e12e904d1afe20a40b3881f08ad278641687a1104d115e0b3825d209a35fc401866320ba1edc3c5882513c214fc10784571a9d4596412915f841e0b12826c4d905ea457a6bfc167103e059c8268d7ea15b0d7c856504d82ce207c8265119a1d61684712861ca09b059c07189e09c4320141f549e18cc636f446bc5db11ad207e90e8815802e00447104805811602148b247a18a8a178c2e0470d816e0afa190c4310c2d09760b383db046a44644f08805098e4674190825d103e15ae8b58fb905ea052c0c4808b011236b40ec831684bb19ac420897711a225cc4bc853f1f0a083c3ce87a10f161c342b5825d0b5e0a9c40a432182ce2014263919d09a6413419088431051467631f909923394136415884385ea052c25f862d0ce90c861ed823502ce45ac88c89e1100a131c26784d3064220948268986900b20140b3911913c225dc11a83db1f9a25ca402c1672232278411a83db233e472c90d92112366210c402883b0cc24896107907ea423484490dc4d90296426431684bea4233f3441251cb82ce44644f091cb1aff46cc071899311b6267c10786611afd472e11a83db0cc6038c7e688d71b7946ce4c985df11b546ae0f3853291af177446b504d85ea052c826519f82ce46768ad919d07d6005c8c0c24b052246028cec08b22cb0afc86f5119802600548b249e1a2ce278400b8e2186c20d4c88c49e1840a006249fc4b1103e210626889708963133c269882282cf467c179816707b612c4914887b05e6131c776866b099e134c4118829105620248d5862f0c820b9c41282fd0a7e194c3df87c90f361cdc2e0831d0bc20a9c30d827104ea10dc77244b1a33e059c1ed8235096221ea40aced7128912c617984c71dda133c2698823105220ac8d58641104a0c867c28f8b0f39059e179919f096248ac0b38eed09660bac176863905820c8440a8d891d0e02349138274902b48ac91483168643020404483eb00220d4c036827702d315cc10e416782ce0bcc8cf84b1245605a48a991af05fa0c541908979121a207c8ce897082d3059c4bb919f02ce207c8cf816705e612c49148979121a0bcc1ed81692356) (ReplayFast.packedGroup 6 0x52c496891b135124b631a919e91b313ac85045e3a39e47343d091d10bc60bd493182f511b2385c09b899e9237126437148d985ea385c09b814711b24224875891b0c8e010c1b8927500312366164892d05924844941928d0bba414421f8db111b1246e3239089123643aa496c7d50ef61e8c3f0896f10fa1f543bd87a30fc210fc496922e92df25ec496896e933f0b244cf898112ee414421f87790f521da429d8ff08f434a548e687a1239e178c6548645110a198c4e59283251a177421f84991f96232c92a84e51662082410b82c500861c642b9853b0d3d2cc62ba90eb0a76372c46c49cb910a47348e785e323a221f433187d50ef60bd44e581371c711e868e682f50f42276626c8eec935349f46c78d93001e005c1bf8576925f0de42b9492d89ce414490a89748f4347348e787a10c8e3b2c84490eb0932246e0218fcb24aa085a3d0c2f5239a3bb426387a10592178c8e789a90faa272c3bd8137123638e44ec91091359246e3ea877b0f461f84497891b2442442449649a985924844941928d0bba139c21f88c311b2400c8b649a78aea15cc021893b9baa0dfa48dc8e1134e246c8ff8dd2925f4144273916d12191e862f187a12399248e22e893b20e11e868e782f50f420b244d487a30faa272c3f0877b026e248c71c89dc92471e844919051244224ba4d4c2c924224a0c9468917087e139c8b687e10e361ecc59882c4924726a441b89229fdb0bb47f682e888a3004c00b84508bc7178c94091cf252a4a1c336872312e225f416288c91f43082494745e38bc647346549075239e0bd426391d102963e0e0938fa09c2f49f470b857500863baa2f1c2f50bc647349408f8313d2198c4e54f83a502178c8e682f50cc2272e93e8eed0aea131c104907e8bc747348e782f5026e052c0a192871f064a048e889cb12e204dc3d187e1131e48cc1698eed0bc605bc7f7867c8bc717842f186170c32272415a85471d4232da919c7d50ef648ca4e5d28713953e0e0a59287026e473c94091d1253625c44c7866d0e461e8c3f087310e4e3e0c47589290606477c162916d210e366c6e98d550bd246160cb92429f071f543bd87a30fc210fc7c18e7d23094a6e94391d12502272e3ea877b1366272c4f49233887e48ca94cc0850a15473694a91cca52f1e8c3f0867aa4c30c3493049f78cc2198c4fb529589b246f2949c41307d5459e06d8186a0cf493c48b4ecd8296136417a906b20ce036c39b8ecd030e003c0dd8d8f063e18ec17e84c322ce0baa93fc609085a185a919c4f1094d47468e89232a39b49fc8e891cd24ce260c21f91e3133a232483c8365211226628e6d1d1239a4a0c9278980a39b19948e652918cca1a9293fd1cf12f24a34919927f0d494a3e1b28578a39b10fc32987bf0e361d9c3d982c5225214ec8e64fb59f6a44a234ec1391bee1a726cecd9d0ca54a364bb928b8bba2342766c1871d9a062a944c00f002e0dfa943c6650cc6272a942c6090a090b2633182c8a50726042ee88d2a0a310fc82852819316177446a527f8cca198c4d4527d8c7215346c7527b899e132c4e65279939a10fc4da52779de604aa93ac01308a24952122d26d05cd081e10382450119498e322830d24ba36e420d92630a0949ce209850aa4e30bd46c781870316003c0ee806ea4df0ba4936c2c105860062930c2e90c6a4982735ce6b24b949ae1868338a4d31f3c3ba8e38a4cf199433189daa4cb0a44125526383621712930c30d1b5a0bac92fc29d0d154976186868ca4b70d4c1f552598cf6495e6df82c6a4ab1904160854d0c7948464cf85dd11bd47be8f7867aa3c726742ee88dca39f137c8dec2f5168546e60ee833a9d5b10ec7565191826e0ba2867d0cf0cf946168ef89109c2f15cc70b85789f7313c433d47b98b46167c3cfc4190731171604381b71b5912a68ef8303219d129626486630f9e1dd43dc879f09ce12a425281370c4a171435682351f71418e06d906a9d5b478c23a494184123832385c1fd042d0b26330866513b9097e3db87b91b561c2c164825f00b6418a49dc0db0376061a464c665242120a6275851690230d842b947a1899e13244d4478b89222672182c35307dd01ae01c806a82cb46f40b384d702ca111c75684be82cb059c0b283050dcb1244371c2d31add0c160b3864309ae05947d791b9229a1e2c3d084d7088e12fc09b91b3131620a426886e30cc21edc6d58305126e1b94464820f05910c1626886610faa1b9c37283048dc7250448189f3041e1b9437183048dcb036c2488fd882cb059c92281648dc71b946d582c882cb059c8a6878b09ae190c0b287a11f5e26744c58829212e135c22384bf026e204406d916908ea10541b2868f239e1b8a0b2c78b02ca2672408c811060a245a408d1910dc905960b3878b088e135c8a684bf026e262c0b2893b1021059626b8447097e04dc0b28916927720a40b2c4d102ca267a371c9371192177c49d430589a2461212cc5df244905960df91770ca61efc3e486e30e6e0594191825906091e2e3c591bca3d713244bf478b82ce111c26b878b23d64872929c1a31d7948b64c184c9131920de273916c906720cc4e684cd106d20ce26484d11065169e6c786350b4e48b46d0829f05d5363e1768d8f05d1494631a82e8a4972444264890e9097083c42547f389921fca924c1371f73)) (q (ReplayFast.packedGroup 6 0x1f7626c8775245e18b484c4625900a23bc47085db099e45da2e2c25f0c4a17144e1880511de231c2ed87dd1a95171631286770cc2097c2e2880511de20c447045c585ea052c26c8fed0b8a48ca312c4a504be270c2b6c80511a5097e2b685bb0c4a04dc12f46258992199424e89a52142269431288f684bf16ec2b684c90cca127c26f89a505ea0bb411a929d134a097c480456d893e16ec4d289c324ce23c44ed820f0a7e137c2b6922d0f6d270e0a582f505d2190c223914d245e1a1482449238bb6270a252c49f0eea16ec25282c9112e48a42ed88c9100a23ca252c49f0eea12942d3c805120512963ba897b099e0bd40a582ed046a136433185db0f6e3f343b483db0986458421d84e31245127e3ba85bb0bc60bd44fb8b3113ea278c47e89bb13e2133c2ee849f0c7618e416087a30fc2169c4e9843f094a39f494745a793e20bd40a584d91f7a130c27192150cf627b42f0920b0b4d127e59885bb0bc61dd44fb89f513c626ec4f888fd0bba133c17a87a30fc23b344e984a5093e4a3a766c2f502960ba417e867e9327264c83f4b318b7626342dd89a5166134ee3ba89f38c7648ba4d2c5df0bb6240247dc20f22be4a0c38c869f09c610ec7de47758eea23ec2f1898691f727cc3ba85e305ea23ec930814b23e6400c4d2498b8c12262a4d2c9a50d4923ee4f987750bc625cc2678d3b11f6198c6a64d3b93e6178c3ba89731a763b348f984cf1a9b400c3524d3b899e24dc33185dd0d4927ce3ba85e30b7622ca4e8ce330845232626785c10f4623242b2918c9367028c21249a38c06425c30c89199e3a185a47ac7390d75156e05182831bc5115e34f906f0ab61ef422b82c491c716a445347758eea246417a92610296238c4d1843d250e354c29f88f52436489a4d1d2870b76178c4f3927924f6400c29f8d4e91c70bd43ba92610296246494389b311c6268c29f89b5888223fa48cc77513a2246426782f524c2052c09b8f8f136a177c2ed88ee936b493c4d8c80511dd247620083dc923327443ba82f524c2052c09b85bb0bc6400c267843d11ef499c6a7853f24d2276a3bac9190b761dd447b89550cc624724aac80511e9247629f85bc91ef16ec4f388f7041e10f429f85db0cc6264c6a74775936626d448e88e3139e198c29f820f1a9a16a42d789b112aa1cac301909705fa0c5418987751df213fc15389f3011924662f19003123227442678d3b1d9a352e2e0820f24221a9269dc5bb166326744e884cf0cc614fc8c149198bc6400c4e88919099e419a4f9c4350c3924662dd891893a316ec4bc86530f9223441078fe0939f177c2ed88e69387193c6a5905e88bf415c22f498b8c16369c8dc808c8d5b0d9c4a445bb8b76178c4c385bb0d5a262a47fc20f1a7520de22084f11c461c72356c5bb11aa16ec356883691af0c0c4e748378a7e198c10782c50e321e2c4be47cfa2fe467c282477593461dd42208ee08f17110434f4775a2be238a356cb3124c613647ef465d841e215a2ddc8370f16178c17a8157138647ac32e85bb13a213248d992488b77178c41b89c323d6055c3c5865d0592413c46b84eb05ea269435682f5094a1e8c3f0867b093f16ec24f46ad91da1774356465d85920c644ea89f311fe110427284c90bba1f3c83c877513de38e43238f210cba26f24e1c837209e270a2b6c7a9087615b24e1c5e3106e270c8f591d1253646cc33082f50f461f8493a867ea49319843d187e10cfe0bf43e787751c72492409b8dad05220b4c19b529b8cc20bd42ed853f10fa127c25249c3906e1e2c2f191eb1386413e26f904e93870b2418c8157253e400c3e7877513864a7c3db853f25424a6a4e1c9dd138638e42728f218f6e1da43d1877f214a41c428b8ec70322028479052a188821ea294fc4cf099226b294dd1e113591ab6356927585fa245a8f5c837166318fc598504f8cba18cc93e491785a6413a41bd2750bc620dc8f5878b1226265c275900306061ab241bc5e30f1649d494d9003122e132416487a30fc220dc94f449f89921f3c3ba849f1c714a7e26482c90cda1c8c8af88de922f0b242648917253b14fc850529b8f1649d4487898511a613ac1079282a49338e4924867ea51f139c94b425f841e097a941d16d1b7f36fc162527d81e2124423845c38a7e170a93ac78b24c7052c17a922f0c7615ae176856b0b8a3fb2824d0491b1d48ce0b384c08ad713640a5856b098148be26c814b05ea3ef426185c524e5269626784c913494846332866311dd34be1078d2f20bd47ce332866313a1467e6dc841b22fd3fbe20985048f171e2c46dc5e311011e2e3c584c711b63f7e0a582f51fdd236e88491d08f173f7c6e985e3200619348cf88db12ee260426f814b088e130c3c591f291b719943db8dab22be236a8ffc4ff239b130c0789168a33f178c7ef90030cc61edc6d5910922be23427d2c4e31f4a45fa884c49119513f7e6e985e31102133c8018fdf2456236c10791129fbf133c88483670cc610f47ef51098cc61edc6d5915f119542862208d4ea007235c8d94ff186ba0e827f7cca91f0641d27ddc2a12161385e2b98dd58086085a6e9c499195136c63298d470cf92cc626c90989397022421c49a9871634a24cfc08b053a41b24b7c41b0a0923663bf87e111b124b620983ec8f433eec6cc45e3a39e0bd48e687a10bc6) (ReplayFast.packedGroup 6 0xdc8b984dd049a055c24d89e6a307272c2845173931a0b528b4c1a91fd93f762718fdd063d459e02c812ca2c3122c299515d8c8215aa224c373089211d28aac5fb0ba545367ef861a9a3703bc02249f393e6263a68bc1b705d1262e68b86791a3505260a4898aa19320541f54fdf81163f7a7e6cfcd2379428614882970ba5272e04089caa0f327dc833c8f90c3138662a48575204a38626f6c0871bd9417e47c8f309f9b136426e825f1f3e3f3482bce47209315248124fdf810a0afa4c6c64105f224044c64f7d805245ca4c6c641131a426270bc63903f6385a4c6c1d9131926860098f7c931b0be40bb9049057209d419d82e30306036c7ef8209131a47044d0498d85720bf4263904f0c3e10744c688298cfe1f943c18828a09f194c3de8d451c3e19f2824c25f0a9213647ef8fcd1c8e40960218572a00b0d4c86f83e89fc30fbc2a583530aed3f7e0bb82f91f8e3e7c12f4fcd8a92174c2eb85ff102a0fa27e3c2b904f1347e1ff8d1e939b0d7c1f441cb89e213ac4e6417783963f1c0bb46a78d4e0b127e3c0690ae615e431c854b0a9a09a46c38147003105de32082f51202097c2a485770076085c6ca81770ce93efe14f822c9f6b0a8c3094fad874e2e1a78fc4d91e3d3e1e6628cef0cf233ca78fc44f02923c7c790d29309853c7e26c84bf029200624d5c441087a26aa77cc145097d3b362fd8fc49cfb007c0254e2381a618f20e5c03d039640147114b6587560edc5b24e238396352c30f4e198a92175c72385749b7f122c29c4d4b807a393247cc083010a184a479c8f909ca23ca69dc40d0871072e0e5826f00ce0bec320890113ef27dc30f4b31854208b24fbc439081e18624fac37f0a9615d20e5c03d039527ce267897a83970bec32085750a9643220a0c14101d2072c0c149ed839606e24f3cb6b1cbe2f624f1c7290fc5033606580cd0c79276e0eb91dc93a706c428549c389b212f24e0cdbf23bd26c61c58cdc9317113c25f47dd85f6152412185d30fba26040a584d922ba3b3c17549818a9225de12185d30bae10548df83e89203137433a48e9893604b2425c2fb028605dc046829704e91f7612185490bae174c20a824305f60adc18482eb02861804046430986123c7a15bc2fb00ce0adc13a45c5882e0f5a2dec20f1c19169e0a584c28963020c0408316893f127c321856c839f14c429c84fb039d12962178f86893f12c424f884b0b7a097c25284dd05ea1f744d885c5229e138c2d3862f21311716218922b1f69169e4d884cb087e17142d3484b84be137417a8fc3109516f612f84dd05ea3f0c25884a51096201442489c10a7e198c2de449f8ada18a424f484b829623a22b6c25f0ad713747e344b18962097c26e862f1f8d12c6252856d096225dc2b585a71096132c4c0484ba00645da258c56d094a176c43d856b120212c4265917711bd12c62ed88f322ee212c2584903852a0c5a2b6c4a50ada240c4c589b10cca132c21f85c11aa61574352498b8ada176c4c584cb2521270626585db249d262e29f8663100a16f24aac71b22bd240e4688901900a129247dc3030639129612f84dd05ea3f0c25248f7892a386a478c4971b69238624b8eca8bc71f8c8ef44a7876e2802252c5e3200623bc25288f111c2267412f81e113ee137429f89a111b60bd44c1844109e2129a470c25f0bc6400c47784a503c20bd426e814b11c123c6477897891d3097c0f084dd05ea23866c782ed24e2062400790391c9a0cfc0908538894b0bd4252856b130627dc47089a08ad70bd40a5856a894b27dc17a89c511d2236c25289aa91d3270429f89c5124a23a44fb88fa91df097c473c2f50ef3137477644a78f521de43d884a70ed604dc8b3845c91c3132c252469d89e21104711867a8bc715b434e85e311b7260c26589788bc7231c12f864509ba20c42f184fb1f12073c24b8538918f0bd418a814305d121361b3895090630c4c305868a8fab13ec347469d8d3a1dee32288868d3b1dec46e869d0cca400c912477b8eea097a34ec56d0d3a260a3bac49719511a766da849704bd178e26e8fad0d1116ee189925f05cd15b612f84dd09ee210a252c4f10949097e12f88da86d3133c4b9425f8b76097c1b4895513cd127e17a830d24c21a2c0a1898a86d31dec12f880511a9097e1b4856d04be127c34e85e3099226c22f1c25f0ada0da424f869d0bc646cc6a5469d89be18ec0a58fbd0986104c83187d4893f15b42dd89a51202127c4fb869d13e6097a24fc56d0b7624044d2849f24ce1a764ed84c92449127e1b484df04be18ec0a591ff1f790da624f856d0eea055c418884d0592231c477890311ce10fc2738d530ca615042a187bf0f7a1d9c3bb8d4522521174828871d06d2037c34e48c785920962426cd3b04bd20c626787dd900a239a34ec19b0d3915b6418877b0bb61f742b6483184be34ec31d814b245e3ef427f84d923991dee3bd85bb11b91dee12f863b093e083c3bd47d589be45a23bdc4df058a1c7c3c6902506ca455212fc25f109a201412f85bb1319129622087d523e21dec17e9191094d120e70c848284bf20c4252825f0bc6132433291b30d491bce3b186f28b8b17143294831894a097c2ed87dd89924a422e2c7bf0f7a1ddc6a28fbf094d12962e284a50c4b190c26f9098894b171412f84a50fba18922dec5bd11c1)))) (q (q (q (ReplayFast.packedGroup 6 0xe0a9b7c3bd0ae54db626e81db11ed2fbe17a8188978b2f145f74e1b890e386a7e9c4db090e3f4a843c48722894186843916c985f08ac2cf47978c6a18e42ce45b5803a16d497a87970d712fce1d78d0a97d341845f44bc7978e30bc0ae8bf2a6d7446c30f53698c6a0bba9b3cf7703052f260488e3a97872f0c5e453659bee04fa809c4d120254d8e17982749e2b18d478a5361973a15945d4535f8a164d7626a84c2a6b7056c0e1535985e20baa987c6490a9e4c3a417c4d1099e20ba9abc2f326aa08fc12253558032054c93753538a92005412182c31f463c146c3841502a60fa28cdc37b23354d4612182f3012a4d3e13b934d815201b29a5c0dd058d384626887a2839338440e4534994222c6c1d68b08a68f3aac0985345897235c29a1ce5505614d060f782c486d70dac358533f8826106c2e8533d85aa2b8a7d5cfab11494cee3208035043a07e410c86711de635ac13a53399f32097a99bc1e10a6537a66f48568a66b1af48875333813a47fa704c6410c863822998c089081a35da997c66f1fa14cb68d986169fa310c476b8fd11c354cae07187f4a653038c3f65327886a187a992c60723b94c8e3038618a6433bcc096531f8cde4c7621981e50a714c6e3a783dca63317f498bc617260a18628dfd2c3233f452c30c50fb835606947354db9861a467c8bf8db905e246fc87d531580ce09e2989c64305f63d621afc35f096a0fc2988c23f1b0d4c3e306859c9ddf003c77751b3883646ca68bc1b11a2d071628981c4a61b026c13e807ea617005c00782f504890aae1558e58a613190c983c4d70ce94c1612e8f1d1b714c0e273867aa60313946cf4483887a19fc2758482a5ff122c23b52f78ce609d24c6c03113194556020846e9b5f366421e8dae9863153c8aa4bbfa5ee30c45df52fd89be11d27b6c5fb1ed94bee14e91dca5f319c43378186a5ef057c5df5163880a458a86cc023068a436497ac09100994bce205839ea19b46ac3465087a19a421a619c4d30f452f2e2448db497832f040ae815917952f065e0815f18652f265e48baa97f73bec5f8c01100b12fbe5d88bf102b62fea5e4cbf902b62fba5dfcbc902b22efa618c15d18612156459820f10a94bc601a870aa5df008402552ed803a0172974c54925d14bae061813aa5d3428474e52e7882642da972c19303814b8e24e8154a5c30d5c1c042ab9caa0aaa708ce1100914b7e2c182aea5bb0a2c3c24e31877a38c296dc34b07fa0e4296cc01d00954b5e204925a9b7f136c6df52d5801a4b5295dc04300320dcc95d52d5802a0e02969c2cd173d4b466ae853882d300d40b452cf83fe0a6411552cd88220d641d052cb816e0f1402c46a18d420e440048220a5934ae426184bf0aee0d4c94952c788861a62962c4d509ee12fa961c2a104614b0604d8cab00994afe3de8652a57b0fd421252bb8086087a95cc637097e130c1b09292a56f153c2cf52b5a1be17fc2e84e5785ee395a838c04324253e963d190710e623e9290dd21b0ca54ace93780cf00314ac62508c38a55f161c2c08cde9d8709fc76152ad803e02fc0ac8099255704ec0eb804aa55302c4953c1b71d354a9614c808ca54702fc0c8813a86530ca433a52a1879e02c494fc5231a754a76055840900da00441f4529b8a92174a948c5fd0c314a3e2fe85d2a50f135c89e527d8a9e3e8a7c8c6350c66052c7de82f51f2149ee26c814b05ea3e0a64ccc990b06342293cccf119b6160c64852758c6a18cc25f867305d1089e113858aa4e3052c935c2f505d149a620281ef0fa53ea626f8fa8a4c7418c7ec525f8b9a0faa927cfaf04bd492621e8480a467178489241c181320704708804aa45f0ea468a522d891e3242915d1df13c6366a914c47f1925489e2fe8fc4a44b0ae430c521b8f7e1d9c6cc4f9d85e63e7290ac3752111484684c8ece966316645984d1f89c6347a2d3c4d90b4d44c626f927c8b87176c2e1484189a62102847c5db211d3c260db8f08812b0bcc8984027812a009a7b8c0931ee1052626c81489fd7135c7f541bd8e2606f2781c0991e051f4e2c387d3217d47fe1d98023009547ee2fd83ea9ff3145c7fc871ca2e713548b949a393461caa8f8c04106fd47ae27e8534a3bb02d470a45bb8d160a742dd82eb01aa05528e6c48b228938ae3048e2aa37f0cdc8d9c297206546ae188830f011946a60f4833aa323122c8d5517389ee14d287dc2f124d53f360df84d10a31392e72586169f5b019c8d44ecda1f62df47d68b929c7334dc69383af17211e8626787a093d327a427289dc93eb181c30e49e78c6618d406c498d814a01ba496c54b06e615ca425c9f50af1075e36d86b082ef165c31e4175881210e20b7c54d042615d2032d1cf1f9a47ec03285471fca3b348448fcd21d608541bf8351042626340bb84dd05f60b540b7827513ee187c11e81d7016212c411585a30c6a0ba424d8175026905be17d82bb04c238942d185a10c6a181442590f680cb221c03291bc82cf15342ba4065a2e6137426c8fcd049a05dc0ab87dd13ce059c24d850317b233946688cef005201941a283ff0d76194c39c87bf07ba1ddc2508c3f02de31640cb8e391ec1059e4968166a31b00640a3926e93cf3f343ee917309ba09340bb815713ce152c1a8849b17b2336c2ba907919e235ac5b583af1c7d279e7e6817706fe) (ReplayFast.packedGroup 6 0x185a719cb1525dd382604e8099150a049c56e4dff8c7e190c216842f0935345615c8cb18c7e45d255fc2bb001a32c402c82b90c5618a431f8abf1a16168c1e391749a17004c7144b0b82522c8255fc2b305720aec6588abf0c2e00545858d0588320e82585c2b305720aec6588abf161604a4089811f18da33fe5708a5d08fe2b5a585c2b305720aec0068cb1157e016432086431d660f4255fc00d00b21904009862b0c52190c30a83c51d5e0f3c2ce822d15ee19048a48a9d0c5618a42ce8c0f0aca33fc559cab30b02160c5854ab3957e15fc5594cff8c8222ba658c2b91935328e1e18a0a993718fc16a8a0298f3040406c4c6d8c5e18b46bb81b503620362622ce33084930be0f58b75892a4cba436d32910d92c5615c8b75162a30bc31f82d5181e2b5c56a8add075e35745014c2f962a0e8c31586290c7e0acc15c8c450c2a0b5456a8e091abe003c6174c45962a2dd41d186410c860df457a4b1585722c541da8c0e986b0ed45714c29880e1f2a58ac2b9181e18fc15c83a705aa2b5c58a8a02981f18fc99e4be5802e004482a4b1587462dd415d8bfb162a04a456e4b7596ea0ec41d98b21142204a45714b83807a38225bac3a30c82190c1be8afd076e281c57b812915a92d7e14490108e6b134439a4b5d8c8e2d6e2fd92b69683452c9678c30967b361c0d782e6966b074c29b426383a614ca09ed3190c7e04f41318d6312951d4e70b82188663133c26887f084c704f41318db52632148c4a54263827a4c6431a86311296274c7c481b703620bbc09e93191296148c6b7863113a610dc3a9833104c51d4e3a98647046604f498c894b0c62274c7c481b7036a148c2938437025a128c59a8c0f18f20b346364b35827a4c644a585230c62274c7c481b50ea6149c0968d5d1e6a06c499081830ce618fc7d78bc522651d4e339863f1f5e1d4c09e93191296148c6b782d301b618642e685e10c8e3c1c08e8e1906fa3b3459a49b5908a21823a9c13d26322cf44da8752967b10346da8bcb13962f924dac13d2632252c2449319027a252c31889d31f1213e432386330ce6138c2378d610ba21784339863f1f5e19cc237847101b6358470c9259117622d429e88a310ae19944da4b3590b221e492b91de93a742843008618929710344e5850a8ea718fc33a930909b635ea09ec63f0ea619d430b813d1b6a18d42ff93191296135468b850c92971d4c09e8db50c6a185c2ff93191277345c28547538c2e17fc722861f027a36d481986350c664c6431f86730a7248446bd850b03621b7e26185cd05dd04f636f8f35027a185c2fd85e109c6124498c8953129a19ec3f18661129614f48f089448dbf185c2ff861f26321b7c0d88be51d0e1d4c89a8b5e8ea71b7c0d886170bfe4c644e9850c8dbf185c2ff8e450c3e4c6424b84910a1602040db86df0ea619cc8e1837d1f3e431c78247538c2e4c6459a84910dbe125c2ff8e450c3e1d4c77646d396b2187a09ec61f17062d6430b861f0bf63c1c09e86d30922185c2fd8f07027a2d040db8b3d12760ebc1d58b750c3e39145c19371059a2d6a5a0ce450c2e17fc30f85fb1e0e04f43698b83011a4c6461a4b3d96ba185c2fd8f07027a2d041d783ab16792d065ae86170bf63c1c09e8c29075a2d025aec61f0c2e17ec783813d0da62e0c2ff8e45263206d461a808c9277185c2ff861f0bf63c1c09e86d3170630a41d6931916ba2ddc78c81b712752d7630b85fb1e0e04f461483ad1c8a0b341188b5c9853185c2fd8c451aee3c640da8d0518520b348df8ca2988b187c30b85fb1e0e04f436985ff17064c64040893b857624ea61acea513a6142a5c1c6170bf63c1c09e8b8316f6308c68a83a9171d308e1d683a517012e0e30f86170bf63c1c09e86d302522e0c67683a519a92e0e1d383ab199d1b4e4ab80af00b200dc36983a707563442369cd33074a346209ec13d0c2e17fc30f86d312ae2e24685931917063a1c49dcbe51276010c7cf837c97cb1224285493b86fa24ec7cf4b83827a185c2fd8e45036a06dc6138d0304620b3465046d3827a34a40948cde827b187c09e86d316b302bc5aac03700b11b4e5aa81290da52d566868b478762348a369cccb0762336209ed31912ae1b4c5c283b116f204f459ac4970a0504f698c861f0c2e39142ff85fb20662d2c24e89d3027a2d64822937116aa114c235850b166a063c0da81b100562cec5a380c302b2442c09d49d38c2e17fc30f848909f23a1c5af86dfa13e2cba09ed3190c3e185c72285ff170a40cc5a5813d1dda274c36f4b5f9c320df236fc5b7168e1d4c84f85cd16be07cc597846b0a162cd40db80bf02b21b7c5b94b2f9fca0df23a9c4c30a1618cc31b80810cb6175c1698262827b16dc233851f18062e0c1fa8503093a1364257837d168e3e7c0c880431bfe0dfc597834102b60f843a9813c8da7185c2ff8e450c3e40cc2fd93190c7e342c1db8c630da619d4233851f26e2326c5f28509195e06d467f82cd18452f9604c849d09b212bc1be8c451f3e06446ff8be5003a056c09e8e4f0db9300e25692e68da7185c2ff8e450c3e40cc1db8c631a164c642db8673092e30d4229846b08c6142c2818c03036a06dc0d8801f184633fc2618c45017a17340ac8cb101ce3c8c3694c3586fa3e7c02192890c3e30d47cf5371a08a3e7c116800f002e)) (q (ReplayFast.packedGroup 6 0x1045e486410c7e190c5128a2f0aca483444744a582ae38fc50f81211455062658a86710002082413b838305760acc15c824d0312291c5098615012238fc96c8a5102ae1abc3488a351e4e293420389dd146606743c2828f147e06a425281ea93bb18a4793868905c645ec8cb843110f11a460ab815b14660b8c51f8195051e1e147c08407148a45bc5264189962a18fc15d82b9049a0b5450f8e3f02ae057c0ae8adb14fa29b40d28c2e82db18fc16a4001962a1a4404e816d00020acc4ee8189144a47fc35c8763084a0fcc1fc9033145906260b68a9303112776348824d013a38ea348cb150d211d161268e3a8d2305b40c4826117ca00043158691145218542e987452406289a3a2c6151462098431585d3145e287431482b30b7e1d14750859d208a2a9c2168e868e8b28c433786290c5a06940d481ab142a12fc3458a23145a19e425089dc8d2309345e4418982da093450c8091162a38ea0b6c26f0e8a1a440b683a307662e0c54a416d8d221d140c4826f00020acc50b815702da05e45358a37003e02fc20e86170832012c7bf86af031e39b250bc6910e8a06241378265151e00041c1864305662c4451b801f1436003c01e8a95142e10648d98b311efe2a84546804b031e0fe41428de0942f2a3c31585d3154a482c1fd8a99068a285a50dc2bb00d91a463a2841d031209bc00080470706190c15d8a97075a286c34883d3157e2b6c51b8b11807203da56dc64310d92afe00082650c5e298e0b68d868d230eb4137869115323de40ab816d02f246cc5358a37154202fc00f84a1033a4aaa50dcdbb0e891a4601e86410c861a4250bd2bd0b7e1d6c3a783de8e8b06241378265151e0acc1268a9b0c2a2afc58a8aa505121d14132862f0ce2285a0c4c26f04ca2a3c000862f0ce20aec159824d00ea027454d8b1503121d1450bcb3d1d411d1654a8615154a2a8c3158629152e16741a1900915b61d04116874503da08da0c4c6410c8600f4036837d085a276a000c2b30572000404c809114f238b450b4001962a062450d86410c860acc15c800115362bd4716826100862f941c2400183120e0c321824d0002298c5498a81144a38fc0ab815f186e2902549c26117ca19043218a8580860e12531c64314f22a5450c8e3f02ae057c51b8a55808203da000c1890c82190c1378a95007a0004348c353070900060c4826f152a00f41328a8f14f20e0c33786410c8618b41598a9907ea29540258001003e28dc07b817102ae29ac2618df306fa1a441c28191152623dc1a88a630dc21b4409d828909422a946578aa094c72a5c3a387631ce21eec2bd8aa1045a32bc5314a558d5e1ae439f87630f762a8454e91570d222a5c7388aa30af6160c1168a8c8313286c15982b9049a008c542818904de2a6c1d9804b0d661ae43ae8a55257a2a6252ac26f153609941c182b30e8e1d8c3dd8aa1082629545888aa294ab127425c8a5514d52c461f48d6707da005c1a08a97186208b41fb8391156b160c5464a558322190c02592ad0d5e28dc36c803901ee055c09d8a9d0186042452a4189849a0ae41598a1b150a008c1c1866f0ce2190c55a8a2914320ecc1308be500961ae43b187bb145a2c4420d92bd144e0fa424e84b9142a06240c892ad186e284a588c7df14612ad61c1824d162a008c5888ab515352c460118643009638fc358815702be1af461b8f5f148d2a160118a79150a38b41d98a17156b38f47af4a1b8c2a18ac3148a1b0b3e167455a83c31c4a2a7255ac40b0732005c7144a1b962a185431582b314364114116823315462a9400b81ed151e174c55a8f55152e15fc4394ab58c2a2a94144824d085a480c7438a99031e16fc2008e1294372c5430a82b305722b6c716826117ca286c7aa8c0f154f2acc4394a1b8c2a18ac58a8abf15b609842e982b9056638b45f2824d085a0fac743818f14362bf45938a2f16222af40118401220d286e31f8a1b15fe28c458990d9110616a44434a1b9106160450d8aa7156a4b6414490e895b72a8c5528a8d0b02220a55fcb150c2a190431586290c860acc1be83bd0b3a1a4411691b714c72a9454b8a8d051a458a348c6410c86003c7544457851a1b1a1c1c63f05720b5422b8abf001a0aec1c18099012229f476d8a1e8707115c0638abf0c82452454886911d0e298c1f98047002a003431f8643026637fc56e8e4f07062b5471983b31d5d298e08d8ade8d23022422b80c7019219048a48a91002619bc31682b30aba06dc57084bf14c62b5434881ef1c522aaa531c6410c863aca348cabf0566004c22b80c70c82452454880c914da157481b8a7d0132297401080bb002a38cc35786b50d2227e423f834502b62b5c56d8a1f0742362c1328c3093f306646fb86f11bd5157652e8ad304560b345554457957e011c317863f0c5a0ae422b810101b206948fc44579a2a2afc32091490c7e190c531810f022a033c53e92f914da2a444fc8a3b02b206443fb87f11e061ff421e84cf0d4a157422b4a638c82452455f8d151d0e37fc70483f3002a00345318a9b146e007c63683f30c8218fc3218383152a0ecc75791fe94c72afc68a8e871bfe38241f9863f0c8600845318e4f162a012c757c6b90ec6397424d4e4f957e00841f98c6d87462c6680a804a94c734547438dff0576298c7278b0108fe31b458c4e4f8832) (ReplayFast.packedGroup 6 0x27fc5cb4deb816e2ebc0428021176a0edc553857b04121adc3ca8bb5076e16c49b08f7b1761377e05b8baf1bd602bc59480b7175e02cc5cd8ddf173e020c7048bab1bfe08b2704c0b3173602bc5948193016e2ebc047808501020eb423f92ef17661abc35c86b30f0a1d8c6178289174e2edc3438e5d0a1537fe00b8085074137ae1fa83f7175a4b345d54ddf850a1f2c16683f907f62e945d38bb3176e36ee1958ece9b1709f41278236942b11fc58a410b8342065c5cb8b9b021628545944d3187f2398a68ac3a3011e2ebc0588a2499ff06dc34385cd26be1432658cddf1739326e057808c98db06541408784985f0a1c3a14a2387ee0fd41fc83fb17562eb45d98bb714464b325f5c40f0d0e148c2854be583261d163a28b96977f34c489d4b318b062ed250aca8f1746028c010804d0d5e28545cf827f147e2edc20d841517662eb481e89dd834206744ee8b96942b2a3c5d180a30042013435b87150d5e1cfc50a857b16622edc20d8bb308fe2e5c59ec10f17612cc65d180a3050608cc156824f174128567388bad082a28545db4b2780423dd258ac103172d2c4e179827695cb07fc0fb8273001e4b2c0b68616909f2e845ce8ba304e6093c4274adb878e2b061cc808500b12afe78c91ba954f02740264a93814610a2547c3ad14c729145944a47849e0ab251bcddd17391f4e1e08b548ab70b7c33b82d721ee16dc30785f3176d0a9605882a50746128a152c2a5013e291a152cbb5051a10142c38a630f4e17d42db85f90e2602c415386a10562063c1838ba7146e156c5d987d3081a0d2c80782a517592a1e51f8a6d94a22ca2535c1291761298e2c384051c161bf41c88009217d29465d88a4982522e9251fc0a3051a0eb48b142a597462e8414282a51652026c8b183a9143b4b5c5d442a588122e8c5d0828503e6161c11486fd0e261c0439684050bc2088c0588bb50bf228745d382a50f6a19e40468b9b03562eca50ec405143a2ecc51f8a47973629160928bb0947f027c0cb8a32943b102414281b7147e28745cd8191173212e41f64a1d8e5a101450e4a3f84fa07cc2c182290e021cb40db8717080a28c45d7809f081a2e6c50ec527143928ee25c8d8a946f101c51981a1032e2e5c0858b9a8ab7160413f81ed0012000c0f98ba10536092c12682e3055a2e643898e0b0d6640240268bab1652156c5d98407033a28c22adc29b082e06dc954900f175e02b41fd855b03222e6a51ac58104fe3c2c2f9840507f6101c200867717562ebc5d98bad036e28d400181f317420a6c9548b29009a1adc38a8e0f062d28d61ac858104fe08a45158d57165128ce2c08a3184fe088470e8de303da07cc3be824d174217d416b82e30b6e0b7c6c744578b02115a516c4110b0209fc8078ba11c0e1c0439685f50b6e482a511c1ab082e181c511808c944f0fd43634a238b322e7c0d58a13144e2e9c5118a1e945737d4514c6af00a1289e0d584170d0e07942854a2580a22ca2511c103214e03442c74a1f859a2e5a50ec58721de17e250ac71717691e4e50a8ba48e2f15fc1d583f70e2e0e4470587928e2f0eac1fb87170f271d744d9471786862ea400480050506028c38b82ad049a15fc1d583f70d661bf43c9804d045216c45948b9f0ab200dc7538b9d049e2e846d085b71eca1d343ac89b28e2f15fc1d5828301460fdc389870f0e2e382c3a6876320123d942fc842906820d2c27585b7175a4a4c5d94a1b974a04545d84a17880a427c5db4a15821a2e6c4ffc19113bb401c5cc474582222e92366c08d1c561b347a647058e0a2df41d68d108e0b0e941d48b8a8def2efc5f5469185e62cf22aec4d91df1109604e8e69257909be04b83f5188a0172000c00104de10944ff855d024e282a2aec001140610961378425024604a4543442584de29f40928ade84df000415c8c9b04de047c658426f8572000464d863f05aa06ec3378671049a28ec137818d143e3dc435f8e0b084a18546ae8b15181e2b9456a8adb078a2b5c252c3432011109615c863f05aa28ec126826f143e000464d8add084a29740898cb0884b3dc4362876302be0094049863f05aa190c0c98f610a1e32c424d83c707462b5c1c1c3f7084909be15c863f05aa28ec0008c9b057609941378ef300622b0454881f1005632c408983cf078e0f3452e838315ba2b5c56a8193017a2b4c05083f706860a1c6f84383825201641e386171e3233fa0c4c11d149105c66ab8011259505b620c8b310b32005c1d0400180020ae40b64001831205c4132862f14c605c40008179821e2b7a000c643070606240b8817904ca2b04000804705760acc15c8131094a14bc0f581a90aba003c03644a594ba011c09881f1049a2b7470484a503d6063c0d581a915c22b4c1fc82870e0a45c2252c52515c20fe434886af09491a4657081a10f0a11fc143828915ae2b4c5728419206d05e60bc8b10894b190432192ef23fe0e8c1be8ad482e329f404c80010312099456081f100420aec153824d00921abc35887030dee08443488157094a036c0b88a6d22e20644720831d21e61cc2252c02114fa026402486b90ec6011c095813525f206b425286410c860df41e483a315ba1eec6bb8ae08d233de4252cad50aca2b8a0c4c2b9031205b450f41898312027458a874483132c5400083830c8609340c484a501ee))) (q (q (ReplayFast.packedGroup 6 0x355c1cc8b2907460142614c3f3002a001c04683a10b322edc1fd8d1507312c5600a83a0950f1ed45d342a58f9a161c8608b9d150e0a945d74a2d80a20e8c1cc46e1800e28b45da459ba16a092a2c9c5930b3618f2002c27b002608ac0024591802a38f20bbc59102ed001613d8013000e2e7c13f828517462e8458a80051d0e092a002cb9f050a2e841458ba705c62c541468bb7000e00145d9824f8d0e33fc227850c800b2e7c1428ba1051a2edc2e68bad0b6e0a2c5d382e3173209fc5d1800704f62c5464d8b29206e2e6c03e80bb002a128485786dd0dc21acc3ab83e1000a0d2c5d5879f0746093a58acb9f051a2edc20a8bad08322eac1a5841b17660a145d0827f17460a2c5d3807d01760054006926d05c60b5c5cc84a1215e1b74370875707c216dc87b8b9d03de1a640108a6c8d370a3434d8bb695b71a2431885d08e03065c69844ef8b020a3411487010ec61cb42774a6b8026001c58a83fb0d2615ec00b8a6b15b62e7c0ff8ba1051238743be85f50b6e16fc9048bac95b729ac14683fb0d26001c70e877d059a2e945d38295221929ae0d08193033e2ecc5cd8ba7082e40da531c3fb080a2ebc7508baa8e8b0edc5da46a18b0e0e4222bc2971c29093e04c804a80f3093c6f1400794da01e40038baf08ae2eac04483b31bfe2ec2101c3c71af901e65d8874100f22e6c0038baf0d2629ac5d980510d721d8c3dd407980f2080c5cf4693813a02843494457800e2ebc03c8b9f031e115c5cb81b3036a069c5d38bb317360a2c05086a116520eb469846a18e8a115e03c8b9f08fe2ecc0db8dde800f29b45da8079173e001c04c8b9b0407069c0d48a62800f001c03c8b9f031e115c5d58583075e1a841458203174d115e22b8bad00f22e7c5358bb3000e063c0448adb176e2ec46148e531bff3dec5d44c2980f22e7c0c786af0d3640f222bc079173e001c0c78d7d07460ef45d4802308ae2edc614869b84fe1a6a614c18f1bf5001e0448c29176e29ac5d9840307fe2eac5d68359000e0e8c8fd8fe8800f30a45db807714d62ecc2018bab000e28a2535c07914d62e7a6efc2cd174d30a603c8b9f080e2ecc535c1b5036e298e50f8ba6800f37d436c807d00f22e7c531857b1c0e08a45d0800714d62e5c1668ba7036e2ecc1ff8bad1afa2b961e18bb094d7063c04481ad036a2e645d983ff175a0d641f8c5cd1e520fc2531c079173e29ac5d38a63176606d450f4a6b836e2ecc531c3ff259a2eb23e6c09f01361a4e5318b9a840706cc0db91bb172d03ee14182b080f329b407d8079034e2e6c04c81b5176606cc5d3818f010e012435b86b30e2a08ac96781f717422e743498c2f1746101c1fc8bb70c2a2eba07dc087004228da03cca51172e01e4043822b173606a40d2820103fe0bba03cc0fb176e30a403c82028f9706c41774551880a0fec2008bab175e2eb41afc3c31af903ee2f08081010e08ac967823103ee2e845ce828906be154407d8b2886bf2e945358203976a1f2c1018bb7165202645d3818f0112021c5098e25173a0084961822b259e01242bd85970b3207b45d086af0d6637445d58287185e1c0c7ba8403175a2ecc1af85b704751f2e1018bb7010e2e8c155cb29174e0c6c14080991bba2e7401082ab049a093c5d081ff1a9208cc1258bab0af617347ba8bac84072ca404c8ba7010e080c5d187b50e2637743598e591739080e594809904062e640d88ae51766101c71287cb17391a6e30a8ba284072b940c78b2904062eac2bf84050d35080e0dd80f9026e06e457280890bc22ca45098c29002e080c0fb81ff173a0e842cd87cb1ba210043e68bac9853021c1154ae5810e0a245d081ff04552b6e1468581157f0884524c785000644aa516c08d201e09ec14f829517422e7c5d181f31bfe08a4380872d1e1616fc5168bac89df0a341f98417081610442fc8bb3175e2eb41db809d144e13bc214484f813a1b2a2a8c1a9036e2e6c6148bb281f707fc0fb829f0aa2005c0078a4500b203ec5d58adb072a0f045da8f450aee4d840978ae51e86213a07dc1ff17422edc14481f7053e15ec0098e33172e03ec23f81b717651f3625a902306bd03ee5ce8b97176211fc5d981ed011a10342098baf175a03ec3a0ca49165103ee1a580211ce21f343a080fb0d2901e60ff8ba103ee2e746ef859900f22afc5d54ddf83fe2e840fb8b9d002e34145d5847f17662ec420d8f190d0e06dc6ef8eb917d602e271ec5991a0938ee1448bb704fa2e8c03c8dde964f2c9c2bd92c29c6706cc0814b2780ea38cc5d18e25164e2e72719c27d1c474b3c5d04e1381663aaa6adc3f5068a0f7a5f8c3c517e2356a707c3a3076a0e6c1a88ba89bff160c2c08bab1daa2eda6f5c31b038d2f9614c8ba105262e8c1508bb704f6022c04380a307f61b44364872d0db617d42fc85bf0cee19e45d68bb30a1a127425c8b99201a04fa03cc5991756023c0428081010601e459480b1015a326c5d78b9b17460fdc13e824f17ca378a03cc59917562ed40478021075e013435786b700f21c545d189ff84fa291a03cc0b7175e01e41fb83fb175616645db407981662e6c05b8baf011e02140408021142637ac5d583ad154e1ad437889ff00f20a1c1448ba7176e16442cb8dff172e11fc5d986871d9e142c18c8e098a1e071a6ffc10301a2388a4ffc7cb0f0a) (ReplayFast.packedGroup 6 0x294459480071d0a0e5c5d583af0b262ebc2048bad06960c1c3a386b91c4a2e74010804e8b271a4c2c98a44872f0a4c00280071d4210441cb8baf175a289c00d8a6b0031289e5288b290526001c7508baf076e1092277c4ef144b452c5cf4a159ba208b22c9ca511652008400280071eea2eb42098a15176513be03b8bb714a22ca4003828d03e63a240468ba1064a381c6fa86af09de2eac2028a4889df29445948e0f144907ce1468a511652001c04583f30b2629245d58ea1082e10445d78bb3175a0edc51384ef033a068c0f98b991a622e9a524c3af055d164e5288593165101de0038297011a001c03b8baf14a22ca420a8bad08322eac73887470d720edc3498a24948b38945ce4a2594a2289251ac0351c8d28ce0588bf094630a0c3a1410b87ee0e9476f4079854e2edc20d8bb30d260fcc0fb81ff173a2e8413e810b00f1285e5d187cd083210445db8bad045a07dc0ff8b9d203e2e823a2cbb122ae1d145d492cd004610945d647578f9a1d0635980508d8f15242bb459381322e6c22bcbb1024e2e92192cb2901322e6c59e8b970f9a2e8c1498593173d0c1e1d790088557001c9528ba10d6e1c54357874d011a3a14150829f17462edc5d387cd08023e0407d830716bd093e0cb903c81f30ef45d48023176a0e8c205841d000e0234750808f20422e8c905804d173616dc35786b70e9a1c5451a8a86817701cc5d9840317560ffc5d6835907e63d4407c812c80ef02dc22b4073800e01cc14b8e9c80e72e6c5d18077173e02ec03982ab176902ee1f9800700e61a1c28580071f1101de0398007059a2e9c7c4868707e6142a039c2a10546377c5cf4005802a01cc5d58077173200141f9840307fa2ecc1278bac800b0c945d980050d261f3405d8baf1746022c70a400594362e5c07f8757174e01cc5d58bb1000a1d0c35987410d8e2e7c03b8b99000a43e46984741871601443a0475794362e5c96986c7864a2ecc58a829917420a845db800505262e8c3e68a1b172e0a7c5d3819f0da21d5c50b87850dd6022c00386c717360c6c0cf8e090a09285e03b8b9900e62eac24e84b91d222eb2363cb1505322e84002829317461f3450d8b97053e2e9c0cf86d10eae0a845db808b064a2ecc03b8b9900e62eac5d885250b3a35c45d6849d1d2116762099344854b104c127c4b907d102ee003808f0d2602342068bae80ef01cc5d58a1b172e46ec1278077143604dc4f38073175602ec1fe8bad142e168a05dc2a5176e28cc5d3868714622e8c2ce80070f9a1b1c0468a1b172e066400280bb0d921b6c09f849d1d4928ce03b8cff173d28c61528bb700ee2e7c50d8b9700e62eac5d2847f176628b61668dbb174d1b1e1528bb714362e5c03986c71755093e1528bb714362e5c0398bab049e1b1e20d91ba864b01cc5d58a1b08fe2e5a127c0731756286c5cb8007026e0a945db859d00ee2e7c1668ba7174a46ec0468015001a42e4767832524da093c176459d854a2edc03b8b9f14362e5c1518dde854b01dc5cf8a1b172e06640398bab000a161c20282a5059a29145d34593852a377a152c0731756286c5cb8007054a023c349808d175e10348dd42a580e62eac2028077173e286c5cb8199000a38746f3859317460a9485f8a491651164e50d8b9700ee2e7c5d282cd174e01cc5d584050332001470e877d0b0e001c886407780ee004c117455b881a148c28242218d0e3a9203bca1b00e604dc03b82a1162901de4f387970b3a18dc06c407394662ca468a857b14362e5c00280150b262e7c1668ba700ee01cc0d0819917662e6420b82e3174207cc1148df50d5e28b203bc593173e005450d8b97059a2e9c0028d150af601dc5198b29148a001c5d28a3117460cac7508baf0d260c5c87c8ba105c608843638e1d03de0e8c3be8b9d0ab60e62518ca33165201dc68a857b000a00543e68a3108320e641d186c694631f3403b8d150af6286c5cb82cd174e28c45db4a45852a0a6c5d18ba10f9a43e22c9c0131c524b3c1158ba317420a7c3e68593174d28ce68a857b14362e5c0098a451736064c5198ba7059a2e7c536822b078a2f945d74a3394da286c5cb8a451736064c03b8d15000e0e541e28057175e2ed4046869305460a5414f8bb7174628cc5cf4a6d802a00345604591810a0e6203bca6d0b2201dc1f980151459164602383f314362e5c3578df515ca2ebc1fd83f914462edc5d98591173e0b3471e8ba7174a36ec05c4ae5802a0fcc57283989c7b34542bd8a1b172e001c1668e07174e403c5d04e1594362e5c0038e149a2b005468a83a09c2b3c7405b8ba71d0a4b4a6ffc023084a42ac5d64d3185c62e8268ac40b175e1a4c50d8b9707e6105c5d981a1000a1e143578015073a2ec41df83c7175247fc5944d0b877a2ed47298ba88b230fec2c88bb69853166430e45938b262e8c67f8d0b173d2c56009822a8b27286c5cb92d318522e6406b80d50026284c2c98b15011608b258aca1318522e6406a80d70b262c5267fca1b143d30a605d8a1b172e067c614813f093a345467f92d29a2b105c2088bb309422eb267fc00514362e5c0cf8cff208e1df400a8d15176e2c542bd8d67175a16fc2fa4cff802a0fcc67f8d158b320e8267fcbb70802359c5d64c2994362e5c0cf80050dba37dc359807f059a2e7c61482a1176e0fec5d783f3002a)) (q (ReplayFast.packedGroup 6 0x2e7472c86b90ec6000c1458ba7051a2edc34d8baf00fa02140038bb5076e1eec2148bb30a1e3b42039c00305162e9c13f8ba306560a145d0828d176e0024041800704c207e412585fd062d0016001827d17420a0c5db827f1a922e7a001c009000600145119020800b000c5288079001202e40028bad173601cc5d58a1b172e020c594807b173e35f407c80bb176d001650d8b9714a210041ff800480f700240418a3714a22ca403c8ba30012023c72c86af0e0603ec03d8ba081f71adc38a86af0e9a01e45d1800300e62eac004808f046635242bd8bb701f60ab43da8319049a2e9c2588da10cee16dc2f940798006286c5cb80090106001c05b8a63175e2edc1fc807917662e7c5168ba480f301cc5d58a5116520fe41fd8bb3176e16643a2407394362e5c0048a5107ee10142018baf204200165db80731765000e00282990d5e1c0c50d8b9703322e6403c8003173e04345d182e3174232c403dc1f11b1500160018b9f0012023c5288b2900f637ea001ca51165200145ce81ef0012023c03c80030d5e37d4381810d1746362c5d0822914362e5c17190d303322e62002c009011e04345d1800506324d0c001c299000500160868ba300f2286c5cb800914a22ca400181a103262ecc5cd902105321abc6fa8005175628fc7678bb6800b002450d8b9703262e6c81081a1176606645cc808514a22ca4002823b053e37fc5d4429f80860d4400c81ed045215ec773423b8012286c5cb8193173640840d08bb314a22ca41d9823b17510a660048a1b172e064c5cd902103422ecc0478a51165247fc0288ba9151e2eac11dd1571761000e004808f010a294459487850e8637ec35786fd0006014411483a3071615ec1cf8baa821b286c5cb800901662e6c0c980b7175e023c0428a5116521e146fd86af004601445d483ad17623dec5d5407994362e5c5d392d314a22ca403c807b80422e740fb8009010608aa03cca1b172e2e9c0cf8a51165200240478dfa80ef14942ce400980f62eac0868009082e27745d9400980f62eac03b8009173e043450d8b97033e2e9c003900f174209fc3e680790d5e1adc6fa87151c0e0ab4523857b049a2e746eb83a080f301e45d7807b1756294459480770f9a4ccc0288ba9074638ba086c079175e043403b8009173e09fc5288b290f9a08ec5d4802307661b2a11dc10d00f62eac03b8009173e09fc3e683510e8608ec03d8bab073a15ec14c423b94a22ca403b83a30ead01e6086807b175601dc0048b9f04fe294459487cd000e102c11d8bb5011a0a745d080790e8643e4359857b1ca2357c5d44079847601ec5d5840b000e02341518079174d0a66086807700122e7c13f8a5116521f3455f423b8012001c5db823b174e2e7c0028103143d08ee03d8bab08161b84086c07b175601dc0048b9f14a22ca43e6800707e6286c50f8ba7201e2e840868baf04760a645db8d5f1752008c02486af176a37d42c08e06821b04345d98009173e286c50f8ba707f63c645db4299800e01ec5d5823b176e10045d683f300ee00245cf87cd14a22ca450d8a1f174e403c5d0857b1c0e35f46fa86af1a1508ee0868bb300122e7c50d8a1f1e322e9a086c009173e286c50f8ba7000e0fe420383ff175e2edc5d682a31c0501ee11d807b1436043211dc009173e2cc45288b2900ee09fc3e68a491769043603b8009173e09fc5288b290f9a04345db8587080a2afa086cb97021a2ebc03b8009173e294459487cd000e2ed42c183af1d861f445d9807325f62e845158e06821b01dc0048b9f04fe294459487cd075a0fdc59882ae80f3067c1cb400980f20a8403b916b00f201dc155827b05422edc14c8ba1053e2e9c08683a301161f345288b2906ae28a43e680070e061ce43a6878518da17dc0d1819b173619dc5d98b990a4e142411d9135093a00247328bac86af09ec1508bb705322e8414f8ba7021a294459487cd080a10042038bab175a2ecc1de8bb51752394435786b70e2a1ed41588b9b0632149c79381571e4616745cc410d94a22ca43e683a30b6e16fc5d692d71752008c02686af0d6e1c543da8ba5173604345cb819f0f0a10149058baa855701e414c8ba105422edc03b87cd14a22ca45da82ab173a1c444ff85b70b7e1c4c5d686b325ae39445d442ab80ee01e41508bb7176a2944594829f174e0a6413d87cd000a284c0fb82ab20e22ea41da8e5106ae1adc38a80fb0f6a0ab418c8b9b049a05942b68f2686af30c47f488730afe2eaa155c1f700ee2944594807905322e841508bb704f6022c0028bad0b7e0aac7288ba9008600641a88357175617641d7887480f3001c03c8baf1c062eb42778425175513be03c8baf000e3a7a212c079175e001c2128e9b1765109603c8baf176a01dc5288b29000e02342078bb70afe0a0c4ee8e7280f301dc1538007176a02342128a1717561c5c03c822c884b2ed403b841d054e10946148baa884b15ec5288b29076e01dc3e68717176e10545d68e710e8e1ae40284077974601dc5da41f3804607ca1cbc793172d0c9614890c6860f0eb455341f38766109203bc0770af6289403b80070b02160c5db8bab052e3b4a03bc077176e2944594800709de0c1c5cf85a103e63a240468ba1064a0a547038ba70dfa37d4357805114a22ca41da8ba91762455c2a8903b17650c1e2778077176e) (q (ReplayFast.packedGroup 6 0x3c8e735850109fe198c791896b1e53369c9484f239cd6140427f84e3061a0bc46d3833b03764a4478fc6690cc61e044b04e6b861a3c7c7358151061a1a3c1788e2b057a078c19d4f1f8cc61994384895c9cdb125c73646a98d52147278bd04d1f7a08fc738460d8c1a4252785c34324d131d620e8d9c98e3312c63a851318e13c0e21e906e9dff0e1c0374ef989aa19d276fc4d71fad2f2e5e584890c66451276ac0c31da93b6e24e83e89dab127409d4ec387fa3b0a768c1872086060a683c2fb04e130866838c209d73026404d8e429d67065c0e14eaf89b64542754c4db0a6130b623f8c2c983f341c60f4e1b89b6386a692cfc31f91308e172863c916721dc45985ab11712e3e6118b8f245e3492753c6390c6a18ec2d18fbb0f2d308e8788c2317113a8626f847697d302b40928b5508ed0a7e247829e978f190c0668465173920ee41d920513712ef65f48bc702be05645de4e9f8cde14c22c8cbdd02be31721e0c351078216425a3c3a7168d3a6e68c8d29074a34ca620c4b5082627325edcc5b17b6056c62045f987f60a0c2fc41bd87f606f2748c2f305cd05a60fb8169045d341e683847f1a0139d668584729ce3113c226801882d339c40fb8035043a151c0b44e0186363802739c3fb085139c66ae81f71c4a08ac150861c9cdb1a342998a350a6139a607c84151f45399601d821c9cc70e2c5e141d797de075c7034e5d8aaa09042e94e59848609d2284c50905dd393e20a925e9323054c22780d8929b25344ba8367132132ae04d8cab1ca1279627889e48aa7154c2aa8d0a9c830c3471ec2f105cd351e3298d4723bd38ee0b287109c5f1ff42d487f89c4703a40c14e1d806e0e1270accf7255e3252707c41b0c35382634591b30d19381e00f80990091381613e87429b6736cc0b783789bff090c94d49a58c6a18e42cf48fd934a23f42ee89f09beb177c4234de7a1d609b430f4ddf8ce612547e84dcb888213946e5472f8e5e0c7a351c281004e38143514dd1815a128a6e4c2d5025d287e5f28a1e9b6736cc2b94dbb802a004407b4db39f6608542bc492f82de24ba6c5cd9714a935260488efe905b20b4902897a9a6306fc07191c8850f0a2c1438c829a5f08cc11682a12535348e0688e329a2b35f43cf85d089031104278848093bf123c3cf8efb0c2d072e0e589de9a1703ac0798018973706445cd4a3789ae28da51ac0b5146933fe0c892ac97d706dc5f54c238756308a658c2f9237132be04d805093670fec4d94bb380262eca653c2f91f59127e2ac849e974b19843d4499f810e267a599c3fd16651c0e1e18ba48aa318ac3814433886615420c2c2b9030930a600e92f497e3125498f4bef82b24a8a388c4d71f6105ae0b5871097cb02ac7bc41bd813e06f24c9c661132516ee18985ba840f0b041034bb785ea4632464c66511912ed626991269767003478f4bb18bba34ba4cfc30f133d2ebe17b8fc6975b0bc49304bab899641425d4c50122c9210e26c8842974f16bc8fa4ba58816286a5d1c2f124dd2e8610c821d03f24bda5cfc0a71ef1109625c8424973b00fc6e44b9b81264d6a5ccc25125d92e5e0cf8e1c96bf00f41a98380967b06bc8074327864e19d2598c29d0b9a3e4a252c3a709491b3e0d186790d9d1c162168605072a4462157c705055e3432594d0e319b11c0e31886390e05284e50982788e6b06fc39a4b2789b2493a58ac4911a1e44c2589c4eb14a12b96116904502cd2b0630c86171c4a2afe71885a0954f0af499347818f02194a547c4ff1e992a1e15c8a131f8d29b632391c71d2a43ac1508ddc94d7015c03380b894c70f6477383d68ee7133c3b94a51837e4182524d2250b3a178420e91ee948f122c7d44a4589ba36ca51fc4dd266d28de7f592d71f6128d6207807894631a3c30a833a945b136c8c84a2b8c863fd2514c41b1c950abe1578d2286af0bdc1ab4a279f7e08cc1734a258a7235740964a23832e065487a49d985ea276250fc2f304f12876996861e943714bc3eb472f8e5e0b3a50bcda70011284e10c8e49043927fe76285d693bb005c3dc4875836e1a1c43a8bef0836052c28649c98326070a43ac4d909ba32ba3e8c7d111010d761ae83988fa3450443d47cd89a646223c9c261146918861ff901a831700fc01d818a8ad31edc31085688eaf3a8c7da82e68e8b0bdc984471781920552389c0391ce91c4606481a502a91c0e1ae839c8dfb105485b46e1839627aa34dc4f90ab91a4e014809302b63d2c09d45f38a0606dc39545d984862c4a2e7d0491f3d16fe2fd927c8b3b0ae430f45998c023c5a2cbc2fb030d164e26d85388aa307947b14509a2060b9a277c4132061115e27589c8884b06c47f7439785f23f021abc2b9066d0abe38283b3170d0aae7e292e10ba10a7e1ba84730c6e15ca14cc6311f6d0a167cf92c8821b0bd4086423b84920de479a4229994e0b3461541f1a59e359c2d0410d9f7a169c68b927281f706dc28540f98486175a05dc2f50c863d6203dc3f903461e1203cc2a3206901ce04f8a3080130be419d400781423d1a002c03d2425000e0038b9f14362e5c0018009000a38945ce8e3b1c4500160038b9f14a22ca422b800300fa00240478ba301720a0c13e8005176e2e845d58bb504662c9c2bd8597175a3da42e78a1c800f2e945288b2908ae2e6c004808f00e6) (ReplayFast.packedGroup 6 0x18dc2a68e749ea316b44414f4b8af215d47a3c37b1f65385e31c8e170ae93d1686b92250b3a28d41ab41eb810a02240f54f37a40a25ca799ce7109893c8e79184eb11493c8e27588e28437005c008821a9e3f103c30a843523260cea438c87111692e9e0f388f693df2e9c44049e58b5a27ba4e3c9e5138d3c3e9208ba78b52220a438c5a9117511765d3845d174e21c2785c12f026600cc8f245938916079c2c94e9da6562232749cda726460232747c4cf10fd3a2e04092989cdb00f40c64a8785ee2a1a732d13309a23eaa6e2c4f11d1d361e743861e93e710742189125115a27cc6ce4d6d885a10d40464a6b8bf6185a4edc9db011a3a1c5354a7f8c0a185a219c431092a10cc30b8b3514fd34c649893031255349629086169a2b0d443cf4cb18a1606c42614b23881a185a58fc5af11012c3e1388e6504e92be60008dec95db14a430b4adba2aa11c256cd143086e187a562c4c909ce367255ccb9d08e92a7e0b284bc94ff181c04643958c0a0e542d04a7388160d72525c1b7011928f60f280788857135429c853309f210aa510c6370b3d281627a84bd229e0f8c1f2920293f710f40719186936f13ac892496b92d626da41ac82f09a620d24e6c663116125ae90288388aab15544a24969861209124b3c48b09b614ca4b0c4e720c12576967921892b30c347cb925d098235c40d88e57175924262fe8f970e1218d43188f4505d1233e7b98a1c919b134471347998bfa185a3c3c7870f32170a439c81709a22522437c0831ad921361a592688a37139428d481b86ca20667568d528fab132498047a589fa18348d48e2a8c1b0af430646a1857a0ad40ea8e2b0faa0232334c6150d1d0e5e186800919620e5c0e68f910ccf38ac3454397861a002465881cd1c561304836868f0c62103495a9338839f0c3417881e109ba0e5c19d82bd056a073c7c181430c1b369c71587d489830c34260925c8bef1a2c31a8e40839f28fc0e784fd1d39073e26e81ce80e302a403845c98bfa3e8c12186390c623ccc6c384250d111306942868a889b130422692028aab134c40b454f8bfa13dc6d4854f0e1218cc94782e32589154e2b385611c1911762d48872871b17f430b929115b6174478e86311f2d091e31989cd18823cda0f4c2f31a490386070866112a504fe7e584bc81c3198c0f4886f01c204fc31f838d1212256422e917f09c613dc4b08b27048e206a22ec66303d20e3448482fd08ba2584437813f0c7e2c9c40d80e11a62256222ec13f0c8a21bc27b8da9027e191443784d51cd90e3698c813e85b30bd486142478cd2188c071895c827f091c43784f709c6198c09f896b01c225646e280e301b60b6478f42478cc604fc4b580e112b221bc33486230ca61efc3b3845d1086091a16cc81b0376432a123c0e3103504fe09f854901c217f47f28fc4827f03841c6849b027e036c1be8af920d6087e4ad884d12cd04fe1c680e110de198c332821f06fa04fc256849b161e2be41a285fd1eda3ccc5918f07046610045828ab907c23a2c350413f843e1834070886f06fa0e3433285fd0d122b6c24d86311fd212cc5258af9163e2c8c9478b0514e6101c1198343017e067455c86a11d2604fa10fc38d01c20b6424d8a4b13f619d47d7821f0e560b5c618421f8bfa2c8c437850109fe038433186611e0e2c14202821f001e006c1238f33158a4a3c25c82890c720df41778a730bee2be47df80bf0f4a0d0c8888ab8848f1014332824705ba0b5c0468a7315da023c0cd80bf051e4d9403f421f81c217f459189fb0aa618e431885551e1e3e5c10f8af91f7e2a7c7858ab88aa717f4591840501c20bd440c928f0492091c16e82d706fa087c0468a7315da2be454f808f033602fc147802d0686082c6f842d990de17f434786890c6618a425f82d90ce90e36437838d0a9f135427b86370c6212f42e48da8871b21bc26a84f70bfa1a3c9478da905ae46b2155c2f51fa90386437844709ae154c23a80e1071a0e04437844709ae154c23a88cf071a0d4c2fe82aa871b21bc2a98fd909222544070887110de111c26b855308ea00f4467923d0bb200441b28667100a426c466930f0a9e3452070c55310de111c8e68fd909223c8c070865312c50386791865303d221bc2a98fd90922233c26b8449088e11d41bd86430a9249b431e82d50c9237647c8890b12d2207456c8a3d037e0e3407080dd14fe043c0928b9f132228145108019185207b48054f4385fa138c3844f238f7a1dbc437844709ae154c23a837b089249b446786231e46092400c8cbb1322138c8d04f23919e25962a4928e919f154c4378447239a3f6424881e90cc624244b589610ca61f1c46787831e463e4440d8fcd09c638ea467c66312ca25ac43784d70c863ebc40288ce9e47111c26b84750c8611241bd925524da006431e81532571154e88485529cd712446da45539e4621bc06d8dc50aa6135c2238e6b09860b742eb4e6b90de036c6e285531cd53c8e984886e9cd70f9c6858249251d3716331906b12d536a627b868892bb11746e28fcc90df199443741e98cc619941868e6b1e4613dc4ae8f971cd63c8c27b86650cc6257427d84fd061a0bc431a8e41048e02340f48da89e471994791866312ba39ac7a186350c621a046c68f45884a17427a1c6651e46198c7cd895c9e473c8c6dcc2d31b71)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18540bb8cdb19ca2dac65c8ec31921051658f842d086a0a2c24381450ac707641848e56828b27bc58f842d090e0a2c17d814500023a1c30a867509b2158c71289a50865158e73d84871346193416a8b1f08621e5c0a183c31c62140c6728c73187e334467784a10aca226a0a2c9a3163e0a2c30c85e10c0e158c26c814509c627ca2b1c619163e17844d184310ca61efc59682c923a219f42b186a48cfb0b2432987bd1a8a2dec198c67d0d490a2e2438b1f0516020404284351b0d0a2e58f84870f4a36cc006806d0662022c4468231011249fc216859d062e0fcc32682d50cfe143c6bb849517b233a46488cef198a025c14592528cff0cc447187a50cfe121c58f927f085a167432681eb05aa36cc00a800d0116022418b892704c20912493cdb3002a00340b7857926ae49bc95987172315238e58f8331085a187a3d2c487163e0cc493f888d10e210b42ce87a4911b10b453f482d82a23cca33ec563132d15b617b8ee503090cc62438b1f066225ac2b6867d105920d618a814c905b2c7c24389d70cff0bcc243456d8ada0cc233ec43109fa074c7b1456d934615b2219ce8704c21a42198c487163e0cc46d98433105a20d432987c90e6e053417e8fb50cfa1ffc4568dc111c519f633e8618829b0bcc00a800d048a49bc11e814d011919f658f84870ca61ef46a287bf0ece36cc00a800d24da0bcc743867d029a15e449f926f06ca366417e867f1119238e9028926905b0cc4875820921122c7c2438db3002a0034036864d08660b54179926d0cfa09d4967823d139e0234080814d216a01e47c0467d85e63a1c0a690f6886736cc00a800d05ee0ae4912806d04ea3a8c7498309029a2e8a198c487163e10cc43888351e461e944718331149110ce2438b1f0c9a28a416a867d08623b5c1908495265e10cc74381ab036a37240998dbb00aa387407b8f5b07a119f624382f30cfa3a1c046823d1ea119f6514882d163e121c32686530f7a351416a8c591a9a178433e867b05fa138c8cc81651f723abc44c4d4d849a1e5c30e8d4d1c620f146798cb919a22dac1418caa9a9b1e5c1e1861c98b32c7c24382f31452193416a8e2f0f2e38a41c98e1b0fea22b46a681af036606a461f813318b2056c02a806d17b1386e15386530f921cdc32682d51c3641946a6cd4d03623e1a717c487054e194c3de8d450bc238bc456867d0cf613c417e84e311320594757c151240e1312717c6530f921cdc4db8e1a9c53121c58f87970786185a6a6cd4d134a42d270dc7ff1f1621a26a6d2cf1c52003c1224a29890e0bcc7af882c93af36cc5a1801507d63e84270496b9d0e22de71586188adb15b42d48f370fed22c63178ea68f2f1e5c2d092cf0d2120d62188e4a8f4b408432987bd1a8a1c9480f856d8c9a25ac71792051121121e2b68835163e121c55c89ee890f2c7c41a8a290ada121c7ac87a4890f10c475784871c3649fc53184fd015a045c715808d210e187431982951c111e9641a856d163e123c45892630f4922c67878d4c8f4b199433191f30b52275a2b6cb1f145215b43d2927f086220d445b47a5963e28a43d2856d916215b47cb4ff585860c540a682ee9f2f24fc4588f970cc622127d0c44f0a02053c2624f978ca61a943df928d0b821d9c7d08d9891632c7c458936d04be22c27c1cff512e522c64588835163e28a493f87a5086222de24a8a630c3e39146f68c9a8f4b10c46ef81e71ec60c8434387a4916320d480188e306621a9433188b70b5222c255cc4df1f6e0dd455c86371f063eca22bc4f108ad15b6320856c94533e5c320856d14513e5e41a89ee86d30da44c34a29963e20d47cb84310c3e0c8482f843103ce3d8c5148320a04321842d488629f2f402c7cb501f8606487c8ef49918586264280dc93f1f2f3e5c44250119aba15e2471c8e3114911361c983d0828b35b40a2844d0ab928862d0920b097a18cc510500d921a134c404500b90fe13443f74ff589a620924e7c5470b424dbc30e46cf880e1b3a4b4c2f112d126e62478fea91cb273c47285dd137120d67e088349fdf21ec26987ee935f177444248359fde211a417c82f106a26ba7f7c80511013f5e0f38e1a9e9719847a54fd5939647727cbc6531f2e1efa1cbc2b9072d2c7e58f886a9ea33b941384e4389a6038c2304b1f963e3d42698c0a704e92e165c289f6929f136c84c48cb919617744a744218ca61f2439b87c70f0637040df84d105fe0c04721851d0842107c6f14cd98c862fce26d8fae970b02ac13a4b7b9b620c0c6984b7997e62dec5bc83b117092d965b28b69075e33627e8c1a522c131e60a68c789f8f26840aa4fc5899a25fa7e1c7190e4a366a58fcb1f1f8343ac7dfc2090b813eee311845a957f2afc30b4b1f963e21aa409c5e1102623ea7afd2250b3a3d1415c86071ebe0cec0e891dc9f630cdc19c81d11b4d118e320857108c53eb617d8b429e1b34147868688807700ec01f818c9d2b151c74a83510f71368e26e8da29f5314ec8ea4f9ba5a204d27a5c663117d0cce1998534957300341bd8f4b125a19042b986370c622ae27cbc6630f4617744234a1f943e15e27c1c0ed25f93d661ba848f1eb13e068c580db23813dd6090811d1db93dce4e9808c9ecb2624335907d104d118e231863c9b9b272c6e64ee59dca09d27afc2fd0656413a7acc92d0ae6) (ReplayFast.packedGroup 6 0x38ec22484e310063f34940420ba39e00be18980dd05560da4022802f0cc63e0c352402f8c9e1efc38d82c71c1a00ac3cd86630bb614fc0178bb104161a946a9934b099a058422190a30d320bfc3838751046e170c48e8f848557193415580450c9e1efc38d82c701b6133c26e81db05ea061c7b59007124d0aae1558313008a0c04331882f0d4a0da691b920520b90c0632787bf005e21044c942ab86020c4c022864f0f8e1e0c3df87770e361ef41b4825f0cd60b1c06d8663246e469c21e82ab0d3e25fc2dc8d3c86d30c04189866306d21a92180c157008a00be4919027005e193c3df853f0e36198c163820b1aa60e4c22184450dad03fe18080ff05a10c4e32682d5008a171c18980dd008a193c3e387830f7e097c2258e0d1f5644cc2c68fcd09c6139471d88ec8897198c2ed89231cca389a189c64317e6037498983132482198c35280450c9e1f1c3c1905d234e3f3427184e51c7625fa189c0450c9e1efc38d86630bb6157c813429f9bda3f7c6db8c9b1d7d03d626d848b08ee112c5f48f9a81bb0c4c14f80f50cc6011432787bf0e3603742f288010bba243461987ea900320043ce88c48bcb011414f864d09160b5467840dd8c9a0b542e386410bca03742638fae8bcb125467845c7891633c2189c31301ea011432787bf0e36171c406879d123d171e2ed8663201a389a225c48b228a04d4098844b03a6040a189c29f01ea011432787bf09b6122c6e780db210a11dc1b290270626171a2c6c6630bc90a7e14f80f5101103762ac864f0f7a1f143c887bf0e36198c16382c50f46082401585dd21d6202c3ce80dd120e24842a2838b0b1a1a7a405c80b1166203a404c92b0ab2011432787c50f221efc38d87bd0cc60b1410490eb101248fc7134809858e00ac33185dd120a2454404854507161a7c06e858d8b1a110c37ad04126821bd410845c78cc6171c3d1429f81ea01144b5829f0c9e1efc91f866311c6243214fc48f06ea0a7c90a892d1eea33c24c9c663240125ae07a892b808a48fc33189130bb6389a224c4d71f5d03d607a915d0891249e16a927691c71d9c422c43d1b323ea43d944498892011407a88450c9a133c32787bf0f12244c8488904908b036c0228dce8893011407a84490c9a133c471864f0f7e1e2442248e3921a076c26e82fb031a01a4523848b21263a82267c4dd03b612546e49007030e060c2998539036a410c00681028893036c6e740f58892011407a890d087a3f048ed89148893244407a80451226198c2ed84cf121903d607a80f10cc6238c35284492495238e98988e28893137c224814b090f111c790928681eb011448984df090d03b607a80ed1f652116430884521d9238e2ee88c28727176c32987bd0cc60e4c35248b3887a476a2f2c5dd1c21157e71384c70abd0e3e2a285e5071e1622113c5450bce089a40cc7bf0e361ef4756869e8abf17041b2855f103122361618c7888bb117445940a3814639ca426c0911731071605081c4906b0214998481b802a2eca062c0c5258d1e963318fa68f2f176c4c9467f813644b2267c4cf1c4d19f606189f8839302640e445bb810e16ea2b1c3af25bd0a4e1498ae48a33027c6364007832e001a0e2c1970389121e32a87bf0e361e24331853f1036423a232cd1d1a5a0ea45ca444d9a062ddc1d48cfc872b18f46fe846523e10e4e29f902708aa1a7a189c80d099a24aa160c31506260232155c4d921960aac0dd80690a32138c78b428ba0b63f6c7638baa84df3a3c43d41459f8a2092022cb1f028a3d6402289ee84030dd42bc40f384fe4b02022c145017601140a28487163e485407982011c4a0e5421982c104de0872100c48701e60aec1798045028a190c58f82010c0a19d4743828b00da09dc11f848f072611b42268d0a8727123c69f847306de0cc69368c7900310a2e58f8145008a09be1bb848f00aa0f62100c0450c2d03ce30f8045963e10b421a8145090e03cc05d804481e73a4c18481d11cad01162438b1f085a051432682d504de0acc30a8e870f2e08041c983c31c620f144d286910866099411f80451a7e39d2022c0f3008909be179842d086a48547a8823d047e0a2c10e8035007e09ba145c435085a09e43898ed904df123c9a3813482ef13ac4e341458516121c58f81450b3a09bc6d9816f001a00540bb808b011249fc18b8bb682ef0a2c58f848704de36cc0bb81450586392c4638d8684df27bc0bbc487028a16741458b1f02ee36cc38290eb0c3e0acc33f8e8682ef05dc30284870ac63a1c30381450b3a0a2c17d814304de38b41308d9523fa4d9a137c487028a16744d1864d0516158c000856b163e05dc3028e87164e140c1f691d1028617847a582d504de0bf481b8db1115a0cc4638426f85f6055c12683a324d60bac7538265072649b400d867d19ca33a41378bd88cfb0efc1e38d1a84034b3c11582010d21158e0a2861e82ef185c0a2c28b090e2c7c21a842d0ac62c7c24381451b66005421683eb0c9a0b540bb867d163e121c6d9842d086a1e9441a896a836706d40d9868c8f4b2c7c2168435090e3ed40a6467d890e05140b78b1f051636cc00a842d07d6193416a8177045e18641598e870cfa19fe71681408cfb0e8c2bc8d5f0792336c6728cf319222134639417782de19041d1857b0a8e4224875936f1aba0f247538d411582)) (q (ReplayFast.packedGroup 6 0xae404a40ef81ba03bc3a481f120d2169a0f8c625008a1bd42fd8c3103e226e49678abe8c4b22043128df504de45da312c04512561bd2077c0dd0c9a03bc3a4887108ba18947eb897d0cc2402c352474981ba22042de88468de70a0c75e40ef81ba03bc37988710cc2194c3df826f12b91bce07780dd0c9e1efc38d826f12d6169e42b915f11690d560ec8008862702c44fb420b8de61eea0eac749130d072619c81d51b4d03be32680dd06264db422e84dd05f2055c0f3850f01de0c641aa820b0fa231f46308b81004207221aac2f9148a28fc5908d628627079c06e8313174e46bc271835510e248cc69243559fde25ac44443138c9a03740f380ef08ba0c4c1aa456f87ca05921aac7d106a9117e0a881150371116e007822e86ab335463e8c611a322f8c899812102be3002189c0711d2e187a077c36501ba117c077856f08b503be22f80dd06ca0c4c26c82f903b203bc1c2835506a6169a189c93f12520c4c8bb887088bf03743ea845e8adf1f14329445f86fa0d940f38ba726da46bc26384e308be21c469285e112fa200a22fc64f0e961efc2b7845e8fab037426a8ba706f91f163df8767113616a444e91291121117e7c1845e8adf1e242b7918f0cb9117e8c789d5107a117c4de445ba3a2193c3df87670e96116c352474b8c9e1efc3b38801225225fc2ef88d28627193c3df874b231e0c4c4de416785f6059a077c0ef1cd90e3e26b8153071d1e462a485d70dfa4a6a3a5c76713111b1e2ec86c6848f091c2e840ed8c6e03b497e458b86f600621cbc50b1a42383a105c11f1011037610580dd0e963e7c017839721d6162c0c2474b9f3e037412f820a81d303a409640dd8416037417c89ac8b1748942ce8589881e3a8a105c20b10f6251c6e780e30fdd117e21f834d81c6117c3ce420ba1d6251c32787bf0e3626bc4d687450e9609342ac82c7058a00ac3f7888310fa4d2c1058f99083a1f52105c64f0f7a35143e287910bc24c0c44485fd110a15148ed858b0b120d340f7820a8e971d2c43f49af935a1d2c4a389af2016389c332924510f927be2338f4093b70bc41868908935f3e7c4d7884693af1514770494f8c824262334c60d23d613f4334474b935a19044a7462381c643ca22dc62308b61d2a4e7c0e1141a2c141d68b16938f19cc13c45d9a6a200f42ec49bb836202324d6cf9f005d264e09a8131034e040a4c4cfbb0f4525f66fa888092d7198432887bf12bb22049188846928f3e7c022492b8bf60c820f8c5fb186207c47b64929a4362002131c1d304c606d45124927888a248e1e9886a8bab3fa485d85d49243103c206868e81eb364407a489b911e44a444d47878f0e43b2348c69102a9184676c8e830889183e308860f0119245648a887e923f020c159829b1ea124769208e26922b132443e4907816e10e2476cf271439238e081812c901f34fc8e645c58b8a298a215c495101e10aa10fc7a1043d235e6ac8616918b1a0438848b3a6a200e42ec489997a62eec1668be0860f0084183484f8b32174a215c08d03a610aa420c8d7125120be870899c9043021c12588208d371a6c046482385ce0c5c410c2e7035e0bb240cd02f25e6185a226c44d10322dc41d78cf890330ed41d38b728b5b1e842d6894c901f1254339931c901b34241d38d009017022c8f643638c6618c41b14809931a04940c648038cc24a5a3a5c6610cca26b21ddc3bb0e96193a3f5c7eb1d3520064b985df11a11fae5a38d11075634323e0d34f04e11e863d089bb06ce26523d0c36712f11e6e90e84c48dc338dc4ea41cb8dc213940e5478b8a0e255a3a4c36712e11c1e63483ad18cd1be64ab8ef10ad1000e5e18b2b07522f0400186f902b62fb237ccbf707522fe22b4c5690df20ec41d98b928df32e2c1da8d328deb17ec7b6895d186108a61148d088daf46ac518458d8b1a2d5a2f2c84f0d9602445eb45c78b8e16042c18ce08b8f322c2bf8c968b73185c0ba85d08b1b322c1d68c8e8ad3346468883b716f9157e341864a855f0df415744cf84fe0122266c8a711221e8445d4487861e1b32024c09b056239540244477998e306c1668c928897007c00e8002889302640e3444596f22e3a210cb6508410ee659483b921ca2da2210cb6f19da0eb466f425d9e0e40bc12e43b9a1aa0e945b1439399c2325c2c18cf6871f111c243835309850d3e3fa84cd113100be017888486271efc3e087890ad10c06779827885573bcc5ab42378bba389a113cd6d13b508467439315011903d67ca868e81bb13745a1402f808a03d406e802f1c1a0824875887b240a22cc413420b8df208420b3c4d9168503d601780450c9e1efc38d86631c1a0b1c10480f5098e13643528fe10bba08240b390eb0056156432787bf0e3619342ba853b1aa6030416a822f19ce32541a786f481eb46f401740dd805e011432787bf0e36193416380db01ba3f4c16a80f481bb082c06e80450c9e00bc70682090cc608048758237098e21cc7b2854510320d9432787c50f22089c70687bf0e360b1c01587bd0e4a1d2407f838b071e0ee475c8dfa846f198c06e86a5008a3834104802f21d60804105864f0f7a08dc1558301131225f42a2878a8603177432787c70f063f342728421128d0aae33188171046209c41085451b9508de33180dd0d4a1774022802f0416193c32087c70f06) (ReplayFast.packedGroup 6 0x1c84373881702c624140d2c1bf1291053e0638575213e185a098c1310aea04c42b991d9018e010c30b8e4f020104c68ec86370a924a4c3cd4101a4da0bba069c0c70c2e427c20a8573216e0d4c72780d31fca19046ef8ef881a7185c20a8e450c3e034c0598a1d23264a1a069c61f0aea190477c826d09aa14d425c80cd8ea60bba063c4090ba6152479a8267216e031c21884d5086e2cbc4e992871fa2380a063c4090ba615247cf8f35216e0d4c0218101019a08e41e48db51f6e0f2c06980c7003229540fd927081a7401c79a8f9f008615245d1926d0c8218f406981e0819b08e42e98f35079204046da8f9f04ce102485b84350a923edc1e580cd0262264483841319e6a3e7c06685490c8207f40fc84bb109e06e409881d105a9033602183530a9219040668019173a29540fc84bb13da213a080c239086a174c2a48fb71e6a0f241e58f9f081242dc13388b90c6613b4080801303f2213c2ae8a5524ea06940d6812c82030ef488f83c9081242dc838814f13a635b408081b913ce192c08c8d6e829f053c3f6c9d31ad913b671281f717ea34ba11cc5d31f3e21c46ee85d31e6a0d4c20486410a923e7c85b8b2f088e099c94388110732447c21c80b7016202ac26b85b71172401c3258eed0c32393c11c84911fb205cc1788c2109da22b4181885e89db38e442c887914a21fb211cc491250e401c11c8c9d170e32fc2768bdf059a2ee2276c87f003a13b4274867e847311fc44c8c1518262cfc11c8c168ac7100c2b148118c7a07f406a90708ba7480c96b881084cf152413388b91a42274c7c444f981320142133c4091e6a42dc25c8f9f18060d4c2a48c41117219040d581b509f2272c1e583c904ce18642fd8e4f0ba64da46da45d38c9607f483880cd0259099e79a8f9f0086152432086150cea174c102c267040a085a45cc9cd0e1217f42098f350c2e186485b850125d121de45c88771cc61ff24e6d1d91399202672b82f7101127361f59293082a1a3a4dcc9b90ae6152c2a4920307a526e679a920a935f028421449ad87fa1d0a4c9c7631249262601d802e92d72d9c5b684a11689257621686ce91af235c1c64947843219042b5905704bd250e6ea8f34928315a47aa8ecc91af173446b48d391a60e9c1da8b4a927f3f2431c80f8927b083c796493581e20bd40ed8f6a925703c497f4563813609fc2b1492987ea1f0a492c3a507052476011804b26660264628445188a207f2370c9970606244a0bbc1770dc124260d481ab22fd234e62f83af169122ce30a9304914716ac3fc489da2d242d244dcd0f08e5208641081551b1d21c60418f2a90a7185c82f861e907b3c1c81786889077322c2018c92906f173430946019216249449a893d0c02250a412d2f3073e40bc8a648138c6e466c69f48099a623d4228dc6650a3520066f68fdf0a191fce2a287a48fab111c321923d0e151f162a88dd90ae51e263b987e48e033d1c07646d7907a038c4de46cf8b32185a328c0e3112918962ef820f1b0118061c584eb1b5d0da604380890c250ade37a845c83c30b544c9403b807601140ef85590d9e183491281e10bc216640e68e5705fa36c43124241802e46c201dc03b01de082432887bf0f1243b4442403b8ab2077c36782b901de0d5401d81e113ee09042ff830884833e64216830883c3090c15b403ba2920be415c84dd03c20e1c01d862d0c563dbc54392b5002e397412080670c0227fc1b483e88d9f1564352c21901dd16f629e869e89a3090c411434f869e13443f9436786ce44a2123c6610cca228a0efcfbf028907264a0814581ba16f40778913104a05144c391e9132e00bc0df92410f023d0c0ef4145828a1a9406e85bd01de20944cb802f240a25cc32681c91b9e036c8e690850bfa091a352c0ef01ba16f448988250d4a0c0c06d80e312e642144bf84f1106e056483046a5858e1c6438d8d450e62204c8ef414581ba16f40a28f8320c64212123c637048d176624e8d668b7b03bc017885b0b7a16a42d7888310d6268c4958889244621fa2dec0ef0fde00bc32787bf0e3616f43ce88470bb221ea14dc0870536213a34dc86b0b5e2792349c6651e9d1a463328dca8cd30a3c367456d81421c02188c2b90ad9073e26989fa830b064434940ef81de18340c281cf0572329c1aa83111c5648920e7c1cf01de18340c2825f03e203ba0e7c0ef0c1a073c0c2460d808a07c61c692910bfa0ad415e86171c060c4434587090c6a3ac46c641c98bfa268c190845c830b03bc0e48185175e0c3411e8e5721f63dfc30489211f3107260e481f101de0374178830d1212400c80585bd10a6198c71341f181ba0724077830d05e2242480189cd1239072607781f105e20c345d6872b0d220ad415e860d1ece022487d868f22a6072433486d724ca14dc7b1812910d640bc22284db25111a4618682f103ce0cea0f8c0ef061a1c2427d84fd1e5103be07781f1008903be077888886d31374502869a81df03bc1b482b903b21a922ecc24326a21764459800d00223b7c3a486390d223f223a4c0f91cd20fa21b4c0ef05721d24330809506d2190c6c184c70f8a037444043698cc224fc1b487c59c4e1d2e2ed888486d324fc33080dd1c4e0da441d474981de0ae40f386a59cae0bf470f87aa8c4b21c402285fb244907c60f880ee8b4f4c0c8ce8ac483e3))) (q (q (ReplayFast.packedGroup 6 0x323c1fc89cd16ae02bc642828104fa321c64189910eb61d3c35e8063191a0d2c31089d480c7023c04185cd004e31ac7c9824d05c6278c03143c187560c1a135cc9704d632140578b57016631341d58405191e1eec3ae83078d6630a2135c405191e0eac14180a30ada1d7462686b3015a21ca03dc0611916324c13580a516ae10146478c9307560c1c03d8c88860f0fe401190fe80f7029c62680a9190a101464783ab00f60fa4641407b807a02942028c8f010601ec18382691f26386489f430796ae0c1c635407b8d721d8c03d426b880a323c1fc83ab011e09ac214407b8756101464783f900f509ae0538c4d080a323c3ae8e0b0eb202a464280a516ae1014647808515560a04141827d190e325c64185cd07d6456c1a090ad04d61eb4341857b0ead01866498061078232341ac89e717a202a44f249e7992601841e08c8d06b227345ab80af13cb3214141827d192e393c64149cd880a323c1fc83ab011e3cec4e649e382b630e24e6c3ab18510f062028c8f07f20eac4c8875d0eb61acc3a783c1190a02a4057887317a10f061d58405191e0a0413e8c87190627345e889e3191230a41e08b5693c744ec25089d585c630e24e6c3ab014a32bc5ab499187561014647807b811e108a030c405191e324c1fc806117a202a40538c8500f631342028c8f0eb3001c3ac407b875610145498c8e80c310146478c9307f20eac0478061182206846b44061880a323c64983f9011e021404189cd189a02b470989911bb601ec61c8c8716ae007464283ab011e30a435886bd00c127362028c8f19260fe4003899187561014647808f1d190eae1d58c9093072ff441d8c8c875710146478085075632541d88f7b19110eae2028c8f19160eac64a49498226304244cd10f023e2ff2202c0ab01622f445ab8d4901622d5c20289491c6222624a4cb57191623d61d78c949133322443cc3b5192921b67638c389077055c0ad8c3901924472202cc91080a325c05a8c4d01562f4442c886d17fa20ec1e1886a90db4cd43584859832e06546498beb190d20ee64586b50de2101464b80b5189a02ac5e880b7190a023c42c83fd107632342918beb084a321c61c831b1e9121663578519190e2fac649875588fe0424608440581622d5c0558bd1003a023c42c87552106012c3aa8c8b080a21e464980b7190a0a0c05a8c4d011e1abc4368785032230e23aacc9110f2324c29180b7190a0a0c042808107863c1c1cc855b1afa3a2c2bd8341093a323433b840107ba39dc3aa4879816a31340cb80ab17a202c45ab8407016e321442c8c8921661acc7288c9490e730a45ab486d8d621af435780b7190a02c45ab80ab17a2007405a8c4d011e21b428c8c8700c3018412882e3190521b62028401191642ac64648599c62322c20280b7190a0a0c0588b5701562f4400e808f1bf602d462681910326204661c87dda00e30423dcca4f0ce907a60a581e88f5710fc07191d68f17136c97f46f9861a0ae417b859d244a103c1848fb501563962283c23d04e9124e6b6859c87d309f42b64335928e30c2192c66124710abe04c8dee83cb0abc43541058df2124c19a85370a62137419281451af207946e884d50a1e391456c83e9166a02342cc8419008a141c69b8d29020a08ea1f4c415213e0fa42b982408df3124c19a85370a62137419281451af207946e884d51d52143c6c580430dfa0dfc1a885079816302459b8d1f089643fa249c5370a62079426e8325028a3744754849300861be2249c1e50a6e14c426e8325028a37442b443359d5214c426e81e510d90c9624985070a6e0c9430f83351add1c1e3c58568864b14c43398e4515b2187c6da8ca90c6a0c9441145079d5214c426e87071d5225e429884d51306124c283876d20b51c1e4bc80e31055141e10491008927124c44381e51d520df429b8d6f024615a443544939fc60794875861f0af22d64283845192ae25420f2c53703ca079c24985370a6213743838b9f166a11440a2867304f23a1c20c83d70246400444344939e623b5a228cb351dae450c14b853708a2124c0918ed307ad114659a853703ce1c1c76b91430a6213543398ea91d3e0a5c6db83251b0e38ac3028043062e192c228821d06e20912383ced7052e14dc1e8841903ce2cd46c38db68dcf13ac8f746cf868a188447a805e8d8f18dc31c80d883f707ec36383af07562d32363cc63076e2d2a2eacf0910e915be24e850283bb285c0ee808c8abb086442a8aa289db01143d544bb8fba1b1a259c2cf13c61c721f7c5470c8e1ee46ee808b05420e648e343cba112455c536426782620d5a11dc47f1855058e2488eca829f358c8c1413185aa078c72b40c7818e476409883ef07d2021404486ce8263031c30f91d901a622e409891350966053c0b18e2504ce17ec6189219197608ea133c3eb082a28820b1c1310966190484c81310296058a11cc215042600620b1c14f23b2058c0d2c21526ad058e0b1814f026212cc25d80d3117244d43208cbb02a230dc0b287530ade15248508c9b0c7a3f946db9007025a12643254163829e082409884b30976034c45c9135026e0a9c8ec80c70c8248f49368cbb21323ecc00c85731f6e18f40b281f916b217547de816308e20694210865705a907ee3838b4e834b241440b81a506462cb4398416381b611ac4ab88730596) (ReplayFast.packedGroup 6 0x9f464382df1905019e02e805b0c761274033807b187212fc33980a317a2056c0ae8c4d17fa02cc64280a5007e31ac13c8255108d029602d849d00ce01ec61c80a317a205745fe80cb00ba4a1c77440a380ba016c24e807b250e30e40338157014e31340ac8bfd01962c4203dc405191e017464983f900b60b8464382e50346320c03d8bd1014a02a40538b57190a3134986851306361bc4224407b80b60b8464382e51906017464981a3080a323c1fc808f00f632140578b57078230ba03dc05b05ca320c1708c87050e017464981a3080a323c047825101462d5c0568c4d0a2601ec6f540a3880a323c02e8c9307f2023c00e86fa80cf0eac0338bd1014631340568b57192202e40878c1101ee4bac0688c3881ef0c1c36e40d1816632140568b57075609ac71f40b980ba324c0ce81a11021028e02e8c93032e10146478513011e070c03dc05d1926101464783ab0415019e2028c8f00ba324c1fc805b0152029c6428c4d00ce348c643831b038a14643754067880a323c02e8c93014e313428980a5011e30444e486ef0d6607ca02ec05b07561014647808f068231341ae805d191203dc5ab891d00461abc35886b50db21af437883351872019c7be81c103862f4428780a91b0a321424e831b0276321c06180d080cf017464483ab080a0d0407b8b57123a1ae43b186b50de2016c626835d191e023c05c8bd1015232140338d850a1e028c0e38c9706360884643406781722f441a08c4d066a30e40ac8bfd00b6032c02e8c8901ee019c1d5840516ae2474357873900f6323c24e913b191a0d6458889df1fd50cd602e8c89075610141a080f716ae2474357873900f6016c647808101aa05548b783348173017464483ab080a0d0407b8b57123a1abc39c807b189a016c647808102b602e461c8c8d01aa055424e913a81ef01ec02e8341189a016c04080a517a20cf40ad815f18722ff406a8155006603dc08f8fea867b01746448405191e02945e880af190a016c1a08c4d06ba0eac7be86bb0d8a1b643b189b3192e0cf469182e10442304476a8c38867b02bc03d83410756015c214407b80ba32241a08c4d07561014647815700f630e41f480af014a32145e880291efa1b143b189b3192e1754643833d06360a0448286ff07ee32441e38c8a87d301ec61c815700ba322402d8341189a0d741d58405191e023c5ab891d00463cfc35786b503822f4436c86f10152070c642850f06363614643849d1a4604ec0618c1080f7055c02e8c8900b60d04626835d0c7218d431d83ab080a323c0478aab00f62d5c48e8f3f0d662f440548067190a308c8558c83191a0fd4702407b82ae01746448341189a0eac2028c8f011e02bc0528c8517a23df413586c30d8a1c543b189b3192e1754643831b1d75017602d8341189a0d742028c8f011e01ec5ab80af014a00dc6428bd11922455c64583f707d212dc08f8bfd03060094135805d0d7614643c28c87050621d464b44b78682313403d8b57006e02945e88c9107d20f34057805b075610a469182e1182230e47378898885332146268c87067a201a1f4c15702b6057c61c8bfd08d645f21aec1950326321c068cd23182101ee1a0804701a201ec09940b982be02e20c2ccff187101ee02d8047068231348ab8c8b00f602a464280d11822064c2028c8f07ee023c0c286b31c0a320c1ae82df190d0d760238341189a455c645807b015232142028c8f07ee146435781f281a3016c04080d102050d061a08c89010a020c8198c8501023dfc5e880ad16ae0eac61486b10d7a007402d86350c76023c5558bc9004e017c126826b18d6055c61c80431dc6057493683731b762ff21a0c085010640cc64280811efe2f440568b5700b618d431d83ab080a323c0478aab06ba30e479f8bc902ba093412a8bfd18d6032c01f8b9d1dc60d042ac90da86bb020404180851efe2f448198c85015a2d5c1d5826b17910cd624e833484d7016c31c86350c762aac128826a866b44ec646426b9846320a0f9cb57030b0eac27c405b80b6324205cc83b17f9018e38b8c3880b7016c0578061880a187a02dc06117a2016c6458b57080a323c1fb83ab00c501ee5e88b57003a101464783f70756023c1e086bf0ea21d74211850f1b0a12740478081221e017c599898280c30eac05280a916ae32146578405191e018402d8c8b014e31340548c8507ee0eac04780850d5e1adc35c874d0e2a1d8c214850f192a1ed464380fb0cee1a1c64b85c70bf1019e0528b57191602a46428405191e023c64a8e5113261ae202dc0610756101464791571912325402d8bd1014a02a45ab8c851ca21adc0f98795191a4b342bd85b10b66159402281df18d6019c19a405b80c2455c1d58405191e023c02d8c85016602bc6268b5700f61f7c64b80b9259a03f695e8c8c817332242028c8f00c20eac04780811556163c6208c8d07ea108c2878d85093a12dc61c90a7030a03f4608407b87821d7202dc06122ae32242028c8f00b62aac04282a704d60f1c5ab80b900f614946b881f307f6323464b92cd096a163a135cf0706ba165430e4061880a323c04280810106324c1fc80610a2631340568f7f16ae2f4403dc3ab080a323c031c08f202a30a2030c405191e324c1fc83ab00c2322c03d8bd100c631340568b57003a43fa031c405191e0eac2b6826b080a)) (q (ReplayFast.packedGroup 6 0x143c648852f189a2e6c37686db1d8d028e23f89491921024630f8d6b0ae9009e02d80270fa6009c1a8850f191e001c5fe8b57003e0274048839907e632541db8f3c81230efc648407b800e2ff40da81ab036230446268c3902b22722013cc911912143c647807b0a4a324c1fc8027024a2d5a03dcc911912143c6478c4d00f62d5c01c8c8d092a35f203dc3c71afa25246478c8d07ea0284287800717fa064c7898bd11db2055c88289c880734ccc7308928803b06bc6434007992202a405380071cb63222003c007023e2d5c0618bd1003a0244287807b191e14bc2948523189a324c0cb80cb191a0ffc1a280d11872028c224803904161d4201ccc8d00722aac1ee83df093a1c5c0d78c870636321430a908105ba19d2051c091014503460ad86ce819702a40538d7c80f7029c054811f16ae01ec1fa80ca8187016c01c8f248153047c5ab8c8b0152323c2c683f700f6322404e8039000e143c02d8f7917a23cec61440a9800e148c64987551915029e24a800680f7001c287802680732aac003807b17a2016c01c8efe80f7001c0ab807b191202a45ab80d1189a029c647811b0185029e0de8c3902e601ec644800709ba324423583c9014d07ce641884d190906f60688c4d01522d5c03d8c89000e143c5cd86ef0d6630a41d1811b1922001c235852323e2324c0848351182205fe23f8c8a8237137429c908d22ae1632068c0a902ae001c01480b98a5e3242014cb57191e325400e83b70051029e5a1837c80f7029c048809300f62d5a053c007192206f4608811f02ae143c5ab8f3f191e14bc62689c90147082c37740299852024477e4007800e313408d8c90800f3254003817f17a2029c0ab80d1191202e41d1802919160d0c648811f16ae30a471f86af049a1cfc8048c970c2a028c642402997a2024c014815707460f147978b5682ff029c0bf8006814f016c79280a716ae02a608f8c90814f02e40688c89015207cc05c804701a2029c4dc91488153034464480b9015230dc0f9cc9507462f446358565028a16d2053c0a7037b0424648417f9b4a2aac77a40a798223234648800701720f0c645847f014e324a08bc40d00b602640c98e530d5e1b643c2827b011a06c480c8c38814f001c05c83c319160ff40688c89023e2d5c0118c95074603dc357873f25b6171c5f58c870236313428c80a681ef013c5ab40d1800e02e41e48c90800f001c64840c3814230a435886bd203901ae5ab87bb01421d043ae4027a6661ae43b187c2800f323c05c83a300b6046c08f8109189a2d5c60880d119160efc6448c9526661abc35b86b30e721c5403e8c9300d630e40038c85004e1ed45e88c87007206f478c8c9680fb4ccc35c87630a260fe43e1406b882e10940d88bbf1919001e99986b10e761abc0118c8b032602845558aad018601ac003878507f60fd464b8c8d1eb60d6403e869503da006401f913718d501f61a383491d8101ae99986b90ec6008c02d827b00fa01ac64389af0a26324c20b8a4a80d7016c17f828725ca055c0ad8bd104ca01aa068c11b189a04246088193023e2d5c64780a101720e8c1fb847f1926034461c80fd0d7e1d0c08b8c8501ee3ce45e8411780b601cc1408c971e32321a07bc11f16ae046c62681091822064c64780a1017211fc64980f701a20e8c64a836508fa0e2424c80a9155a13e4357873f1e36045c646835318064b9c25a82852151045e13792db0afa41bc34f92bf112903f63a08b5681a32d5c05c83a3084a06c4646874100b61d744d6827b011a106c06840f782363134647811f16ae028405c83a319124ccc35c8763070502e664880b90236313205cc17f00b632440548dbb0212304405c8efb022e322a05ccc91023e2d5c07b8c89191e02e46448c8f26661ae43b180990706322c6be80fc82ff324408f8b5703e603dc64481570442323c0bf8f3f17a108860f98c91023e2d5c04c822102ff05fc0c08eec844303dc6448c91023e2d5c011815700b62f4402f86bf0d6630a477b908284171acc7298c9483e73244054849a82d73f0c16340f7992202a40848c11093603dc645816b08fe324c0e2c617027a41d420d90731c9505ae02d81179a7648a207bc0a900823bc2054c0a9192103463ef8c96819735f464640b98766047c5ab40a9891e11ac64480a9191e114c05c8c8b023e35f45ab8c8d0766008c999834506d502e62358c890152323c22983a50686047c5ab802306d64cca054c05b245a3bdc69d8c8b19261d5464840a78c2a3212052ce311915028e12882551906251c635407b822e3132033d0370c39018e04b8c4500bd009e35f87510eba39e401389b3049a09446358c97190607e4598829d049632342db8d5a80c3043c608405d87f60fe464b91b31925016e02d8bd10152018202dc05d1926016c6268197080a323c28983f90756023c211875f0de2070c03d8bfd00b63134033808102ae056c031407b880a323c02e8c9300b6313428983f90756023c012815f13a2017a02dc05d1926021404080831efe02cc5e88c8500b62ff403d86dd014609ac61c819d02ba02fc09c40a380f61afc0408083010a3dfc5e880ad1cf22d5a03dc081010602147bf8bd1015a0f045ab405b80ce0174649816b1872067402d8081010602147bf8bd1015a2d5c00e80b3190a1014647805d19260fe41d585e50502) (q (ReplayFast.packedGroup 6 0x1ce412786f104f6070c046840f0816325c645834b25b613942f383e080d701ac00e406f992200740028c8d000e2ff42508cff16ae044c035cc1108fe0292030c00717fa055c0af8be517a1009e0ab8f78803b3244649801d004e0184037802500d6163203dc7b50a321c3a037cc93004e016c94f406b9de62f42030c061192500960038bfd02be0092033c09301320aac5e8406190d6009e0308495004d01861d18005191a0074645834b07fa001c5fe805b07920f346478b57192a028400f804b01fa1abc36e873f0722171c78c8c87032a30bc6419159036221b2013c005191a007464583fd000e2ff402d8c89004e10341e78b57192a02647b48e530b8e1abc42c878504f602340d881b5187230440ac8116804f00746448005191a323c05083a3191632540138c39036224943ae875b1c161d3c085913b0b8e12744b74027800a323464780a1000e2ff4556892502b2064405f80a1005a0d2c3ae875b0ebe1cf434c86db0de20db42a1813b088215840e185151a9d00760dd8005191a016c8ab8c89003a323c050802707460f1c5ab9333009f1ae43b192bc804f016c00e80271e0e41cc027405d9962140a027c41707320d6c008805b000e00748ab849b1dbe4bf4282806d03622f4437b8024803b105c2918e66800b001c5fe8c91009e31340028bd102be00941af800517a2013c626800717fa057c012801d192100c60898b56800b013c62680051912017464780a1006210442098c8b1926019c1d281970a26070c0ab8ed900d500c603e805d191e013c6268c91000e2ff403080311916359c6be90ab093a0f1c61c8cff16ad00c603e8c91155601bc5ab8ed9131a0bec018851f0ce900c60378b57131a093476c81570062017464783f700fa013c62680a1000e2ff42128c390b2e02fc0c884d90a0a0fb40db8c871be6320c2e69039192e32141478e0080df01746478005191201f40278c4d000e2ff499986af0db201bc287842510d901be02e8c8f000a322499986b50de20fdc03e804f189a02840038bfd00b601ec046827b014e30e425c82a50a1a0fb400883610c1e3e8c03740a783220564157407d809e313402e8c8f014200146448c93032e144c03381c302ae3b6403e8b5680cf00146448c910dde1acc9998b5700ce080c6454067800a322437786b326662d5c0518c9280c3001464483a3074a35f4645405f9db20e1c4c6405d809e3134648835f0039013e0038bfd000a32240168c9100b62aac02f8bd100ba10243818a1b19160e8c1e78c9500c2021c0338c97009e1292033c4090b3205ec65683ea809f2d5c3a386b9009d0186648805d08121c0c645805b09de3aac0548c9280bb00146448c9100b6323c03b8b57013a4ccc35786d9014e0184645841106b2017404684ef2326063c0d48c931872321c1fc8ddb051e0a1c1f88c9680bb3244647807700c2322c20892cd021e30440028c8916ae4ccc3598087191e2d5c04e805b00ce321c0cf89f500ba3a246178c8280cf0a8c0334061992201841fb8c91000a322403b8b5726661acc04e805b08fe324c292842509de30e413d81990e85029e0038bfd017a018203bc1251921017e648800500be0494053405f9922043c60880771926017c0bf835f1921017e648810f182201dc64981a1000e2ff40028c89005a016c647809708fe0fe464584111afa464c1d183c704f6378407b40059922001c5fe800517a20344645805f004a057c0ae8c4d1872043c608847f00ee324a02fcc9101a210241e480b8800b0d4c648803d027200142478384800b00f402d806d1eba05bc002811b216e136402f411b82b6324409c83a30792323c08d80d119162d5c04e80fd0f4e0fdc64a803d00b601b420984151926052464b85c70b420c1422b85b70be1017e02d8f5d007a017c036415b807a016c0368f5d15560e1a09cc03d00b601b47ae835326260dfa08dc03d00b632441e6805880bf0bec55586748053001c5fe81a7035a06146264025992200a46478097000e2ff4012811b19160f1c6be8c8d07ea017c35d86c50e721d8c2138139024a455c6268513192504e628783c71afa32346478c892276127409c8c930a26049462641399e0e105c2f985048237323c0038bfd004a0fdc08d8c89074a018a08dc02900b60f345aa40d1877e35f205cc01d14363132053c00717fa30e40ae8b57017e322479f8c8f19220d7c8418c290d5e1ac436c86bd0272001c5fe815d00b606740cd8c93190e104c845903703e50076645840900b62aac053801d16ae0f3c9508439192602e45e8803100de0e1c76c401d814e322c0038bfd0132046c35786b50e7e1bc400e815702be2f4494e84b9192611fc3ee401d80b6056c6448c95094a325c30a885901a2321470180c30039056e204805b06a60f2415284391926143c759411b8132001c5fe801f191623d402540a78376001c5fe8c39017e05640c880a716ae007c04c811b0dde1bb435986db009604ec0659082823706ec0538b570132001c5fe801f187206440ac840900b6070c28784390746012c359811a814f30e4204800700b60f3c21c8529014e2f440188ed100d9046e0038bfd0dba3b1a068c297054632140618c86819712746b040c3813e3a6205cc50f018602e462640c38806001c5fe805b032e024c0af8def04f6380c0d680a988fe3042053c00717fa) (ReplayFast.packedGroup 6 0x34c099806b0c7203342998673001a003c26e80d1042a2082099d0250ae9034e08b806b019a14cc26d84dd0a6e2b6408d884b01a615cc09980d30ae601ac066853309b6045c6cb928910962b6426e8db51b1618d410b9167026b474c71990b482674a2410b8d8b025a04d409982d481a7033408b811b00d614cc26e84db109618c42a58db50a8e0e742b88ecd01a504ce9128ec91cad046e08b806b019a190408d85750af218e4318803712ce3d5a08dc1171ad600d430f843700b1045e03580cd235d034e4a88817240a2512035c0d300d604e427d8e870c32187c082c4371c5501ae06980d1011206c40db84fd00d6041472590eb1bce09841754105836e03340698e57023501ae32080d3036e0e1c0668e57036a02040358ed70c3e148c50f84a305aa04ca035c0d3019a041409c806b036e395a082c4fb09fa32a4743855b0c3d01ae0688139011201ac1b481170c3101ae0358eca81a7034c082813b13463b2c400813f8a46187a09dc0d301a204143ba880102720da430c4105820a221a085ce7f1d02186a069c13b0642034c06686411a4a186409c8617036a148c085413b81a63a940688e7f1e3206c41b490eb01524d62069c4fd01a6187c30c860b1f110416068802f020a148430f8d250836037406880a9057a369c78c81b126b104164a7810482733a947408d7682371484320867505e637b208bc6410c2e4c5c69285230cea3a047f1826d1bd9042e7a08f0a820b034401740fd8e1a185a069c4fb09fa369a066c641019a14bc295861f1c8a034c7d78db681a70334297861f0a5614943208332819b03342938a1c819b034c08280cd146a034c2968641020a033419480fd15b218641369016820b19046b240d3820a185a066c1d303b6034433985310862034c07e86411f5e02a47e380cc81fb03e424b8fe281f3037444340d3946e174c09f40d18b9e03442a4857301a61354802854901f23862069c5491f3e190433a80d3040a175a07bcbe71c7216d2069c0d10c32187c21b85990a92274c2b98ed701a62cbc80292a7035e44f2068c5490c82428406880f7064215cc2ff86fd08563be207bc0d10a9215cc0698b2f14560b5c94d85ff0c2a40dc6df40d19f3e15242eb82611c3102fe16a80248173171c70a40a983f24602053c65d116902967678f1d0c31028e42a8a90813b44cc049cfab037e26d203ec3091c7901de3ec8962804b0014012899880eb1e24910406f8a9203e4109821526a60f9c00c406b8a8e15cc7bd8a6c80cf010c1c0848d150901867ef8ded1d11016e84490eb14da010c778404f8572395c0f181d1116d012e6b68d86807313640f4403189ba0512016ce3d06160552013c02d004b4abc1c9401d83fa15d2003c1b10d8e0062002cc91000e0e8c0168b57004a001464683c3077e323c0138c88800f001c6478025003a31343818c90800f001c644802d16ae007e1d9886a800f3244012835107321e7c6ec801d189a043c0128417192600b45ab8e31191e027464b83f3000e2ff400f8c11034200c464282831bf500c664b8025082e324c0168b57013a15ec00e8c4d006219a46434031865e425c4054025803a3134012810f19210096012802d803a01dc626402988361a1c7da402596ae3044645847f1926324447a800717fa007c0028c8d19160ff40128c8f013a2c62013d333013a013a012c01d189a14940d58c8b000a323402d8d731a42127464a8b330ea238ac70585c725b5007600e8029191e144c0508005191a0ffc0cb8ebd005200945e8802d1912009c00e8c8f0a2602840028c8d07fe065c0188c110072012c68a8c9705060a246428c83225e055c891404b8052322c025806b0b19012e3598029191e02840038bfd00c239f45ab403980520074647851301420014646875d0cbd00c60188c85005a32240138029004a2f4400e8c8f0a2602840028c8d07fe065c21387610ebe1df4378847f0386071c6488c8b02ae0c6417f8f7b1bb244bc6438419101615ec64b90810cee17c2018c02d1912009c00e8029191e144c0508005191a0ffc0cb86f3192e11fc68a8c8a805b009c014802517a200746478513000a323401c82aa804f00740148c8f0a260014646802d1916009c644803916ae0f1c648402d805a3224013c027192100b60028c8d003a00a46478513007201f2013c3a3005200945e8801d191e144c050819700b60f3407e86ef004e070a014c01d032e0014646800717fa00c4644802d0052324403383a3079e0f0c5ab8c8b0132012c35989ac80cf00740cb800717fa01bc0338bd109ca3c4a033c031003a01d464580670146420a033c029000e2ff40188c89005a00740cb8005191a019c4d686b3012501be0028c8d006232241a2801d07fe4c6c0374093809601f60308b5680eb016c5558efb00223bdc0369043120101be0148005191a00741ff819700ce1b22014c05b00522d5c037806117f6322a030c0a3003900a60188c8910f200c4023827b000e322400e81bb00b60184645840b011a00a4095406180ea001464683ff07123da423f8c1100c2321430a85c7192900a60028c8d035a4ac4014406f879e3242035c1131921018602d82810506321c7648c96806300c46ae8b57192a0ebc052403180c232440378c3900d606b40188005191a00741ff8197000e2ff402d801f0132012c35786b50e7e))))) (q (q (q (ReplayFast.packedGroup 6 0x29444b1424f81d604b211bce4904f1088615c8808842f00649369310839b219c3fe81bf115500260e68008842306ac6ba420b888e3a02102c4170f5d080e4ab8dd90ad107f65428edc806b09e401a8ba083f70be448b41f9898e11bc13741f3937e20fc21e84d313c107a641f80e3137d074e81b8e08838f3c6419d41bd869e01140de84eb038e463c2ee8dc4838f13c447541bd85920114479823713d10666159860b0c3105263ed82c6826b14f431240d38332029601681308133124413781d3038e04d4052849910d61f1406985730c62196c0948121022a049c29d8f35026a06f42b9853b1e6a05242bc8209088a10748df82c50e321c8434f8783087a147428b8891013211ec23c83b51675034e435836501a63e7c2ba853b0c62196c0dec13502923c0c448869124f6222a0a4c6650cc6276444f40d386ca04d410480d3263221ac0a488911126198c2a282c50d221c8c445866d02ce4a2a0a4c3652225034e8898896814b1264248826f03a6071c05288970ffe06f443440a58f8a21ac8df90752632049c09481150242034c0f480a50fe21fec21e86630a8a3c0c31383650e46485c2bc40a5837e2174432843d0f3a198c4eb4099888a0e2c6038149184e32845c486af0326026436c82cd089a1a445f78c4905c60294659846509d241da0f4c863037e1fe2069c0d303f60d945f281e907161fe4721889083d310746278b4b181a112c45982cd18aa1aa426740d391a6034a0e9c491038e198413788d90ece074c422830310b9074e275871d1ff21f9420e86170c3e178415381e90ee6074a0f4d0cf10b9074e24c886a838f126416984910387196c7a280d8837b06fc07190a50eda1cdc374872306460c7c8e286a30595030e0ca80c2835b177c49e41a989be24aa010c0211bf5069e1d185ac833f0bec108419d89a60d320ccd08921d629b41a883ee83231514781418584c218642c4861e826348942ce840f0fae1be472b40e99e8a03a416988aa81d30ae407489a317ea48942ce85e10262395c17e84ed115904c60e8932481d3193415c8185026203a41aa819081d348942ce840f1e8a0ae41518ec9065a46ac3098f351aba27dc0c88db3079203a20c8c59d0572489450f8215081e05bc17b89f7062236cc14e8015011a393c0e88b431cae13849538b3d1e6504c67a2864d0df204c20c2c2b91eb227dc37c826682ff0bcc2684173957201920afc2f30566141a037c06f097505762fd8b5d168218620adcecb026b422453683bf06a20fbc875411b85ee0ae45c2859c820b13545d4811b026a04148b94149980e319c7038b8882772c2409cc3a915f904d608d81350c1228f208dc54f09ee135408d8da8826b153c27b84d50d1a046e3198a9e81a7319c63083a9169d03461ba8f34819b18247158501219900b6066802d09aa23dc069802d09aa045c25e84f7005a135432080d1002224b44258faf1bad034601684d50c823ebc066802d01a6135408b84bd0236148c21b813b09ea0e649ae900722ba034409c81351d9a47c451241359196045c32081348277128c8084135897a138c84c89530aaa04d415386190bc2200a09cc11b005a135408b80d3097a148c9ae84e30c823be42388adb05e2054c06d8fb30aea082409c86190bc2222433d85a50fc104e6153888921a2216a09ac90521a2254a08dc02d09aa045c06984bd09ea03340688e4b21d642240218dbf06fd034e8ec80d2822f111c7e540d3805a135406680d12526480c29a406b861200ba016c11701a600b424586310ae64a24099815b00d5036631889a680d700b4318857301a6122c08b813306fe15d4320806b0c322bb433a826d1bad01ae069848b092e045c01686310aea15cc6cb8133251218d408d80cd00d619240328217186e04d4095406b81a6122c08b802d0c6215d42b98d9702664a2431a849702360334320855f042e0e1c61b812b23a642d2016c11701a6122c016857302664a240a480d3027200b42b980d30916045c099837f06a2365c94485751f96125c08d806b019a190406c868d0c7a019461b812b042e0344320810311623ebc1b48aec81b300b42b980d30916045c2ba8fcb022e365c08d80cd0c82457461b812b1a4618f2016c0d30916045c2a6802d1096036426e8fad042d03662a6811701a600b408d813b019a03648e9812b02b704e40a4c48b1096190410b8e3505ee4daa09dc0d30916045c016884b0a9a0334090813b005a034401780d301b6122c08b884b0412125c4d588db230e25e206cc0d30916045c016884b0c8218e47ab85470aa2034429d84970236033406c802f24ce05244ad895f0f5620720a4c611000620aa06cc639109615342a58fcb0032036408a813ba1ae085a016c54d0c72034c24b811b019a0344006802d0af2085401f915d027605241788d9282930344066811b01a6125c31c854d001a00b42bc8215007e457409d9181023603341778e3323f104ee8e9812b10420bc416a402d8c8215ac06984970a8e010c06e803d0a96045c24591f1001a15442a68639019a034409d8baf230200b443b413b81a6125c2a3804301ba00f42a58117091647c42a8811b019a052409d812a8293034c09cc49705a9034e06981330c6236d4069813300d6045c0088547073a033429984db09ba14dc08d813901ba15e45f291f1025a04ee8e988768273) (ReplayFast.packedGroup 6 0x22a20f0c5790ae618e42a681e10ce60b9a0f0cfad01c2250c82f419585e609ac7764191818e386203bc025005a097c00389a3032200bc03b836504de03346548091087a06740e741919b7201dc01289a306ca385c016800704de033414f80dc819b266444a88bd0cc60642041c313011a38ac30c82950d1501de4d185791bae15cc3188f0d041203340038025005a01dc1d18ecd0936097c0ca407780ee15e42b989a10c6200940548e1701061a343e58508810715cc3188831062a020c6b6886a810715e42b986311346375c78680cd124501de2bc80250152385c72080250ae618c418990c90af20824003808300ee36d494a8195832a073e01680990fe906560e780908187065414080c301fb1bc403f40f9888a21aa066c0cd0ae618c407c40cd9c2e3574722861f015e0afc01283051aba187c7228617015e0afc70b802d019a0a5a07cc6410af215cc31b92f081db04a46da40e181fa1862048c02d013225c2041cdd3004a074a03bc025005e00b400e800709363f2c4d1883d004a1904041868b0c1638ac03b861f1936114203bc68d09c6478c137841d0fae02c404880e100ed024624d8ecd05b203e2041d1e3003a126c13782fd00c6020c04886190c3e00a420e87d70162270c0768ecd01f3365c08182fe81db256c4858963176a2072048c2a70e1a326c4e789571aaa242a031d01713ed00760408ded13ed001e7ac8307004a19044968007088e024476f837b071e3ecc00e8018800f0c3c07c80630c3e00b44fb80b1060e0c3c003864113421d4c076857108c60e540f040ed80c61d4c4d0802d13ee020401285730c6e15340768fb3247605543398d8e83a700bc4434063860e24b4031921506ea3c34038848f07a101c630a80b70d161a2414a92a680c701c40318307012324b4685854d012101c60788070812315d45e3857280e302ec031c02d060e0c4c483830f004a24b41cc81d3062201c40318951125a0c1c189802d120e185c72284211ad6024464d85790a9a172c7fa858a80c703740228d6b0842337c6768bff17ba40ac1fb859100c5074e18381d3062718245918f4c8623001c16a830f9cd60c1e3248025000e00bc3188fb7005a24b42ba839d060e0a96324864513320b548a380b9000a1a0416582a4860f18c47db8649125a0e742ba81330ae619140128007005e26641c7801903ee0b5471088c50171001e01280070c6a0c163188575053f02a472041178aea00b46b583130121001e320924d061a0a7c016811706e60dec320868b0d1a182428281b50e1615d42a68fb301d6001a08bc375005a18ec08b8296853f1904926802d004a0c148d2829f0c12390431a8958853f00940168305234a0c342fb4287a54e35da012c025244e20544b288d709ae0a1a012c02d053e276c012429f8bfa4c5c2a4802d093615cc1e48798804b17f498b82d512ca268c1199227259a00942a4864d05aa4a44850829e860b021c045830f0c1641b217fca5511d10bee6188f9f08b90b960ac867c85c3106c75b42b585e21d4c17342ab901603ea12ac3d3024a0f420f2d2d71c9503460688b42825f06bc0d8917e806b3bcc01a40ef85c6060a073c4391a763622056d0fb2189025e06e82090c1a3832047c57b0bf601142d9405380a6047c6784053812e014c0568c5d015e32f40478ef317ba40ac5ff81e50b223dc435f86c10daa1bc40618cc904aa307409780bd0326272407780e70a1e0c6422984b120ea126a12ac11319e1079665e8bdd049a095483d8e4718ed025e0f28cf5012e0aac66f409799e2079467a805900662ffc5aa8cd500223bcc5ee81250b220e646be8d57012e339c6768eb51885079602c8011056a07941cc8cde83cb079467692a119e10ad620b840d19be079467642ab99e2044c23f8c1c83cb2d5466a80f5874a21aa04bc3f319aa2f742088419082e102c6738cf519da0d1404b8f7d0d761ce41ef8bcf05c633240d192dd259e0012077cef3023e2f748158f1117fd02ce17880b301de0cec15e82b50d1e38ac22f80ef1cae0cec15e82b50d1e18547158709016618d415581e501ea38f20f2c6310aea1a3c30487090c9218cc0a881b9098a0444966925b07b2079215ac4ff0a02369a155c629260d03be928864503c60744715868f0c5212bc5a18d8301dd02ce3198339066e02cc15582e5056a22e4170868f098a18248c942af81c60aba172c64506ae03be10c80ef110d0b8627f903285570cdc19c86a10556138c34786091f610b2e45084e511550aae32282ab110d0abe90782ca85570ce40dd887f122a1e02152ccf50b06337214bd25d09820bc468b4289881a26ea143c6410cea259491382d711710a160e58c9f133109f6496874881a300b406884e084f712b40b2426d8616124a135c02d09c1099626a8eec812b125c37140398076025440286530f7e09ac46187771312077c01d803904ca243a135c09500762442132cf8f04ca34f204ac0950176077a04ac095100a211c2d4826f131209ac32987bf0ece36642b285c084d716fc4ba4095812a201442385c91311025632a87bd1a8a1efc3b3826f1312077c402826b007202544c7897b130a36642a988c8812b195440287bd1a8a09ac32a87c90e6e38344c48209012a0a9c47d426b91be488446a4265826e0f6c49f41dd8ab20862004c00903b9094640e890b12da)) (q (ReplayFast.packedGroup 6 0xb4c035813d00d201dc016865b20e6071431986311af610342b981c309ae016a035c06b0dca01a448d82d301b2196a035c02d00d201ac03b815b00da02447ef8074812301ac0348ded00ee240c0c84075920e392a036c06b00d237b403b89030932371c0638fe30c6a18c470c89a1026615cc05483791fc6375c985810105ce19cc03a406b80d201dc30c815b0c3e103c0168e1700d601b412f8fb506d223e40b2875705de19cc03a849913ed01d67f18db5134218cc5e6406d80d2186430f840f00ee056c035802d1e0a15247cf8f351ac226846ae8843018e28d4719806d0dc636d409684b100c60a6461b406d892212647f2406b9d46173470c406980d619047d780690012135c13e406b8a920022034c2430011016e0f2805c8013012c004805b00d218e4035406985e605bc0168d171276348420b841b2232289a02dc00900960bcc0b7802d1d16140c02d8db3001a0054161881b00da4d5468b815f050d016e01682f30096002402d80691e2a168420d893a80d30024016804b1d1634ec03480891aed01a60168e8b1a76392a02dc2f3005a105c49d86350c720b0c6d985731d2a1f12004c04b05e6002403485750ae6016c03580751d2a18d4323809106a20e643cf8efb011618741308822812300bc10485a10bc2219c4e088c080eb01a402d806b0ae60d942ba804b05e6002401687c5005e026405f892d019a061483c82e7056618d46da81e1005a00bc066820900ea0242066c2d5093649e44cc40bf85e604cc2ba818504890266004805b0096202c7da84b1101600b421c861680d705bc11781330ae60bcc0b78df9259e0b9c12283511161016e034857306e204cc2ba816500960bcc0b7800900d6016c0d2882d123e0c5a02dc05b00d701a4035857505e615cc1b8813324da36cc0a382ed04d208f40a08705044d01ae034857306e204cc2ba804b05e601ac6d9926d028e0614176406b80d215cc1b88fb70266059402582f302de00240168099101612c41d08f7902be0c5c416926d032a01aa02dc0691f6e016a04cc57306e23edc099857505e6190493781a51b6649b40ca80d70c9618f2034c04b0c72151c05f8e91030a18c405f80690c82151c31b86391d2208f404c8a1501ee42d46d98153019e012c004802d040206540e582d508ed02660258547017e01a406686310a9603dc06980991b6903de004802e81a700241ce82f3005a156406982150af2491c1b2803706f600f4300849b04f20a9c07b810d12ae107439a87fc821b13ac4b640f79a6e03dc5c840d393320e749ab81cb05aa26c412840cd8a8e01a431c80bf1d2218c40258009005a033401788ab1b6a0614248884a819b00b410a857906f625c41b2802d1c861fd2034c639017e42d4179854b0c6214ec31b804b02de0024016810d176e051c164821500d236cc380857904f2019413783651b6a033404c89711b3221043b2843f0d3d02660168098819b00b4153857906ca0194004809904de25c46cc876d0e6e0c7442f40bf8096002440586390a8e18c43208ff1017d01ae3ab808100d6289c14240bf8a8e012c17986390eae18c4004802d1c96186415d82931d0e01ac4e58dc7017d012e1798009005a19040cc8faf005e033409886390c62152c18980e901a61a3418a82c100963a1c30f8fd5015609e413a823905c6053c989910910560b541658bda829f00b471184e081a70bcc01680d282630334004802f005a04c418a814f0d0a0c4c282414f801200bc0668131062a04cc2b985750c820664179816f005a425c0a783130d12059c30a86cd009602ac13a82df0c7a204c7ab4167a12e15cc0168009005e03342ba8131029e0c4c18a8d86829f0a943418d5f0c2d04c62b9857503320024016872b02621a3c34686091dce0a92098c2f3026615cc2ba802d1b0a046c93782eb06e209844fb411b851206c46bb40cd819a19047d786390c62046c85a84af0d19046e31880e9151e151c2a5863702ce0c540148e870f36187c0a98239143d03a630c868b12321a22066c19902de08ac2b980cd0c062afa066c57306ca15d410486411f5e059c1799309098e00240668ca9012302443e681ce819b00bc06640d39a2e1412068c2f310de07ac8c9889c80b700b432084e11f5d002600480d30c820bdc91282b90b3a013c0048065143e19d4104840f005a03a402d813109c210e40a7908908ce02c4718886b01a213ac71c40d18b822302052c29d21be20da004cdb3154e1674912800d002a103c4b4804f244a16742078aa700b60ae417b829d014a0c2400440a5853a00b4320867501a2138490a861280b70bdc0b380a5123e09b4016811b1e8a0294196922502ce1d14016805b042643ac5d782211de618dc22785771c660bfa109c04f014a0b8c91282f70e8a00b410a82131ce208842a386051fca0b7c49d84c48443013c05282e30572088426290df0b9a3ed2110c06f0051029617b81670442395c027802d014a36cc063859d244a113c14e8f1f05c21312052c26700b71d1402d80a484cf0ae4016826713ed013e186804e84d74c4c00342438a924d4c1218f05125e3f920f9d1df22da101c18187370e461aac18e831f058a46146cd41e983d207ca0f0c209054e218c91a88ba80eb07841b2802d10d602ec17a89d9104609bc12387910c6a36d4048843d20de151443288bf00ea) (ReplayFast.packedGroup 6 0x190c1d18435086209bc03a83c3079218640ad8ad115f62c1c592809b00460d0c72886b10d6e1acc38a8795011e059c5338121024e293454480bd03261ed434a8aef08fa07b4151822d1ada2aec0d7827f03ea29d44d6869319fd059e0008ad11d922bbc3da810f1511056e000861907860e8c08a8121024e056c04d8167195e1ad435b87150f2a023c0b78a6114862a0c3da8ae9054635b40d782e514e105be65786b30136100c2b1847f14ae294c0cb8e05046629620b3cb0908fe29a20adc001159a11fc52d407582b601d41d1813b00022c745678aeb1606026c14081a308061e143578cae82bf000430c415b80ea04c421a80010c323b240a2ca65163a11fc5814075827604c41de807515ee000430c82a31ada063c0d78acf0cde18b425f8d670046000430c8b1d161a0ffc33f816d156d01d65758131077a2bdc5908001159e04ec0118131163a068c314868d0c5a000430c8431074619bc320864301360a047288cab0d961adc12683ff0f2a023c03a92cd153212f42b28176828304c40a08ae102b629f40a28adf086a000456383c30c322b5c2018ec900f62b4a0a2c13b0c82190c0a2415b82f205060a08ae0828f0df457d414194ba04ec098847f15be2b5c1e18e31028105161be814190d630d456a413b9416283c09d89fd026205041e1847f1411050631f864309360504321863f093619041be8a07043e10bc435841d07123d4c6be8f6d008a0eea0a0c6410c8610c4435837d01ee284209dca03022a282a09ccaf115ea0eb450341318002187a086c583133101f61208398800301f40008846808f011c07b813a80fb1904126821900f903fe57b83b5164103de07b9115141103de1d383af140d01f607f824d021a01f44358131163628bc779934914222e0c07b413180fa21ac320863f02820bec022885514322a6c77984a6821b03fc126807d10d6190431f810d026204e417d8615008a472c42a8e3102e2051209cc24d00fa03fc4358a2f1de6352c5088afd07522c2477d80111c9904c603e886b0c8218fc979845d161228bc7798d4b02722842086c07d016e190431f8061021a185403e862b0c52472c2cf8d7d03fe40b207fc24d00fa190431f80ff0522051c098870d0c2a472c086c45d0d4a04320a3c24d01fe0504148866f0c8219c43218aa3021a096c06780a715c645dc81f826f0a722a2c287812114463c4c3dc414180fa190431586290c7e117453592651b422772098c29100fa3bec6be92f3002e3db412540ff80fa1904321837d01fe01f4320863f0c86087c12686a5026103fe54a8253158501f603e82bd028101f60a380ff0c8218ac314863f00fa056c000821910aa2a5c5a085a302dd056e0a3815a80fb051c0ad815f028e03fc320862b0c5218bc31f80010432215454b8167011205bc2d18da100f905be31f8999237e2ad20b3c14702be19bc5d3863f02ce05bc3148083030a22aa0afc14701fe18fc57c815b00023f7c7988e8523962acc4cc415b800204320a3c19101fe2dd43208039114a057c1b2819502b6190c32987bf0ece09bc0a38ffc82b7033c315867107a60f4412a812915c629f456e80450a264284570815b01f6023419c8af8828f190c0678641007209bc337862d083a3674271814709d612fc0a586d6832b190c320803904de033c0ca415f8c86033c32080390ca61efc3b3826f02be06640cac9bd032a13ac63a41998c8609bc90d41958c86033c3208039137a207c4db41918c82190c07f80af016e2fc41e9826f06ca00e490d888e82bf190c1378d9912e103fe0a0866f174e057c33786410c5218fc31681910002053c6d3821910aa074453c8b4116b603fc96688ab0f322a6c02e85131541064632080010d49057e1d1866f0ce218b40af80cf008a2b8c5908127092a0f1c1e183bf024204545458a1116362bf43dc8a6900464ccc0c986b50de2303c18c81c1089205648bc8a77082e28ec02e41858c82000410c863f10aa0614317867109d62a8441a893a830b18fc32189c5055e27aa0b7c63f0ff9059e000866f174e097a0afc63f110d056e315933e829f0224042895c828f190431f81cb007205da051c6410c7e0864051414594020ed454a4141800204c657c863f05aa190410c8a9110aa26d40678903014e0c0c569410d8c8218fc2ae40ff8c82000410c863f0c2a1a944cc8855151a2a8c2c08aa481ef0ecc57e40d986061c9c39887e11b3603fc18e916d23be0a3404f84f31bdd035e3d1866d0fc207ca069c7a30fc21c9c29e8d4f1f9e11ec8b640cf8122033605985fd01d102fe4aa88d080a704a402940b38ef617043bd80250c5208242b581448123013c01740258ef600e401286530f7e1c6c048897f1f22485c0a24025809e00bc012804f005e194c3df8777130e18c42fe85d107b634f2048c77b009e00bc012c0910049026629e854513e1025e2fe8dff004902462e4800880eb086c0fe406d861a43ec0f18667061a02cc18681e303b2079c87d81f100ea18d47208d8d133e05540468013124201b41254075861a0bc492e868b0b760842027c097009d01b67158f98809f013c352406b80a6108202dc05b1236056c034807700d600b415580c71c3201b202dc06900ee01ac016813d00b601d4323894b10a501d602d806b027a01a403b802d1b6a0f2c036c8531a42021c1b480e080b7))) (q (q (ReplayFast.packedGroup 6 0x1c4334097800e2252048c5ab10d501fe003882e80df001c4ce405f888e21f2022c09f018500c64a0886a800f00c4048805f0146143c018825f008a001c7a588bf10ae1ffc2ee88cc8063001c44480970061017e018805f0a9201bc4bb40078062001c03f806f001101fe01880071302002202fc0090061001e051805f0ca61efc3de87c70ece1ddc6a28783000e21f4273828b17563e3456293031fb640a46fb819b08020a3c050807e800f00c406e80070fde13640a580a880bf001c018864d0fde017c43d4007800e00c47ac920510f5028e051803180622202054c2f503163baa051c02d10fd00f676f887c806300f4018408f897a21f201cd28710f900c60ef81dd011e00c401c408f85ea00ba041c0ef04e901f63ba8e430ffd017e13581728003000402f407b800229ca035c0011b4501a60008b2680cb00041c34063800205ea021c001223500ee00090b0805f000433a402b800218f2003c02b0c9a00b400380cf00ca00bc004901a805f00ac00380dd005e010c1bf82431bad00be79a802a800f00ac326803b000e01940168e1700c6151c37a90eb211204cc017804513424aec72381f7022e3a5455f85950c0e181492d806901023a2c388815522720ad2034c00110d627dc21c806b13de255a031c02b125a193401d800700ca00b443580dd00c600bc022839d00d201ec25186310ae211143ea8d3b037a119203dc02b0076001c06e8063005e01a40548045005a15cc4fb82b500020cac193846719e101a615e906680c7000400385491e6a04cc723879109ae426470c80c7005a12c4031403b80d200ae01d886b005601ec06d886b0b5e373a03dc07b007b000401e407b8072077c0ed85af0c9e1efc3b380bf06ce01d6865887c80174484005403b83be03c401d403d83be0e1c01c403b805600e40ef803b005e291c49a81a90c6e2d7c01e85d70492203a015c03b1226194c3de87c91a8a1c94067899720d6170401587370cc2479c6a383032052414c0f988fb1b36101c14181970b0a089404f8743018a354a027c48b04c61e2a01dc6a503be00ec027807b0ca61ef46a2803b00ea261a03dc00100f613746c1404f809e265a03dc07b008a072203dc00105ee19d401882090c9a0adc706407580020be415c85a7218621f202ec3b910d500a6330802880a30c0c353404d86061c6438d8d450e623f748b6404980023eba023c09f1bc500a606980d680471cb43684021813e065c6f1400182be00840118001009204a40b4804702620f140264001809200840008029008e000432086710c7e014454e804d10aa4b3c1384051809200841e28130809b2adc590862b0c5218fc58185a30219012601080010ce201341808048809b4cec01040498042008c0948a9d008e190431f8854808f008c0108123008e012406d804d0042015c011811102520004338863f038e3722026c04709c6033c2f08641009a449402285fb0d3501360118b0b0041012601180490041011e0118021008e012609481890041011e0ef80210cde19c406d818d1de6008c010812903be19bc33880db030e04c401083c5200e0512011c0210002008c56f8029879e187a011c0230c7e190c24d8ade8047190431f8643026210c44358ae306fa2b540d387a10bf60112010c0230c5e19c41748021008e04c42188435081a008c000866f0c8218ac31486710c7e18b40db80fb090e403c282884f019e130c901801705aa2c3c05140238042008c25c84130362011c0008425021610c482583ec8047008c02380210002187c30c8435053a0a22011c6710c5e008c31586290092168c01085d702be00a41734049800218640238131086a0084206862f054201ec02481ff04660a242fd859a80930084098840d008e10d403d862f0ce20b9a011c0010046011c651861e8047008420b80470746000402e8131086a0ef430c807b00462b9c5658a5f01360b340288ab10d6e0a8438a88cf0f6a2a02011c05d0262011c000802314b6008420b84350c3201ec5648075059a2aa2011c0230042105c0238131086a000430c807b0746026c024804c80f70a8c52540498d6e0174098804900eb00040b6861880931c5401180010c32011c2188435004201d455e8aaf05021ed40248cab14f60c64126807a80eb008c02383a301e61c5404d827f05620c6412680010c32011c2188435004201d43da82cd14a601ee0d588ed0b32097a03ac63f05aa2b4a02ec0010c3e00840da8047000218a421a843101060e5a023c04700ea282a023c021008e017403a8f0115ed01d60108001027e445a02ec1310c86190431f886b0f42033c010804700f6105c337862d1afa148c02e404790d6008427186410c7e190c1be80f721fa011c1d983a90f422c04291826f1b3e0752023c86b0c82190c1be90fd004218fc09c8523093500863208643027601d44358021008e0df487e407b8c82190c1be80ff10d5011e010807510d604ec07f8e310261008603a86410c860df4098814100ea023c09d80210c8619043e840218c7e190c24d80470042101c1ff8aff15e63fa42fd920a8043049c5408047085e10dc0008acb00422bfc03d8ae7054602340d78a6f06be2bcc25081d702422902010c19700022b2c04d86410506008403e8a94808f011c435408f80ea04ec592886b0c82190c1da814680eb050409d81310002) (ReplayFast.packedGroup 6 0x9c00182fd0222016c02a82e9005e1d5c02184e102a2166202ac97d00060bf42f08673024601542cc8ea302ca0bbc25e813710fa1a74444405580060da40dc813705ba05442eb887d048e0f6c2208d510955009e31a8633081e3484281893b06d206c433986de804b003c0258a33007e000c44180271ade00942188111233e015464f80611a41015603680550afe08ea036cc2d1a55018604380e08087050c7b9825e804b02c40258883004e35bc08e8d5d1b6a18cc239886b001e28cc01f806100da010c012406d80b61f4400188e700d20c0c42d406980fa225a030c8711afe1862013ca3301620f3c094805908b6009a025cecb025241ca021d0170c31003e37181290cb618c405883cf00b2003c839822f1466125c092803f083a000c178833f0672185417e85b911de125c248826f0172229c41481e8807f00d47a281290dc500d6179805b016210740018035079e04a4248804310d6128c779907304f228cc8df8615007e075405c84cc807f357401a83cf025241cc51991bf0162128c1798ef304f2185400192a1007e02e4275899a807f21ac0298cdd074e334a01ac0b11ade04746ae8db50c6611cc7658a3300920bcc02d80030246044401f84a31de600d413b8615009610e469d880b183e21ac76591bf00b6000c030894d1316266a030c38b1a56015664e85811a51012e435852104ca1de443e87ef178a0b8c60f84410dc2012c2d589a8809725340ce8974807f35bc0588ecb1b6a18d408e8d5d0c660bcc5198049000610c421680551276012c01f80610eae186448181af111a085a030c6310c6a000c14d817e807f36d43188ecb1466357402d824106c6059401f8fa280970bcc31a82e71f3a053411f810b06c6006201fc0030c2a029407b4025901a33ea004c0a300b6244a003c3d10fd621aa001c003004a185c30f86091d0e0c54003850101fd001e01280030c2e01244d18007001200fc2338927091e206201fc003004a185c304861f1d0e0c5415d85e11c8a1e6402582f3134602cc030811b05d608d4034806c800f009400186170c12187c743831505761784722879900960bcc2ce89a300ee02cc030803f0236196c175806f046a001a03bc025000616743cc910903a501c6101886a8013268c3048008804b0194012807080d336d432d8dd300d202fa038c83100060c4c30f80811bda326c03280030f32097c418861f010201fc03b892700d201c2040c0030c3e20c43cc8bad24ba0af408d407f80ee08640328db700fe037416a80f1189501fe4d18dd3104901c6801806f01ba030c331907e80d344246e9837c80c31a2434683151c5500fe07682d48013298c383886a8007000c4d191be8007268c0328003062a00fc2e482f30012018446380690176050c4e5863505d61a2c11a85e11ba601b6037800790fa199407780070132035c8ca85c280c300fc1798003062a019403089cb00da1854038868f0c6a345a036c04905e6019418a85c9098e002404089a30c323d442f0823500fe45fc036407f8bc2268c340865900db03bc037809900fe1e92030c06500060c5401f804901661a3428084e0807f019401f910904de00fc322865b1b6a04840018315007e45fc2808061252204bc32289a3011236d47a981b3121202b4032825f00da016c43e866522fe138c3228db5252210740328499010626d47d591331f9a404c3bf862311c9020e10c886b010611340828b51059a2ce2041c21910fa19945f28bbd0fd209643fb403f80ee000c0308619007e19cc032929104be2ea4063806f0cc6020a01fd29100de198c043802f007e131c2e58f930aea020e06980dd20fd018600183150c2a1a3c07486350102021c14482ef1b1a0182036c003062a02a43228db5254245fa01fc315010e36b40d891528007019400180251061000e4d180651ada21ac036808d0106012c024809313ee186405a80ab016217849b189c7046a082401f800301de01bc00385ab0f0d000e10484c710d6268c3228db50cb645fc78380d5019e000c25780cc81ab019403487ce807f012403289f70156271c1049363046a0bcc11b86190bc202c405a84c7009621ac4d1868301520b8c6da865b04ba000c01f80cf910a417406787f31071033e4518786800721ac067837d0242000a067c46908ce000a049c8b301510236948838d016e380a036c30d00da43144908da68107020c6b6808d110a019412f89a30cc6024c413805b00ca097c43587f7201644cc2d591f68127016c801806504be268c12e82192016024c884886b0fa20df40828b52819b05546a180d50199024e04989b51f4a3eaa046c06504be35b443589a301de01bc03b80c3000e16ac06e91f68107019412f8d6d01620234073892100de033c17e830d0cc6020a085c27b1cf5041608283af075231f2082cc7b076a31fa066c557005502fe12e8129124d025e76e803080cb041443e87750882019405f802d000e0334037853f0cca23fa032c775005a001c066806f0a7e041443e866500ca02f466c87ab012d03fe059868c8107030c05180f102f900fe134821d007e020a07bc2731a0e3b62003c00713290266003809881e7001c32840f1800e0732077c00713310376003885481af001c4d540d3800e23f2067c00723c5031e00388328187001c92340bf800e237205ec007105502a600388868147)) (q (ReplayFast.packedGroup 6 0x44b88011015e03b445286ad014602f2008c033012a02a404b80b3023e049477980ad06fa00044b881570946016400d88a50d5a306462b8bd518de064c1078f6080030004001804500b200441ce800100b6000c03a856f00da337407a8cd2808b016c03f8157010a02bc0768e8b073e314c088807500da011462d40978066025405680a9022e025c012c26f10f6000c012914108c1025e08b803b015209bc43d806981c61fd43fc87f700d2450404b8dae822f02cc0194111998203d4661407d80fa2d82086c00708e1028e6608cb50636315a047cd7d1e0e023a012c02501450276012809c8013009400440e1804a0382054d0010151042e0ae80a880cf019c0544105804a1b8207fcfe7015103de5e580a881e704f405440f191e202a2077c025136903b601284b081d3371c05440e7995202a206ec0251d9d03666da80a881af195c05440d58c8e02a2069c48d015103460128936819f009448640cd804a216a063c0251261030e0128316817f009449940bd804a217a05bc02510c502d624480a88167126405440b1812a0df203bc0251272120c498405b81524164054805b00ed025e275809880ef02a4019849100ed00de04480850116103401b405f815200fc02f846f06de3b2c10292cd0125025624880a8811b125c05440579a1e02a2020c1630151009e47080a8804b02a416980a9004a0254137891b0076000c01380571122225c330805b0082223c42480910269015e0548027004a0254137891b00ae025c02d808c812f02a4013891b0076000c02b87650eda1dbc391879d0ffe1fe427580692491009e0548025012a09bc0138a3912e1009e0138057004a3a72046cd99234645043fb4001800202a203bc37d0fa2333a037c39b00b901b627284f1131d015e054805705f23d1432d8631012a07ec0ec833f057a097c18585990b71015e48d80a88083435c1ab81bb05fa3fea01dd073015100de7018092806302a4118803b0c6e32da012c6e50151007600e807700de2dfa00ecb8d00da344a009c08d01510036118822f010e004c0814007815232a46da86350c6635bc26f86730dc6007400380010246391430f80310f26208a003c0a9000e36d4319801d004a19cc02d800d1ade136c31a84df006e2f942168435142601042198030808302a465486e301a1001e0548db50c660074006802500b635bc32384df09b61b8c40c8eef000e08740208dcd006100760548db50c8e18d4654803f09be136c33986e300ae206400e80071fda010480392e31b9a093a02bc0a900b6086401f84df0dc6136c654809d00ae00dc04b83d5005a320204bc0a90dc6015c01b803f0cca38c444d80db0152016c263897d1b7900de0548db50c8e00da02bc0a90002015c72290dc806f185c1eb841914c5001e05480010da6001a01acecb015100c6012800d00622f949a6861e806302a4339827900b6009423684db00624b545ac812d0082272c0814031815219cc13c82a7004a3b2c01f84db0006131c371836f006210b40a7880b0c2e34141eb8111000615bc60f80a90dc6000c02d86e10e9600dc44440318ce609e400687c1004a11b4743823f066100962378ff303f211cc85e800d006202a40568713083a00fc33986e3006a3b2c50982a70c2a02dc6da80970c620094979817506c5009605486e301b6000c05183d50bb217443a58025006e1ffc45681bf10d1028e3fb8861114a46d445a402580061d2c01b8025115900de05486e3064a216a019cd6f015100c605484731ade36d43238031023a0f62018c11d00e100360548011001a3b2c1bb847300663b72006c00d08e600cc018400d81522b6c26f84db001a11b401b80b10146272c47140b1806e01060548db50c8e01c2018c0a9002201047658030815b016c05440a5891e11ba049c05f012501e60438dc280d701ac4b5807919ba30ec2508cd680fb330403e8cc2813b26d47d580a7013a2582035c0a519c5009e013806b012a03cc05e402781b6000c5168593239a009c10540a599d6128461e40a38dca3732016c0a902c600b2049c03f011d00b6054802d01260f2404c887f01462c4c58a87ee81471b8c42d409980062222049c02d011b000c0468091114e22ec27586e510c6294458a87f8811b016c00188a5116a02343728860811b13ac5288b150fed020e02f803f08e100b6218802d11060244440408188123b6a03fc41f10d501f61d4886a80f30eb44354077876e21aa037c3b110d501b61da886a80d30e2c4354061898621f202ac3e510f9014e0a8887c809f0f8c43e404b82a621f2021c4d910f900fe26b887c804f136c02740258992146a007c3030e62036418f40018096220c01285e100b610740018001079e1244029849710d616ac13788b50dce2292000c0b11ade044402580252586003c00080271e323262013c0270b0608ec69b4001809628cc69480b100b6012c5198025258635bc088811d001e18542078003007e307c65f8fb500f216640d7804308620004473886b178616ac3fb40439a4e32746028c65184a311c13f809f02b21a5c27984e9115900fe78c8d00804f329423f8c12801f02c46b7811d1aba36d43198473001e012c519803f00b6000c013843111ce21ac25187d1071601a463d83031369009e00182fd016235bc08e8d5d1b6a18cc23986310c6a103c025803f03f2) (q (ReplayFast.packedGroup 6 0x2e004800d0216127a003c0990032002408580d5019a007407885db000e00a2004c0010036000c000899b000222bc007800d019a198400080130952477c4e0922b0012039406f827f0fc20014005843f0a821eca003c00704dd007e003837c803b001c449401b800e224200cc00712e50036003887b019a1fbc001879d1c861c640068d45001e477a000c001015a2202000c00710f6026429e843d019a00045d285e2802b19843db401386060b1c0b587190e363514392873123be45b47e7831d063e000420382830342027c92180230f2e17d2005c1ef0015004600e8d1d1a6a007c5ca40078082001c00884db11ee001c05680f7016a006c7f980131dde3dda009c00701ee00ec0088dbf016a006c7f9802d09b614cc64080131a724b0c06e82288027001c26d80ad00ca012400780a6800f006c003809500660432003c019002a02b400180bb000e012404a8013013a08646404007812a001a00cc01b01a6001c237836f00320f5c6828616803310b400880d3000e006c23880d9007611bc00a80cb01ce15bc3188021086a00640dc80250bae0b5c017402581a6001c21a8019010e012407380248033034c0038049003611bc1b780d90c6211c456d8f5901d608648df820700310086069800700362b6c237836f08e2032400c80d9002a032c0738631009202ec9718087004200961b480e0804309242eb4015802a00e4049804b00a64b3401080d307aa0ddc1b783d724063b143f64021802a024c01c803f004200f4012801b00560254237402b815a4272012c01b08e20094483802f0c320b6c84f802a80430054049804f00aa487200ac015006e008401ec09500e1008606985c4802b006c01f801505e6008403092cd00063a2c03c80fb007a034c1ea8adb06de496c08085cd01c100f6966843901f203cc92d402180a6000c2854015800624ec31a8014803718cc00ac09501b1004604a801a801f178400780d5006a009c08580e9012a0054008826f019e450421e8d990ed61d9c33087b10a7e236405f4015801e009c01a809504de19dc06a80e90216178400880d1019e17ac2f48105018e19dc7fd807710523fdc0c980a101fa3792008c30301aa186430b82a7063a1ccc3948d9b044616844d2807a801f00044414009816e21442ef820f22be00a40289283098e144400a88a68003002402185810b0e003c000866b098e0044022843b0af600841b290e70f1e1c8c16380db012a11c2010c44108763ab423a846f0e3200ec0698d45011e309c1668046802319ac29e86610b7a1ecc6f487190ee20d9416380db08b2033c240803c8003003c02185870b02002429e857b0cc2004433c82cd00021ecc3b884848003011421d804d088200fc0478c2700760004041401180421c9c3f082d10022011e23d871c8023003c00480210fc214f433085bd174a1c6416382c501b600442b387b68023198438e84f120de004406740218012003c330853d0f661c6c16380db008a1104008c0950105003e00780090a7a17b42f78661060600847e7804700221cc423d87b28087003c2f685ef00860332026c441087a033c069808300be00ec694847d1855011621e80ce801f0024330915f0bbe083c38f87191b561e3439285bd035a3ffc21d83650b0202446cd87b7098e115405280ce8013002400785ed0bde19840228585044a01347e780570f52016423d90d080b3003c2f785ed008a015c6d582c5041a1614112804d1f9e19843d4805908f6418202cc193018a01ca02bc5ef0bda003c2c28225009a3f3c18186610e661f8c18f831d22da0aa402b87b704ae01641624057832e144402b82c700b31c6423d869e80af05846f7404d8606198439386ab0e521c6c3d987e70e660b1416380c122da0c7c18e820d032e0aa42218df0808b0c0c33081491b361cbc25987270e52065c38d8733058a0c7415482570f4605842888dee801f003c0044011863e011418e400f860617b42f78661015a00846cd8fcf0b0a011c27584f108f622943d9808d001e475c06d80830021011e83090d1008b064c02340218d561ca43f387330e3a0c7c010831c80870c0c39782cf0966065c3948733008e0c7200dc01b000e015c2384001822a000201dc107000100ce08e8000806304a4000402581ae000200dc1190001005e207840b0062168200ac08d009900368a08996800300cc059803b000200cc0069007021e0424089808d012a00540568003004a060c021856f0036005c30a841d017225342664043800200cc087810900e9009601d8033011a025413780ad10f601a4012401b8066000c046856f0002401c0878109022600ec00a80ad0306005c05589f6802f01745af806a802b0e741cf80150112040a008c0e310f5001602180fe800300ec01980b30002025c0548003015a22243308005002225f400b80bb04de1f443d18c6f0fc23eac91080ee802f02b40588032802302b40ab824d262603fc1be87d116c600440c0801a80232d8c0ab8e5f0256018c5ea40058152025c00080ad002200140ab803304320904126931301fe019c3e8804316c6306400b8f1b0037397c5ea401796c6000c65a827f01360ab438a801710e2272c7aa8081018601f46658ccd07fa2e5a00bc05d2176186a008c231045e022c43880171dde01ba000c033012a02a404b80b3023e0494056837d0006) (ReplayFast.packedGroup 2 0x800301d203544414003815a0034004810b0006097c01380088007002401a808d019a000c00680050012001c01a801f006215bc036801110e2272c005819f04124a0c4cb400b81aa005a003c00722820024006800b000a44a43b484cb0216000c444874b0029)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32396 : (runProg 6 (evenMask 217) (s32396,get4 s32396 0) p32396).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h102 h107 h116 h118 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4145 u20 20) u38 38) u84 84) u102 102)
  have u67 := (R (R (R (R Z4146 u20 20) u38 38) u84 84) u102 102)
  have u5 := (R (R (R (R Z4147 u20 20) u38 38) u84 84) u102 102)
  have u69 := (R (R (R (R Z4148 u20 20) u38 38) u84 84) u102 102)
  have u26 := (R (R (R (R (R Z5077 u20 20) u38 38) u84 84) u90 90) u102 102)
  have u27 := (R (R (R (R (R Z5091 u20 20) u38 38) u84 84) u91 91) u102 102)
  have u43 := (R (R (R (R (R Z5139 u20 20) u38 38) u84 84) u102 102) u107 107)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32396 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4924,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z851 65),Z5974,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R Z7150 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2855 120)⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z5142 u20 20) u38 38) u84 84) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),Z6318,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u43 Z2210 43) u44 44) u59 59),(R (R Z7562 u44 44) u116 116),(R (R (R u43 Z2210 43) u44 44) u59 59),(R (R (R u43 Z2210 43) u44 44) u59 59)⟩,Z3254⟩,⟨⟨(R u76 Z520 76),Z5308,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u27 Z1559 27),Z6634,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2443,(R Z7778 u44 44),Z2443,Z2443⟩,Z3506⟩,⟨⟨Z696,(R (R Z5728 u38 38) u102 102),Z696,Z696⟩,⟨(R Z1761 u102 102),(R Z6861 u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2620,Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5004 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z6063 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2048,Z7262,Z2048,Z2048⟩,(R u57 Z2942 57)⟩,⟨⟨(R u7 Z343 7),(R (R Z5170 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z6390,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2310,(R Z7616 u116 116),Z2310,Z2310⟩,Z3326⟩,⟨⟨(R u76 Z588 76),Z5612,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z6694 u44 44) u116 116),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2482,Z7820,Z2482,Z2482⟩,Z3569⟩,⟨⟨(R u7 Z723 7),(R (R Z5752 u38 38) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1817 u67 67) u107 107),Z6889,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R Z2662 u116 116),Z3809⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5052,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1056,Z6138,Z1056,Z1056⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7359 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u1 Z396 1),(R (R Z5192 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6454 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2345 u125 125),(R Z7733 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3376⟩,⟨⟨Z626,Z5649,Z626,Z626⟩,⟨Z1659,(R Z6762 u116 116),Z1659,Z1659⟩,(R u57 Z2515 57),Z3644⟩,⟨⟨(R Z779 u12 12),Z5784,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1848,Z6924,Z1848,Z1848⟩,Z2740,Z3860⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5121 u20 20) u84 84),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1103,Z6206,Z1103,Z1103⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z7466 u116 116),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u26 Z457 26),Z5269,(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u93 Z1485 93),(R Z6558 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2396 u102 102),(R Z7753 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3449⟩,⟨⟨Z665,Z5689,Z665,Z665⟩,⟨(R u65 Z1704 65),(R Z6839 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2572,Z3694⟩,⟨⟨Z800,Z5839,Z800,Z800⟩,⟨(R Z1897 u5 5),(R Z7005 u44 44),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z2825,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4980 u38 38) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z864,Z6002,Z864,Z864⟩,⟨(R u71 Z2007 71),(R Z7163 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u120 Z2859 120)⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z5147 u20 20) u38 38) u84 84) u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z6338,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,(R Z7589 u28 28),Z2280,Z2280⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u76 Z576 76),Z5594,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u93 Z1581 93),(R Z6646 u116 116),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2451,(R (R Z7792 u44 44) u116 116),Z2451,Z2451⟩,Z3522⟩,⟨⟨Z702,(R (R Z5733 u38 38) u102 102),Z702,Z702⟩,⟨Z1765,(R Z6867 u116 116),Z1765,Z1765⟩,(R Z2634 u59 59),Z3776⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5008 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z940 u3 3) u20 20),Z6082,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R Z2055 u56 56),(R Z7285 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5174 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,Z6406,Z1196,Z1196⟩,⟨Z2319,(R Z7630 u116 116),Z2319,Z2319⟩,Z3337⟩,⟨⟨(R u76 Z592 76),Z5625,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1635,Z6713,Z1635,Z1635⟩,⟨Z2491,(R (R Z7828 u44 44) u116 116),Z2491,Z2491⟩,Z3575⟩,⟨⟨(R u71 Z739 71),Z5764,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,Z6893,Z1822,Z1822⟩,Z2668,Z3823⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),(R (R Z5063 u20 20) u84 84),(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u93 Z1067 93),(R Z6154 u44 44),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2117 121),(R Z7381 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z418 65),Z5243,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z6498,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨(R u62 Z2351 62),(R (R Z7739 u28 28) u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3384⟩,⟨⟨Z632,(R (R Z5656 u38 38) u102 102),Z632,Z632⟩,⟨(R u1 Z1669 1),Z6785,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R u121 Z2538 121),Z3656⟩,⟨⟨(R Z784 u12 12),Z5818,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1855,(R Z6936 u28 28),Z1855,Z1855⟩,Z2757,Z3864⟩⟩,⟨⟨⟨Z290,(R (R Z5126 u20 20) u84 84),Z290,Z290⟩,⟨Z1108,(R Z6226 u116 116),Z1108,Z1108⟩,⟨Z2175,(R Z7481 u116 116),Z2175,Z2175⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z467 76),Z5275,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6574,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u43 Z2406 43),(R (R Z7759 u28 28) u44 44),(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3458⟩,⟨⟨(R Z678 u30 30),Z5700,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1732,(R Z6843 u28 28),Z1732,Z1732⟩,(R Z2581 u58 58),Z3710⟩,⟨⟨Z804,Z5849,Z804,Z804⟩,⟨(R (R Z1919 u69 69) u102 102),Z7054,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,Z2839,(R (R Z4904 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4987,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z6022 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2016 71),(R Z7217 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2866⟩,⟨⟨(R u7 Z335 7),(R (R Z5152 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z6362 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2284 76),(R (R Z7593 u28 28) u44 44),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3317⟩,⟨⟨(R u76 Z580 76),(R (R Z5601 u38 38) u102 102),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1589,(R Z6666 u116 116),Z1589,Z1589⟩,⟨Z2458,(R Z7808 u44 44),Z2458,Z2458⟩,Z3546⟩,⟨⟨(R u7 Z707 7),(R (R Z5738 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u3 3),(R Z6878 u44 44),(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2652,Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5017,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6098,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u120 Z2073 120),(R Z7297 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5179 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z6418,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2326,Z7668,Z2326,Z2326⟩,Z3352⟩,⟨⟨(R u76 Z596 76),Z5632,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1643,Z6732,Z1643,Z1643⟩,⟨(R Z2501 u128 128),Z7834,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3615⟩,⟨⟨(R u71 Z746 71),Z5769,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1830,(R Z6897 u44 44),Z1830,Z1830⟩,(R (R Z2689 u20 20) u56 56),Z3833⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),(R (R Z5068 u20 20) u84 84),(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨Z1079,Z6166,Z1079,Z1079⟩,⟨(R Z2131 u107 107),Z7418,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5258 u38 38) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z6522,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59)⟩,⟨(R u62 Z2364 62),(R (R Z7744 u28 28) u44 44),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3390⟩,⟨⟨(R u93 Z641 93),(R (R Z5661 u38 38) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u65 Z1689 65),Z6793,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2548 121),Z3665⟩,⟨⟨(R u76 Z790 76),Z5824,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1865 u116 116),(R Z6961 u28 28),(R Z1865 u116 116),(R Z1865 u116 116)⟩,(R (R Z2766 u118 118) u125 125),Z3874⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5132 u20 20) u84 84),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R Z1124 u118 118),Z6266,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2185,(R Z7526 u28 28),Z2185,Z2185⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z479 76),Z5290,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6602,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u43 Z2413 43),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3472⟩,⟨⟨Z683,(R (R Z5710 u38 38) u102 102),Z683,Z683⟩,⟨Z1741,Z6848,Z1741,Z1741⟩,Z2596,Z3718⟩,⟨⟨(R u1 Z817 1),Z5858,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1923 u69 69),(R Z7064 u44 44),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R Z2846 u56 56),(R (R Z4911 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4996,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z912 u84 84) u90 90),Z6046,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z7249 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z339 7),(R (R Z5165 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z6378,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2288 76),(R Z7601 u44 44),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3321⟩,⟨⟨(R u76 Z584 76),(R (R Z5606 u38 38) u102 102),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1606,Z6678,Z1606,Z1606⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z7813 u44 44) u116 116),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3563⟩,⟨⟨(R u7 Z716 7),(R (R Z5745 u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1813 u67 67) u107 107),Z6885,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,Z2658,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5042,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u5 5),Z6115,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z2078 u102 102),(R Z7322 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u121 Z2962 121)⟩,⟨⟨Z386,(R (R Z5185 u20 20) u84 84),Z386,Z386⟩,⟨(R u120 Z1223 120),(R Z6435 u44 44),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2336,(R (R Z7693 u28 28) u44 44),Z2336,Z2336⟩,Z3359⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z5642,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R Z1655 u128 128),Z6750,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2506 u128 128),(R (R Z7851 u44 44) u116 116),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3620⟩,⟨⟨Z754,Z5775,Z754,Z754⟩,⟨(R Z1842 u44 44),Z6910,(R Z1842 u44 44),(R Z1842 u44 44)⟩,Z2725,Z3841⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5115 u20 20) u84 84),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1092,Z6186,Z1092,Z1092⟩,⟨Z2154,(R (R Z7449 u28 28) u44 44),Z2154,Z2154⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨Z436,(R (R Z5263 u38 38) u102 102),Z436,Z436⟩,⟨(R u93 Z1476 93),(R Z6543 u28 28),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u126 Z2384 126),(R Z7749 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3441⟩,⟨⟨Z653,Z5668,Z653,Z653⟩,⟨(R u65 Z1698 65),Z6811,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2560,Z3689⟩,⟨⟨(R u76 Z796 76),Z5831,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1870 u116 116),(R (R Z6997 u28 28) u44 44),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R Z2771 u125 125),Z3878⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5137 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1128 u118 118),Z6294,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u43 Z2200 43),(R Z7535 u44 44),(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3231⟩,⟨⟨Z493,Z5297,Z493,Z493⟩,⟨(R u126 Z1542 126),(R Z6615 u44 44),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2431,Z7769,Z2431,Z2431⟩,Z3495⟩,⟨⟨Z689,(R (R Z5715 u38 38) u102 102),Z689,Z689⟩,⟨Z1754,Z6856,Z1754,Z1754⟩,(R (R Z2612 u116 116) u118 118),Z3737⟩,⟨⟨(R u65 Z843 65),(R Z5915 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1986 7),Z7075,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2850 u56 56),(R (R Z4916 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4926 u38 38) u102 102),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R Z5990 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z7153,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 Z2856 120)⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5143 u20 20) u38 38) u84 84) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),Z6322,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u43 Z2212 43) u44 44) u59 59),(R Z7568 u28 28),(R (R (R u43 Z2212 43) u44 44) u59 59),(R (R (R u43 Z2212 43) u44 44) u59 59)⟩,Z3255⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z5309,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R u27 Z1560 27),(R Z6638 u44 44),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2448 u107 107),(R Z7780 u116 116),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3517⟩,⟨⟨Z699,(R (R Z5730 u38 38) u102 102),Z699,Z699⟩,⟨Z1762,Z6863,Z1762,Z1762⟩,Z2623,Z3762⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5005 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z6066,Z917,Z917⟩,⟨(R Z2052 u38 38),Z7273,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u7 Z344 7),(R (R Z5171 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R Z6394 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2313,(R Z7625 u116 116),Z2313,Z2313⟩,Z3328⟩,⟨⟨(R u76 Z589 76),Z5613,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6699 u44 44),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2485,(R Z7823 u44 44),Z2485,Z2485⟩,Z3570⟩,⟨⟨(R u7 Z725 7),Z5761,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z6890,Z1818,Z1818⟩,(R Z2663 u116 116),Z3818⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5053,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1058 93),Z6142,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R (R Z7360 u28 28) u116 116),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z398 1),(R (R Z5236 u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6462,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2346 u125 125),(R Z7734 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3378⟩,⟨⟨(R u93 Z628 93),Z5652,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1663 1),Z6764,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2516 57),Z3645⟩,⟨⟨(R Z780 u12 12),Z5785,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1849,Z6925,Z1849,Z1849⟩,Z2741,Z3861⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),(R (R Z5122 u20 20) u84 84),(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨Z1104,Z6214,Z1104,Z1104⟩,⟨Z2164,Z7469,Z2164,Z2164⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u26 Z459 26),Z5270,(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u93 Z1487 93),(R (R Z6562 u28 28) u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2401,(R Z7754 u28 28),Z2401,Z2401⟩,Z3452⟩,⟨⟨(R Z675 u30 30),Z5691,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1706,(R Z6840 u28 28),Z1706,Z1706⟩,Z2573,Z3696⟩,⟨⟨(R u76 Z801 76),Z5841,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1908,(R Z7014 u116 116),Z1908,Z1908⟩,Z2836,Z3883⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4981,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u26 Z873 26),(R Z6014 u44 44),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u71 Z2010 71),(R Z7167 u44 44),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u120 Z2860 120)⟩,⟨⟨(R u71 Z332 71),(R (R Z5149 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z6342 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2281 76),(R Z7590 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u76 Z577 76),Z5596,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u93 Z1582 93),Z6650,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2452 u107 107),Z7798,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3531⟩,⟨⟨Z703,(R (R Z5734 u38 38) u102 102),Z703,Z703⟩,⟨(R u43 Z1773 43),(R Z6874 u44 44),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R Z2635 u59 59),Z3778⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5010 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z6086 u44 44),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z2061,(R (R Z7288 u44 44) u116 116),Z2061,Z2061⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z5176 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),(R Z6410 u28 28),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2320,Z7631,Z2320,Z2320⟩,Z3339⟩,⟨⟨(R u76 Z593 76),Z5626,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1637,Z6715,Z1637,Z1637⟩,⟨Z2493,(R Z7829 u44 44),Z2493,Z2493⟩,Z3579⟩,⟨⟨(R u71 Z740 71),Z5766,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1824,Z6894,Z1824,Z1824⟩,Z2669,Z3824⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5065 u20 20) u84 84),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R Z1072 u69 69),(R Z6155 u44 44),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u121 Z2119 121),(R Z7401 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R Z3069 u91 91) u107 107)⟩,⟨⟨(R u65 Z421 65),(R (R Z5247 u38 38) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6502,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u62 Z2354 62),(R Z7741 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3385⟩,⟨⟨(R u93 Z635 93),(R (R Z5657 u38 38) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1672 1),Z6786,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2541 121),Z3658⟩,⟨⟨(R u76 Z785 76),Z5819,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1857,Z6938,Z1857,Z1857⟩,Z2758,Z3866⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R (R Z5127 u20 20) u38 38) u84 84) u102 102),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1110,Z6238,Z1110,Z1110⟩,⟨Z2177,(R Z7491 u28 28),Z2177,Z2177⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z470 76),Z5285,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z6586 u44 44),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u43 Z2407 43),(R Z7760 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3469⟩,⟨⟨Z679,Z5703,Z679,Z679⟩,⟨(R Z1734 u38 38),(R (R Z6844 u28 28) u44 44),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R Z2582 u58 58),Z3713⟩,⟨⟨Z808,Z5852,Z808,Z808⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z7058 u28 28),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,Z2840,(R (R Z4908 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4989,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,Z6030,Z897,Z897⟩,⟨(R u71 Z2018 71),(R Z7223 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2877⟩,⟨⟨(R u7 Z336 7),(R (R Z5153 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z6366,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2285,(R Z7594 u28 28),Z2285,Z2285⟩,Z3318⟩,⟨⟨(R u76 Z581 76),(R (R Z5602 u38 38) u102 102),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1594 93),Z6670,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2463,Z7809,Z2463,Z2463⟩,Z3547⟩,⟨⟨(R u7 Z710 7),(R (R Z5739 u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1794,(R (R Z6879 u44 44) u116 116),Z1794,Z1794⟩,Z2655,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5034,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z969 u67 67) u91 91),Z6106,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z2074,Z7299,Z2074,Z2074⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z5181 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1212 120),Z6422,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2330,(R Z7671 u116 116),Z2330,Z2330⟩,Z3353⟩,⟨⟨(R u76 Z597 76),Z5634,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1646,Z6733,Z1646,Z1646⟩,⟨(R Z2503 u128 128),(R (R Z7844 u44 44) u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3616⟩,⟨⟨(R u71 Z748 71),Z5770,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z6898,Z1831,Z1831⟩,(R (R Z2691 u20 20) u56 56),Z3835⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5069 u20 20) u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1082,Z6174,Z1082,Z1082⟩,⟨Z2136,(R Z7434 u28 28),Z2136,Z2136⟩,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z428 65),(R (R Z5260 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),(R Z6534 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u62 Z2367 62),(R Z7745 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3412⟩,⟨⟨(R u93 Z644 93),(R (R Z5662 u38 38) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1692 65),Z6798,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2550 121),Z3666⟩,⟨⟨(R u76 Z791 76),Z5826,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1867 u116 116),(R Z6967 u44 44),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R (R Z2767 u118 118) u125 125),Z3875⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5133 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1125 u118 118),(R Z6279 u44 44),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2186,(R (R Z7527 u28 28) u44 44),Z2186,Z2186⟩,(R u126 Z3209 126)⟩,⟨⟨(R u76 Z481 76),Z5291,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6606,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u43 Z2418 43),(R (R Z7765 u28 28) u44 44),(R u43 Z2418 43),(R u43 Z2418 43)⟩,Z3475⟩,⟨⟨Z684,(R (R Z5711 u38 38) u102 102),Z684,Z684⟩,⟨Z1746,Z6849,Z1746,Z1746⟩,(R (R Z2607 u116 116) u118 118),Z3722⟩,⟨⟨(R u1 Z823 1),Z5859,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z7068,Z1977,Z1977⟩,(R Z2847 u56 56),(R (R Z4913 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4998,Z35,Z35⟩,⟨(R Z913 u84 84),Z6050,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2023 71),(R Z7254 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z340 7),(R (R Z5166 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z6382,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2289 u107 107),Z7613,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3322⟩,⟨⟨(R u76 Z585 76),Z5609,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1614,(R Z6682 u116 116),Z1614,Z1614⟩,⟨(R Z2478 u64 64),(R Z7814 u44 44),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3564⟩,⟨⟨(R u7 Z719 7),(R (R Z5746 u38 38) u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1814 u67 67),Z6886,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2659,Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5043,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1049 u5 5) u29 29),(R Z6130 u28 28),(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨Z2083,(R Z7355 u28 28),Z2083,Z2083⟩,(R u121 Z2963 121)⟩,⟨⟨Z387,(R (R Z5186 u20 20) u84 84),Z387,Z387⟩,⟨(R u120 Z1224 120),Z6438,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2339,(R Z7694 u28 28),Z2339,Z2339⟩,Z3372⟩,⟨⟨(R Z621 u5 5),Z5643,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1656 u128 128),Z6757,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2507,(R Z7852 u116 116),Z2507,Z2507⟩,Z3633⟩,⟨⟨Z758,Z5777,Z758,Z758⟩,⟨(R Z1843 u44 44),(R Z6913 u44 44),(R Z1843 u44 44),(R Z1843 u44 44)⟩,Z2731,Z3854⟩⟩,⟨⟨⟨Z247,(R (R (R (R Z5116 u20 20) u38 38) u84 84) u102 102),Z247,Z247⟩,⟨Z1095,Z6190,Z1095,Z1095⟩,⟨(R (R Z2157 u44 44) u58 58),(R Z7450 u28 28),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z440,(R (R Z5264 u38 38) u102 102),Z440,Z440⟩,⟨(R u93 Z1479 93),(R Z6546 u28 28),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R u126 Z2386 126),(R (R Z7750 u28 28) u44 44),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3443⟩,⟨⟨Z654,Z5670,Z654,Z654⟩,⟨(R u65 Z1700 65),Z6813,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2563,Z3690⟩,⟨⟨(R u76 Z797 76),Z5833,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1871,(R Z6998 u28 28),Z1871,Z1871⟩,(R u62 Z2777 62),Z3879⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R (R (R Z5138 u20 20) u38 38) u84 84) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z6298,Z1129,Z1129⟩,⟨(R u43 Z2202 43),Z7539,(R u43 Z2202 43),(R u43 Z2202 43)⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u43 Z506 43),Z5299,(R u43 Z506 43),(R u43 Z506 43)⟩,⟨(R u126 Z1546 126),Z6618,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2435,(R Z7772 u44 44),Z2435,Z2435⟩,Z3498⟩,⟨⟨Z692,(R (R Z5716 u38 38) u102 102),Z692,Z692⟩,⟨Z1758,Z6858,Z1758,Z1758⟩,Z2613,Z3739⟩,⟨⟨(R u65 Z845 65),(R Z5939 u44 44),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1987 7),(R Z7078 u44 44),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2852 120),(R (R Z4917 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4933,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5991 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),(R Z7154 u44 44),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 Z2857 120)⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5144 u20 20) u38 38) u84 84) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z6330,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R u43 Z2215 43) u59 59),(R Z7578 u28 28),(R (R u43 Z2215 43) u59 59),(R (R u43 Z2215 43) u59 59)⟩,Z3256⟩,⟨⟨(R u76 Z573 76),(R (R Z5587 u38 38) u102 102),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1562,(R Z6639 u44 44),Z1562,Z1562⟩,⟨(R Z2449 u107 107),(R Z7789 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3519⟩,⟨⟨Z700,(R (R Z5731 u38 38) u102 102),Z700,Z700⟩,⟨(R Z1763 u102 102),Z6864,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2626,Z3763⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5006 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z932 27),Z6070,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z7274 u44 44),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z5172 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,Z6398,Z1177,Z1177⟩,⟨Z2316,(R Z7627 u44 44),Z2316,Z2316⟩,Z3331⟩,⟨⟨(R u76 Z590 76),Z5615,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1633,(R Z6702 u116 116),Z1633,Z1633⟩,⟨Z2487,(R Z7825 u116 116),Z2487,Z2487⟩,Z3572⟩,⟨⟨(R u71 Z733 71),Z5762,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R Z6891 u28 28),Z1819,Z1819⟩,(R Z2664 u116 116),Z3820⟩⟩,⟨⟨⟨Z87,(R (R Z5060 u20 20) u84 84),Z87,Z87⟩,⟨(R u93 Z1060 93),Z6146,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 (R u43 Z2099 43) 57),Z7378,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u1 Z402 1),Z5237,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z6479 u44 44),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2347 u125 125),(R (R Z7737 u28 28) u44 44),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3380⟩,⟨⟨Z629,(R (R Z5653 u38 38) u102 102),Z629,Z629⟩,⟨(R u1 Z1666 1),(R Z6769 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2518 57),Z3649⟩,⟨⟨Z782,Z5788,Z782,Z782⟩,⟨Z1851,(R Z6928 u44 44),Z1851,Z1851⟩,Z2744,Z3862⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z5123 u20 20) u84 84),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1105,(R Z6218 u44 44),Z1105,Z1105⟩,⟨Z2171,(R Z7470 u44 44),Z2171,Z2171⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u26 Z460 26),Z5271,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u93 Z1490 93),(R Z6566 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u43 Z2402 43),(R (R Z7755 u28 28) u44 44),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3454⟩,⟨⟨(R Z676 u30 30),Z5694,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1712,(R Z6841 u28 28),Z1712,Z1712⟩,Z2576,Z3707⟩,⟨⟨(R u76 Z802 76),Z5842,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1911,Z7017,Z1911,Z1911⟩,Z2837,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4985,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z881 26),(R Z6015 u44 44),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u71 Z2012 71),Z7195,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2862⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5150 u20 20) u84 84),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1148 7),Z6350,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2282,(R Z7591 u28 28),Z2282,Z2282⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u76 Z578 76),(R (R Z5598 u38 38) u102 102),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u93 Z1583 93),(R Z6658 u44 44),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2453 u107 107),(R Z7799 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3534⟩,⟨⟨Z704,(R (R Z5736 u38 38) u102 102),Z704,Z704⟩,⟨(R u43 Z1779 43),Z6875,(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R Z2637 u59 59),Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5011 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z6090,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u120 Z2062 120),(R Z7289 u44 44),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z365 71),(R (R Z5177 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z6411 u28 28),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2323,(R Z7649 u28 28),Z2323,Z2323⟩,Z3341⟩,⟨⟨(R u76 Z594 76),Z5627,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1638,Z6716,Z1638,Z1638⟩,⟨Z2495,(R Z7830 u116 116),Z2495,Z2495⟩,Z3613⟩,⟨⟨(R u71 Z742 71),Z5767,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,Z6895,Z1825,Z1825⟩,Z2674,Z3825⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R (R Z5066 u20 20) u84 84),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨Z1076,Z6158,Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z7413 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3071⟩,⟨⟨(R u65 Z422 65),Z5253,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u27 Z1358 27),Z6506,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u62 Z2358 62),(R Z7742 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3386⟩,⟨⟨(R u93 Z637 93),(R (R Z5658 u38 38) u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u1 Z1674 1),Z6788,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u121 Z2542 121),Z3661⟩,⟨⟨Z787,Z5821,Z787,Z787⟩,⟨Z1859,Z6939,Z1859,Z1859⟩,Z2761,Z3868⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z5128 u20 20) u84 84),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1113,(R Z6254 u28 28),Z1113,Z1113⟩,⟨Z2180,(R Z7497 u44 44),Z2180,Z2180⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z473,Z5286,Z473,Z473⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6587 u44 44),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u43 Z2408 43),(R (R Z7761 u28 28) u116 116),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3470⟩,⟨⟨Z680,Z5707,Z680,Z680⟩,⟨(R Z1735 u38 38),(R Z6845 u28 28),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R Z2585 u58 58),Z3715⟩,⟨⟨Z811,Z5855,Z811,Z811⟩,⟨(R (R Z1921 u69 69) u102 102),Z7060,(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,Z2842,(R (R Z4909 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4990,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z6038,Z909,Z909⟩,⟨(R u71 Z2019 71),(R Z7234 u44 44),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 Z2914 120)⟩,⟨⟨(R u7 Z337 7),(R (R Z5155 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z6370,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2286 76),(R (R Z7595 u28 28) u116 116),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3319⟩,⟨⟨(R u76 Z582 76),(R (R Z5603 u38 38) u102 102),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u93 Z1595 93),(R Z6674 u44 44),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2469,(R Z7810 u116 116),Z2469,Z2469⟩,Z3550⟩,⟨⟨(R u7 Z713 7),(R (R Z5741 u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1797,(R Z6881 u116 116),Z1797,Z1797⟩,Z2656,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5036,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z6110,Z1023,Z1023⟩,⟨(R u120 Z2075 120),Z7300,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z5182 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1217 120),Z6426,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2332,(R Z7689 u28 28),Z2332,Z2332⟩,Z3355⟩,⟨⟨(R u76 Z598 76),Z5636,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1649,Z6741,Z1649,Z1649⟩,⟨(R Z2504 u128 128),(R Z7846 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3618⟩,⟨⟨(R u71 Z749 71),Z5772,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1834,(R Z6899 u116 116),Z1834,Z1834⟩,(R (R Z2692 u20 20) u56 56),Z3837⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5071 u20 20) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1088,Z6178,Z1088,Z1088⟩,⟨Z2141,Z7437,Z2141,Z2141⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),(R (R Z5261 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z6538 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u126 Z2377 126),(R (R Z7746 u28 28) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3415⟩,⟨⟨(R Z647 u69 69),Z5665,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1694 65),Z6799,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2551 121),Z3668⟩,⟨⟨Z794,Z5827,Z794,Z794⟩,⟨(R Z1868 u116 116),(R Z6993 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R Z2769 u118 118) u125 125),Z3876⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5134 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1126 u118 118),Z6282,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2187,(R Z7528 u28 28),Z2187,Z2187⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z484,Z5294,Z484,Z484⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6610,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2429,(R (R Z7766 u28 28) u116 116),Z2429,Z2429⟩,Z3488⟩,⟨⟨Z685,(R (R Z5712 u38 38) u102 102),Z685,Z685⟩,⟨Z1752,Z6851,Z1752,Z1752⟩,(R (R Z2608 u116 116) u118 118),Z3733⟩,⟨⟨(R u1 Z827 1),Z5862,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1981 7),(R Z7072 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2848 u56 56),(R (R Z4914 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5000,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z6054,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2030,(R (R Z7255 u28 28) u116 116),Z2030,Z2030⟩,(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨⟨(R u7 Z341 7),(R (R Z5167 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R Z6386 u44 44),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,(R Z7614 u44 44),Z2295,Z2295⟩,Z3323⟩,⟨⟨(R u76 Z586 76),Z5610,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6690 u44 44),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z7815 u116 116),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3566⟩,⟨⟨(R u7 Z720 7),(R (R Z5748 u38 38) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6887,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R Z2660 u116 116),Z3805⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5046,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1051 93),(R Z6131 u28 28),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7357 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u1 Z389 1),(R (R Z5188 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1228 120),(R Z6442 u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2342 u125 125),(R (R Z7695 u28 28) u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3373⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z5645,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨(R Z1657 u128 128),Z6759,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u57 Z2509 57),Z3635⟩,⟨⟨Z768,Z5778,Z768,Z768⟩,⟨Z1845,Z6918,Z1845,Z1845⟩,Z2732,Z3858⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5117 u20 20) u84 84),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1098 u30 30),(R Z6194 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z7451 u28 28) u116 116),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u26 Z446 26),(R (R Z5266 u38 38) u102 102),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u93 Z1481 93),(R Z6550 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u126 Z2390 126),(R Z7751 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3445⟩,⟨⟨Z657,Z5683,Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z6816 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2567,Z3691⟩,⟨⟨Z798,Z5834,Z798,Z798⟩,⟨(R (R Z1893 u5 5) u38 38),(R (R Z6999 u28 28) u116 116),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u62 Z2781 62),Z3880⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R (R Z5140 u20 20) u38 38) u84 84) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z6310 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2204 43),(R Z7544 u116 116),(R u43 Z2204 43),(R u43 Z2204 43)⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u43 (R u27 Z509 27) 43),Z5301,(R u43 (R u27 Z509 27) 43),(R u43 (R u27 Z509 27) 43)⟩,⟨Z1553,(R Z6622 u116 116),Z1553,Z1553⟩,⟨Z2437,(R Z7774 u116 116),Z2437,Z2437⟩,Z3501⟩,⟨⟨Z693,(R (R Z5725 u38 38) u102 102),Z693,Z693⟩,⟨(R Z1759 u102 102),(R Z6859 u44 44),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2616,Z3756⟩,⟨⟨(R u65 Z847 65),Z5962,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R Z7097 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 Z2853 120),(R (R Z4919 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4979,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,Z5998,Z859,Z859⟩,⟨(R u7 Z1997 7),(R Z7156 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u120 Z2858 120)⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5146 u20 20) u38 38) u84 84) u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),(R Z6334 u44 44),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2279,(R Z7588 u28 28),Z2279,Z2279⟩,Z3257⟩,⟨⟨(R u76 Z575 76),Z5588,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1563,Z6642,Z1563,Z1563⟩,⟨(R Z2450 u107 107),(R Z7791 u44 44),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3521⟩,⟨⟨Z701,(R (R Z5732 u38 38) u102 102),Z701,Z701⟩,⟨(R Z1764 u102 102),(R Z6865 u44 44),(R Z1764 u102 102),(R Z1764 u102 102)⟩,Z2632,Z3775⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5007 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u27 Z935 27),Z6078,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z7276 u116 116),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z362 71),(R (R Z5173 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z6402,Z1182,Z1182⟩,⟨Z2318,(R (R Z7628 u44 44) u116 116),Z2318,Z2318⟩,Z3333⟩,⟨⟨(R u76 Z591 76),Z5616,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1634,(R Z6710 u116 116),Z1634,Z1634⟩,⟨Z2489,(R Z7827 u44 44),Z2489,Z2489⟩,Z3574⟩,⟨⟨(R u71 Z736 71),Z5763,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1821,Z6892,Z1821,Z1821⟩,Z2665,Z3821⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5062 u20 20) u38 38) u84 84) u102 102),Z141,Z141⟩,⟨(R u93 Z1064 93),Z6150,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2115 121),(R Z7379 u44 44),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u65 Z415 65),Z5239,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6494 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2348,(R Z7738 u28 28),Z2348,Z2348⟩,Z3382⟩,⟨⟨(R u93 Z631 93),(R (R Z5655 u38 38) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1668 1),Z6772,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u121 Z2535 121),Z3651⟩,⟨⟨(R Z783 u12 12),Z5817,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1853,Z6932,Z1853,Z1853⟩,Z2745,Z3863⟩⟩,⟨⟨⟨Z287,(R (R Z5125 u20 20) u84 84),Z287,Z287⟩,⟨Z1107,Z6222,Z1107,Z1107⟩,⟨Z2173,(R Z7472 u116 116),Z2173,Z2173⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z462 u12 12),Z5273,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6570,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2404,(R (R Z7757 u28 28) u116 116),Z2404,Z2404⟩,Z3456⟩,⟨⟨(R Z677 u30 30),Z5696,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1726,(R Z6842 u28 28),Z1726,Z1726⟩,Z2579,Z3708⟩,⟨⟨(R u76 Z803 76),Z5848,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1914,(R Z7031 u44 44),Z1914,Z1914⟩,Z2838,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4986,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z882 26),Z6018,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u71 Z2013 71),(R Z7211 u44 44),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2865⟩,⟨⟨Z334,(R (R Z5151 u20 20) u84 84),Z334,Z334⟩,⟨(R u7 Z1149 7),Z6354,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2283 76),(R Z7592 u28 28),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u76 Z579 76),(R (R Z5600 u38 38) u102 102),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1588,(R Z6659 u44 44),Z1588,Z1588⟩,⟨Z2454,(R Z7801 u116 116),Z2454,Z2454⟩,Z3545⟩,⟨⟨Z705,(R (R Z5737 u38 38) u102 102),Z705,Z705⟩,⟨(R u43 Z1782 43),(R Z6876 u116 116),(R u43 Z1782 43),(R u43 Z1782 43)⟩,Z2651,Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5015,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z6094 u116 116),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u120 Z2064 120),Z7293,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5178 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u56 56),Z6414,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2325,(R (R Z7650 u28 28) u116 116),Z2325,Z2325⟩,Z3351⟩,⟨⟨(R u76 Z595 76),Z5628,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1640,Z6724,Z1640,Z1640⟩,⟨Z2498,Z7831,Z2498,Z2498⟩,Z3614⟩,⟨⟨(R u71 Z745 71),Z5768,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1828,Z6896,Z1828,Z1828⟩,Z2680,Z3830⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5067 u20 20) u84 84),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1077,(R Z6162 u116 116),Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z7416,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R (R Z3092 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z424 65),Z5254,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R Z6518 u44 44),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩,⟨(R u62 Z2360 62),(R Z7743 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3388⟩,⟨⟨Z638,(R (R Z5659 u38 38) u102 102),Z638,Z638⟩,⟨(R u1 Z1677 1),(R Z6791 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u121 Z2544 121),Z3663⟩,⟨⟨Z788,Z5822,Z788,Z788⟩,⟨Z1862,(R Z6942 u44 44),Z1862,Z1862⟩,Z2764,Z3873⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z5130 u20 20) u84 84),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1114,Z6262,Z1114,Z1114⟩,⟨Z2183,(R Z7523 u28 28),Z2183,Z2183⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z477 76),Z5288,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6590,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2411,(R (R Z7763 u28 28) u44 44),Z2411,Z2411⟩,Z3471⟩,⟨⟨Z682,(R (R Z5709 u38 38) u102 102),Z682,Z682⟩,⟨Z1740,(R (R Z6846 u28 28) u116 116),Z1740,Z1740⟩,(R Z2586 u58 58),Z3716⟩,⟨⟨(R u1 Z814 1),Z5856,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1922 u69 69) u102 102),Z7061,(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,Z2843,(R (R (R (R Z4910 u20 20) u38 38) u84 84) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4991 u38 38) u102 102),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z6042,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z7244 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z338 7),(R (R Z5156 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z6374,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2287 76),(R Z7596 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3320⟩,⟨⟨(R u76 Z583 76),(R (R Z5604 u38 38) u102 102),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1604 u91 91),(R Z6675 u44 44),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z7812 u44 44),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3551⟩,⟨⟨(R u7 Z714 7),(R (R Z5742 u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1803,Z6884,Z1803,Z1803⟩,Z2657,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5040,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1044 u5 5) u29 29),Z6114,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R u120 Z2076 120),(R Z7303 u44 44),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z5183 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1222,(R Z6434 u44 44),Z1222,Z1222⟩,⟨Z2334,(R Z7692 u28 28),Z2334,Z2334⟩,Z3357⟩,⟨⟨Z599,Z5639,Z599,Z599⟩,⟨(R Z1654 u128 128),(R Z6744 u44 44),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2505 u128 128),(R (R Z7849 u44 44) u116 116),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3619⟩,⟨⟨(R u71 Z751 71),Z5774,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1837,Z6900,Z1837,Z1837⟩,Z2719,Z3840⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5072 u20 20) u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1089,Z6182,Z1089,Z1089⟩,⟨Z2145,(R Z7445 u28 28),Z2145,Z2145⟩,Z3107⟩,⟨⟨(R u65 Z431 65),(R (R Z5262 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1475 93),(R Z6542 u28 28),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u126 Z2380 126),(R Z7748 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3417⟩,⟨⟨Z652,Z5666,Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z6808 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2556,Z3670⟩,⟨⟨(R u76 Z795 76),Z5828,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1869 u116 116),(R Z6996 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R (R Z2770 u118 118) u125 125),Z3877⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5136 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),(R Z6286 u116 116),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2188,(R (R Z7529 u28 28) u116 116),Z2188,Z2188⟩,Z3211⟩,⟨⟨(R Z491 u90 90),Z5296,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1541 126),(R Z6614 u44 44),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2430,(R (R Z7768 u28 28) u116 116),Z2430,Z2430⟩,Z3489⟩,⟨⟨Z687,(R (R Z5713 u38 38) u102 102),Z687,Z687⟩,⟨Z1753,(R Z6854 u116 116),Z1753,Z1753⟩,(R Z2611 u118 118),Z3735⟩,⟨⟨(R u65 Z840 65),Z5871,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1984 7),Z7074,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2849 u56 56),(R (R Z4915 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5002 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u90 90),(R Z6062 u28 28),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2035,(R Z7261 u44 44),Z2035,Z2035⟩,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z5168 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R Z6387 u44 44),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2304,Z7615,Z2304,Z2304⟩,Z3325⟩,⟨⟨(R u76 Z587 76),Z5611,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6691 u44 44),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2481,Z7818,Z2481,Z2481⟩,Z3568⟩,⟨⟨(R u7 Z722 7),(R (R Z5749 u38 38) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6888,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R Z2661 u116 116),Z3806⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5050,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1054 93),Z6134,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2089 57),(R (R Z7358 u28 28) u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5189 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1229 u84 84),Z6446,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2344 u125 125),(R Z7714 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3375⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z5648,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨(R Z1658 u128 128),(R Z6760 u44 44),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u57 Z2512 57),Z3642⟩,⟨⟨Z774,Z5782,Z774,Z774⟩,⟨Z1846,(R Z6922 u28 28),Z1846,Z1846⟩,Z2735,Z3859⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5120 u20 20) u84 84),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R Z1101 u30 30),Z6202,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2161 u58 58),Z7461,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u26 Z450 26),(R (R Z5267 u38 38) u102 102),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u93 Z1484 93),(R (R Z6554 u28 28) u44 44),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2393 126),(R (R Z7752 u28 28) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3446⟩,⟨⟨Z663,Z5685,Z663,Z663⟩,⟨(R u65 Z1703 65),Z6822,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2570,Z3692⟩,⟨⟨Z799,Z5837,Z799,Z799⟩,⟨(R (R Z1894 u5 5) u38 38),Z7002,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,(R u62 Z2790 62),Z3881⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R (R (R Z5141 u20 20) u38 38) u84 84) u102 102),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z1135 7),(R Z6311 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2207 43),(R Z7550 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z5302,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,⟨(R u27 Z1558 27),Z6626,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2441,Z7777,Z2441,Z2441⟩,Z3505⟩,⟨⟨Z695,(R (R Z5726 u38 38) u102 102),Z695,Z695⟩,⟨(R Z1760 u102 102),Z6860,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2619,Z3759⟩,⟨⟨(R u65 Z849 65),Z5970,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R (R Z7135 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2854 120),(R (R Z4920 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32396 ok32396)
