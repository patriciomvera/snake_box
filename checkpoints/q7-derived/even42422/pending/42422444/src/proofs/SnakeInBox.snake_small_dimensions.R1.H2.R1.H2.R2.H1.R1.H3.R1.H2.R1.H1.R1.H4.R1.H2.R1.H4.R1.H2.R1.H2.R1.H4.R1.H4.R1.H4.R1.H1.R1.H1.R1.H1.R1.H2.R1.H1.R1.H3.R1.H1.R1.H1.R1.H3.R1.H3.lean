import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s28671 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 139647305891898) (lf 90117) (lf 90117)) (node (lf 30239321546787) (lf 9371972910223507357750) (lf 30239321546787) (lf 30239321546787)) (node (lf 6376005711) (lf 1044917583901540360) (lf 6376005711) (lf 6376005711)) (node (lf 3227913) (lf 909834889216999492) (lf 3227913) (lf 3227913))) (node (node (lf 1155211) (lf 864785690750451736) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 126458467762266) (lf 4228259887) (lf 4228259887)) (node (lf 1810525) (lf 999913472794427400) (lf 1810525) (lf 1810525)) (lf 3506491)) (node (node (lf 10403111059) (lf 819749693805658152) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 101165002874900) (lf 12684992669) (lf 12684992669)) (node (lf 56631493189671) (lf 101165002440724) (lf 56631493189671) (lf 56631493189671)) (lf 3482023)) (node (node (lf 10537312397) (lf 8486484153190006341676) (lf 10537312397) (lf 10537312397)) (node (lf 56629748359235) (lf 1130531061228175402) (lf 56629748359235) (lf 56629748359235)) (node (lf 1859795) (lf 792723699068698660) (lf 1859795) (lf 1859795)) (lf 327691))) (node (node (node (lf 1597573) (lf 112159515033676) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 14630469690) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535523156041) (lf 1044925280483049480) (lf 44535523156041) (lf 44535523156041)) (node (lf 3162391) (lf 8191264200311683235902) (lf 3162391) (lf 3162391))) (node (node (lf 7526974222789667537028) (lf 475160) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681310224) (lf 16845283336) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 69825498701855) (lf 8191020978444014092300) (lf 69825498701855) (lf 69825498701855)) (lf 3211591)) (node (node (lf 83418980840616371454885892) (lf 1026920777309929512) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 139650863194294) (lf 1130517865746268182) (lf 139650863194294) (lf 139650863194294)) (node (lf 57731273498665) (lf 828753600967917590) (lf 57731273498665) (lf 57731273498665)) (lf 3408255)) (node (node (lf 1564831) (lf 475188) (lf 1564831) (lf 1564831)) (node (lf 57729259970569) (lf 138003608961118) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007723) (lf 7674638259462424887334) (lf 1007723) (lf 1007723)) (lf 1144008871808172043))) (node (node (node (lf 4630585349) (lf 1144034161448697946) (lf 4630585349) (lf 4630585349)) (node (lf 11544125578) (lf 9371981922920320254016) (lf 11544125578) (lf 11544125578)) (node (lf 5704933443) (lf 93463186325512) (lf 5704933443) (lf 5704933443)) (lf 3375389)) (node (node (lf 1187975) (lf 15435874328) (lf 1187975) (lf 1187975)) (node (lf 1387172460461588500) (lf 137999715434504) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 7181492323) (lf 828755799320117260) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 1261021641035644936) (lf 125351037239336) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12953526449) (lf 1130534358689366042) (lf 12953526449) (lf 12953526449)) (node (lf 7315742765) (lf 1044917583901933590) (lf 7315742765) (lf 7315742765)) (lf 9060384792)) (node (node (lf 2617548835) (lf 1144039658134208564) (lf 2617548835) (lf 2617548835)) (node (lf 981897982089117834) (lf 1130517869235929162) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941725) (lf 8560199068592405823526) (lf 1941725) (lf 1941725)) (lf 139646432870411))) (node (node (node (lf 581639) (lf 17046683659) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 1144026463994642508) (lf 103915460059301) (lf 103915460059301)) (node (lf 52233044189211) (lf 104458302767112) (lf 52233044189211) (lf 52233044189211)) (lf 3457325)) (node (node (lf 1187981) (lf 1026906483658752028) (lf 1187981) (lf 1187981)) (node (lf 855785096552530086) (lf 1130494775330652172) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 128108474425509) (lf 6125057704176870785044) (lf 128108474425509) (lf 128108474425509)) (lf 3490145)) (node (node (lf 981870491076804746) (lf 9371765739143089799212) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734412161093) (lf 1130507971215212582) (lf 46734412161093) (lf 46734412161093)) (node (lf 17047609574) (lf 7453367395972985421850) (lf 17047609574) (lf 17047609574)) (lf 100064618266664)) (node (node (lf 1351717) (lf 8486367065097252634678) (lf 1351717) (lf 1351717)) (node (lf 121510062301381) (lf 792714901499052040) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105537) (lf 882806693846089776) (lf 2105537) (lf 2105537)) (lf 105557411708939)))) (node (node (node (node (lf 548871) (lf 12885426187) (lf 548871) (lf 548871)) (node (lf 88859811084653856798556166) (lf 981890277923356730) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 84667093172232) (lf 7449731147) (lf 7449731147)) (node (lf 3178765) (lf 111063023042630) (lf 3178765) (lf 3178765))) (node (node (lf 1155085) (lf 11543085080) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 125351439925344) (lf 7449468971) (lf 7449468971)) (node (lf 6241869853) (lf 5534689831825006821388) (lf 6241869853) (lf 6241869853)) (lf 3244351)) (node (node (lf 14161240211) (lf 94564442800168) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956087) (lf 1130514567077117972) (lf 69823350956087) (lf 69823350956087)) (node (lf 65427854647335) (lf 8560145015501272629268) (lf 65427854647335) (lf 65427854647335)) (lf 3449251)) (node (node (lf 14832345229) (lf 1026915280154820652) (lf 14832345229) (lf 14832345229)) (node (lf 98531217785703672605851654) (lf 138000521019440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958565) (lf 909828290805055524) (lf 958565) (lf 958565)) (lf 94561490010123))) (node (node (node (lf 1597575) (lf 9328918612) (lf 1597575) (lf 1597575)) (node (lf 57727649128485) (lf 15435874362) (lf 57727649128485) (lf 57727649128485)) (node (lf 101553310987325458780586000) (lf 855775192826560520) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293463) (lf 1044946171204288582) (lf 3293463) (lf 3293463))) (node (node (lf 139275) (lf 589848) (lf 139275) (lf 139275)) (node (lf 12886352044) (lf 137999850315814) (lf 12886352044) (lf 12886352044)) (node (lf 12913288357382577569822) (lf 6272586616372495335436) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3342663)) (node (node (lf 10470203524) (lf 7114014760) (lf 10470203524) (lf 10470203524)) (node (lf 1581121) (lf 1130494776270176282) (lf 1581121) (lf 1581121)) (node (lf 15638257893) (lf 828759098526138390) (lf 15638257893) (lf 15638257893)) (lf 9060024331)) (node (node (lf 14966579355) (lf 1026932871938015284) (lf 14966579355) (lf 14966579355)) (node (lf 50032947060803) (lf 1130514569895690302) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056411) (lf 101166210400294) (lf 2056411) (lf 2056411)) (lf 105562444922932))) (node (node (node (lf 2483200005) (lf 1035953267949748324) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 13690830920) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 96761721257992) (lf 1728659) (lf 1728659)) (lf 3178789)) (node (node (lf 1695883) (lf 774704900767809564) (lf 1695883) (lf 1695883)) (node (lf 65425170161703) (lf 16845832200) (lf 65425170161703) (lf 65425170161703)) (node (lf 15369789635) (lf 882806691430170636) (lf 15369789635) (lf 15369789635)) (lf 3490133)) (node (node (lf 50029725442067) (lf 868392) (lf 50029725442067) (lf 50029725442067)) (node (lf 9445602264933595545776) (lf 1130500274499485732) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906676941) (lf 7453223280784909303834) (lf 15906676941) (lf 15906676941)) (lf 119856096296984)) (node (node (lf 6644097059) (lf 17046683700) (lf 6644097059) (lf 6644097059)) (node (lf 59928820162635) (lf 1130534362313244752) (lf 59928820162635) (lf 59928820162635)) (node (lf 2089087) (lf 7453277332776530870314) (lf 2089087) (lf 2089087)) (lf 100064886849590))) (node (node (node (lf 40134926016521) (lf 1026906483658555416) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390243469) (lf 139651667968076) (lf 97318390243469) (lf 97318390243469)) (node (lf 50033349713947) (lf 909834881834975240) (lf 50033349713947) (lf 50033349713947)) (lf 3309873)) (node (node (lf 1712273) (lf 100066027552796) (lf 1712273) (lf 1712273)) (node (lf 855784546461073558) (lf 1130507969470382092) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 128108474179749) (lf 7453223277486374420500) (lf 128108474179749) (lf 128108474179749)) (lf 3424613)) (node (node (lf 51129237069837) (lf 94565114003500) (lf 51129237069837) (lf 51129237069837)) (node (lf 55531042021381) (lf 1130525563401519142) (lf 55531042021381) (lf 55531042021381)) (node (lf 139654017630414) (lf 8191264180520473935898) (lf 139654017630414) (lf 139654017630414)) (lf 105562444922920)) (node (node (lf 55528894308389) (lf 112162400469046) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323533) (lf 81368558239752) (lf 130306155323533) (lf 130306155323533)) (node (lf 3219847) (lf 1044936280431722544) (lf 3219847) (lf 3219847)) (lf 5637619723)))) (node (node (node (node (lf 286739) (lf 9328918600) (lf 286739) (lf 286739)) (node (lf 100066766635142) (lf 589882) (lf 100066766635142) (lf 100066766635142)) (node (lf 14027448523) (lf 747687700647411720) (lf 14027448523) (lf 14027448523)) (node (lf 3326221) (lf 130854232637510) (lf 3326221) (lf 3326221))) (node (node (lf 81000834017446539126980612) (lf 126450682724376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 15435874400) (lf 1450033) (lf 1450033)) (node (lf 6241820749) (lf 6272559594774731063308) (lf 6241820749) (lf 6241820749)) (lf 3375425)) (node (node (lf 46732801122323) (lf 100059182432296) (lf 46732801122323) (lf 46732801122323)) (node (lf 96111964126363120197550110) (lf 1130493676490096662) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407277777063) (lf 1044916484390305812) (lf 131407277777063) (lf 131407277777063)) (lf 3391869)) (node (node (lf 2080595991) (lf 11543593004) (lf 2080595991) (lf 2080595991)) (node (lf 44535120453701) (lf 1130517867491098672) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798647) (lf 8560226089090658467876) (lf 7986798647) (lf 7986798647)) (lf 864785690750451723))) (node (node (node (lf 1335443) (lf 139646433132555) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 17046683706) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027440332) (lf 936839987327189000) (lf 14027440332) (lf 14027440332)) (lf 3490073)) (node (node (lf 253963) (lf 125351037141016) (lf 253963) (lf 253963)) (node (lf 3691421747) (lf 138002266234954) (lf 3691421747) (lf 3691421747)) (node (lf 17114587343) (lf 8191048000041778364428) (lf 17114587343) (lf 17114587343)) (lf 3244363)) (node (node (lf 84022336846697872777953286) (lf 589864) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575613) (lf 138001058578458) (lf 12953575613) (lf 12953575613)) (node (lf 61030076604459) (lf 882806692101259286) (lf 61030076604459) (lf 61030076604459)) (lf 9060024344)) (node (node (lf 12953297041) (lf 126450682986548) (lf 12953297041) (lf 12953297041)) (node (lf 99740291179273090748661770) (lf 1130534361105285182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1711434936395595868) (lf 1044936279760633894) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 112155286732811))) (node (node (node (lf 13221601413) (lf 15436144742) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 139646433230920) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308434414017740820) (lf 104465953177608) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3260711)) (node (node (lf 927828394321723526) (lf 1026906483658653724) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 101717107957927) (lf 138002265882632) (lf 101717107957927) (lf 101717107957927)) (node (lf 1035953273856082082) (lf 7453340366678639755276) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3473755)) (node (node (lf 50031738707987) (lf 94563637559340) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 1130514568150859812) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 828755800259641370) (lf 1957999) (lf 1957999)) (lf 85765396856843)) (node (node (lf 11476967587) (lf 981884780365168694) (lf 11476967587) (lf 11476967587)) (node (lf 44535388872717) (lf 675616911396012040) (lf 44535388872717) (lf 44535388872717)) (node (lf 14093884496544902398014) (lf 7453367404769078444074) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 981884783653765174))) (node (node (node (lf 79791760605864921497911300) (lf 3489988632) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 15435874388) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122610245066955) (lf 111055641034760) (lf 122610245066955) (lf 122610245066955)) (lf 3473717)) (node (node (lf 1812111379) (lf 1026906483659014172) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 1130525561656688652) (lf 34638576050203) (lf 34638576050203)) (node (lf 1062975421309026468) (lf 7453232284685629177876) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457383)) (node (node (lf 1279072873654419468) (lf 105564659515436) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125907840311429) (lf 1130507971483648042) (lf 125907840311429) (lf 125907840311429)) (node (lf 1007667) (lf 7453232293481722200100) (lf 1007667) (lf 1007667)) (lf 119856096297000)) (node (node (lf 125905692565637) (lf 981884780768084022) (lf 125905692565637) (lf 125905692565637)) (node (lf 8117504253868195217548) (lf 693636807732150280) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3285391) (lf 936845484885590064) (lf 3285391) (lf 3285391)) (lf 119856096297018)))) (node (node (node (node (lf 1106053) (lf 1105992) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 1144026463994478650) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714443) (lf 855774093314916360) (lf 16040714443) (lf 16040714443)) (node (lf 3260687) (lf 1044949475108126800) (lf 3260687) (lf 3260687))) (node (node (lf 95118293049477) (lf 100062672109592) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416572945) (lf 1144039658134257764) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832853149) (lf 7231790286609372577804) (lf 14832853149) (lf 14832853149)) (lf 3522881)) (node (node (lf 46732801187861) (lf 125351036878888) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117047) (lf 138001058545686) (lf 140200686117047) (lf 140200686117047)) (node (lf 127558852821158) (lf 7453178242589612261398) (lf 127558852821158) (lf 127558852821158)) (lf 3506557)) (node (node (lf 6375596055) (lf 1026920777309929524) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 16845832262) (lf 44535120453641) (lf 44535120453641)) (node (lf 1908921) (lf 8781415882289246978086) (lf 1908921) (lf 1908921)) (lf 981879286095626284))) (node (node (node (lf 1089541) (lf 14630469643) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 9371927879724791709760) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027440272) (lf 792726996127137800) (lf 14027440272) (lf 14027440272)) (lf 3244315)) (node (node (lf 647199) (lf 1144034160575987736) (lf 647199) (lf 647199)) (node (lf 12282388627) (lf 137998104625160) (lf 12282388627) (lf 12282388627)) (node (lf 193520556818524) (lf 7453223273088327909388) (lf 193520556818524) (lf 193520556818524)) (lf 3490125)) (node (node (lf 12282159251) (lf 1035947767908483112) (lf 12282159251) (lf 12282159251)) (node (lf 17248559295) (lf 1130514567479771162) (lf 17248559295) (lf 17248559295)) (node (lf 109412288176132714901618730) (lf 1044936278686892054) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3892510731)) (node (node (lf 105563720745104) (lf 125351037239348) (lf 105563720745104) (lf 105563720745104)) (node (lf 8043708269824413548682) (lf 138002265882694) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056381) (lf 936839987327451174) (lf 2056381) (lf 2056381)) (lf 125353654517812))) (node (node (node (lf 1105927) (lf 1144040758518464614) (lf 1105927) (lf 1105927)) (node (lf 11068532857727317475340) (lf 17046683720) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728663) (lf 114361557975048) (lf 1728663) (lf 1728663)) (lf 3195179)) (node (node (lf 5435957261) (lf 8412490002516081475612) (lf 5435957261) (lf 5435957261)) (node (lf 101717107859607) (lf 138004682096648) (lf 101717107859607) (lf 101717107859607)) (node (lf 107598678058756990325784612) (lf 8781559983183671934988) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3277151)) (node (node (lf 85232590957989897410068490) (lf 819749694074175532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 1130534359360454692) (lf 15235326147) (lf 15235326147)) (node (lf 13503516619794991923246) (lf 101165405093914) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 94560953106439)) (node (node (lf 12013854883) (lf 12214288438) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082829) (lf 909804095508938760) (lf 114912724082829) (lf 114912724082829)) (node (lf 1153061709118554302) (lf 8191264189316566958122) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 100062672109579))) (node (node (node (lf 106507) (lf 125351036780568) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 14630518874) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9224371956933029675162) (lf 130849266253832) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3424567)) (node (node (lf 10134659219) (lf 10469769244) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751532957843482) (lf 1130493676355878932) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 61029942616103) (lf 828759098391920660) (lf 61029942616103) (lf 61029942616103)) (lf 3244399)) (node (node (lf 14832345243) (lf 918828889097732140) (lf 14832345243) (lf 14832345243)) (node (lf 125357547602052) (lf 909820591472197674) (lf 125357547602052) (lf 125357547602052)) (node (lf 111830139851395718072385586) (lf 828755800930730020) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 126450682626059)) (node (node (lf 125355399856260) (lf 100062672453686) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898083468) (lf 82468069883912) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3514795) (lf 8781560002974881234992) (lf 3514795) (lf 3514795)) (lf 475147))))) (node (node (node (node (node (lf 155653) (lf 981890277923356683) (lf 155653) (lf 155653)) (node (lf 56628540153895) (lf 9371981917422762115126) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 738675003700232200) (lf 7449747535) (lf 7449747535)) (node (lf 3260681) (lf 936856486981271620) (lf 3260681) (lf 3260681))) (node (node (lf 1269899) (lf 94563637493784) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 9371981937213971415130) (lf 7449485359) (lf 7449485359)) (node (lf 6510321755) (lf 1044949469739221000) (lf 6510321755) (lf 6510321755)) (lf 3522875)) (node (node (lf 12013723795) (lf 94561892663336) (lf 12013723795) (lf 12013723795)) (node (lf 1564735) (lf 138001058529300) (lf 1564735) (lf 1564735)) (node (lf 65428391780423) (lf 909828289731313684) (lf 65428391780423) (lf 65428391780423)) (lf 3359091)) (node (node (lf 12684861589) (lf 119858310889516) (lf 12684861589) (lf 12684861589)) (node (lf 56630151028807) (lf 1130534359763107882) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859763) (lf 7453277329477995986980) (lf 1859763) (lf 1859763)) (lf 1138728))) (node (node (node (lf 1138823) (lf 13690830859) (lf 1138823) (lf 1138823)) (node (lf 57727649128487) (lf 1144034160575987770) (lf 57727649128487) (lf 57727649128487)) (node (lf 53331750412361) (lf 765703198936973320) (lf 53331750412361) (lf 53331750412361)) (node (lf 3211543) (lf 936856480001867844) (lf 3211543) (lf 3211543))) (node (node (lf 7527046280383705464964) (lf 139646432919576) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132547092496) (lf 137998105485324) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 69825364451407) (lf 8559955859918876213260) (lf 69825364451407) (lf 69825364451407)) (lf 3227975)) (node (node (lf 85771907383428) (lf 12214255656) (lf 85771907383428) (lf 85771907383428)) (node (lf 139650863194270) (lf 1130525562327777302) (lf 139650863194270) (lf 139650863194270)) (node (lf 57731273269289) (lf 7453232285785140805654) (lf 57731273269289) (lf 57731273269289)) (lf 3506559)) (node (node (lf 1826975) (lf 105560230330420) (lf 1826975) (lf 1826975)) (node (lf 57729796874249) (lf 138004682702958) (lf 57729796874249) (lf 57729796874249)) (node (lf 1007707) (lf 8560081975002093977638) (lf 1007707) (lf 1007707)) (lf 100064618266676))) (node (node (node (lf 1409392645) (lf 1106016) (lf 1409392645) (lf 1409392645)) (node (lf 94569476931722) (lf 12885770304) (lf 94569476931722) (lf 94569476931722)) (node (lf 5704933395) (lf 909820588183601160) (lf 5704933395) (lf 5704933395)) (lf 3391773)) (node (node (lf 1302673) (lf 868376) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 137999849668616) (lf 1499191) (lf 1499191)) (node (lf 6913024067) (lf 7453250294686092181516) (lf 6913024067) (lf 6913024067)) (lf 3391829)) (node (node (lf 153933305774088) (lf 786472) (lf 153933305774088) (lf 153933305774088)) (node (lf 141300197695665) (lf 1130494776941264932) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693645) (lf 8191264178321450680342) (lf 7315693645) (lf 7315693645)) (lf 5637341195)) (node (node (lf 2885984291) (lf 15435874356) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1130525565817438282) (lf 1679437) (lf 1679437)) (node (lf 1941693) (lf 8781559997477323096102) (lf 1941693) (lf 1941693)) (lf 139647305891892))) (node (node (node (lf 1237127) (lf 85764591550488) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 1026932872340865100) (lf 95119232770189) (lf 95119232770189)) (node (lf 51133398212635) (lf 909831583300042760) (lf 51133398212635) (lf 51133398212635)) (lf 3178801)) (node (node (lf 11879456909) (lf 1035913683047710748) (lf 11879456909) (lf 11879456909)) (node (lf 855785096552530070) (lf 1130496974353940492) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 125909316706469) (lf 828752501322055700) (lf 125909316706469) (lf 125909316706469)) (lf 3514795)) (node (node (lf 981871590588432522) (lf 864785690750566444) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530505183301) (lf 137999849930790) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040902862) (lf 909811792090808346) (lf 16040902862) (lf 16040902862)) (lf 100059182333963)) (node (node (lf 29139809902627) (lf 864791191127326774) (lf 29139809902627) (lf 29139809902627)) (node (lf 130306155323589) (lf 101165002031112) (lf 130306155323589) (lf 130306155323589)) (node (lf 3162371) (lf 101166881488944) (lf 3162371) (lf 3162371)) (lf 9060286522)))) (node (node (node (node (lf 155659) (lf 9060384840) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553286) (lf 1035933474257109050) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 909811792090447880) (lf 6375989319) (lf 6375989319)) (node (lf 3195149) (lf 114361557975110) (lf 3195149) (lf 3195149))) (node (node (lf 42334217805837) (lf 100059182432280) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 15301640288) (lf 4228243495) (lf 4228243495)) (node (lf 6510321749) (lf 5682263784414951669772) (lf 6510321749) (lf 6510321749)) (lf 3277119)) (node (node (lf 7748434236364146507923) (lf 1035922479140667432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705591) (lf 1130517865612050452) (lf 69823216705591) (lf 69823216705591)) (node (lf 108203214782563847118798886) (lf 882786895523250196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3187075)) (node (node (lf 121506572181645) (lf 125355869110316) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736542807803314182) (lf 909823889604427824) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 958549) (lf 936849888569327652) (lf 958549) (lf 958549)) (lf 819749699509993516))) (node (node (node (lf 1204363) (lf 126452897726548) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 1144040757645852730) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396576851988690042896) (lf 882796790993436680) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3326231) (lf 1071967769371164742) (lf 3326231) (lf 3326231))) (node (node (lf 253969) (lf 139646433034264) (lf 253969) (lf 253969)) (node (lf 11879678096) (lf 138000118751274) (lf 11879678096) (lf 11879678096)) (node (lf 14967070927) (lf 828747003226963980) (lf 14967070927) (lf 14967070927)) (lf 3490121)) (node (node (lf 1237015) (lf 475176) (lf 1237015) (lf 1237015)) (node (lf 175926223028272) (lf 765696606900404250) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638249700) (lf 7453277321781414592534) (lf 15638249700) (lf 15638249700)) (lf 9060286475)) (node (node (lf 12819095703) (lf 13690830900) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 1130517868430622782) (lf 58829979623499) (lf 58829979623499)) (node (lf 1007725) (lf 909828290939273254) (lf 1007725) (lf 1007725)) (lf 9060286516))) (node (node (node (lf 4630683653) (lf 15301640203) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 688200) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 909823886718533640) (lf 14698569875) (lf 14698569875)) (lf 3162407)) (node (node (lf 1302663) (lf 85765396955164) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578662) (lf 138001460477960) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15369789603) (lf 909828289194442764) (lf 15369789603) (lf 15369789603)) (lf 3539285)) (node (node (lf 50031738724379) (lf 139646433312808) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 138001058660388) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 828753601236353050) (lf 15906676909) (lf 15906676909)) (lf 9060483096)) (node (node (lf 3422904355) (lf 864791188308705334) (lf 3422904355) (lf 3422904355)) (node (lf 44535388921869) (lf 1130531064717836382) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826975227967) (lf 909828291207708714) (lf 69826975227967) (lf 69826975227967)) (lf 918834388870463542))) (node (node (node (lf 40134926082057) (lf 1035913683047514136) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577741) (lf 14630469716) (lf 130304007577741) (lf 130304007577741)) (node (lf 104576584825608357357961290) (lf 936856480001851400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3375413)) (node (node (lf 14027202705) (lf 10469572636) (lf 14027202705) (lf 14027202705)) (node (lf 12953526455) (lf 137998105100300) (lf 12953526455) (lf 12953526455)) (node (lf 130307497435301) (lf 8560027921910960783380) (lf 130307497435301) (lf 130307497435301)) (lf 3457381)) (node (node (lf 1279072873654468628) (lf 11543199788) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926090784102505085681668) (lf 1130534359494672422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 974899) (lf 8560199061995336056858) (lf 974899) (lf 974899)) (lf 9060286504)) (node (node (lf 55528894341157) (lf 9371864823832450269238) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 909808493555515400) (lf 121509793800333) (lf 121509793800333)) (node (lf 3227907) (lf 7453340386469849055280) (lf 3227907) (lf 3227907)) (lf 9328820282)))) (node (node (node (node (lf 548883) (lf 125353386082376) (lf 548883) (lf 548883)) (node (lf 126455045701766) (lf 1035940071326974010) (lf 126455045701766) (lf 126455045701766)) (node (lf 14966989007) (lf 765702099425329160) (lf 14966989007) (lf 14966989007)) (node (lf 3162383) (lf 936859785516154954) (lf 3162383) (lf 3162383))) (node (node (lf 81000834017453136398098442) (lf 7113965592) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941189365801) (lf 868448) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241820701) (lf 6493920523659648335884) (lf 6241820701) (lf 6241820701)) (lf 3408193)) (node (node (lf 29139004497941) (lf 112155286732840) (lf 29139004497941) (lf 29139004497941)) (node (lf 96114251527134608856825886) (lf 1130494776001740822) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407143526567) (lf 8191264177221939052564) (lf 131407143526567) (lf 131407143526567)) (lf 3416479)) (node (node (lf 4228112411) (lf 1144008871808679980) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 1130525564072607792) (lf 57729259987013) (lf 57729259987013)) (node (lf 2105577) (lf 828755801064947750) (lf 2105577) (lf 2105577)) (lf 94567328710700))) (node (node (node (lf 1597587) (lf 119853210615819) (lf 1597587) (lf 1597587)) (node (lf 58826892337187) (lf 12885491776) (lf 58826892337187) (lf 58826892337187)) (node (lf 114912791199888) (lf 999890383049900040) (lf 114912791199888) (lf 114912791199888)) (lf 3522841)) (node (node (lf 385035) (lf 126450682986520) (lf 385035) (lf 385035)) (node (lf 3959857203) (lf 138002668888144) (lf 3959857203) (lf 3959857203)) (node (lf 17114587295) (lf 8781343810401557757964) (lf 17114587295) (lf 17114587295)) (lf 3260747)) (node (node (lf 10256524826167014998022) (lf 13690830888) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691389105) (lf 1130507970409906202) (lf 106115691389105) (lf 106115691389105)) (node (lf 58830516477995) (lf 101165136658454) (lf 58830516477995) (lf 58830516477995)) (lf 9328459800)) (node (node (lf 105563720745104) (lf 688180) (lf 105563720745104) (lf 105563720745104)) (node (lf 99740291233317385855918090) (lf 138001863196740) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2105595) (lf 1071957877524906022) (lf 2105595) (lf 2105595)) (lf 5637570571))) (node (node (node (lf 11074183301) (lf 15435874315) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 15301640264) (lf 59926672416805) (lf 59926672416805)) (node (lf 102762974726246480931749908) (lf 107764488110088) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3309863)) (node (node (lf 1187857) (lf 10469310492) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 138002668584968) (lf 101717107957911) (lf 101717107957911)) (node (lf 1876069) (lf 909804095509413900) (lf 1876069) (lf 1876069)) (lf 3539291)) (node (node (lf 85231410240267290920763402) (lf 94564442865708) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570617411) (lf 1130517866685792292) (lf 5570617411) (lf 5570617411)) (node (lf 69826438324327) (lf 7453250302382673575962) (lf 69826438324327) (lf 69826438324327)) (lf 819740903416971292)) (node (node (lf 12013838499) (lf 100062001053750) (lf 12013838499) (lf 12013838499)) (node (lf 59928551661581) (lf 101164465094664) (lf 59928551661581) (lf 59928551661581)) (node (lf 141304358756543) (lf 909820588183830570) (lf 141304358756543) (lf 141304358756543)) (lf 100064887046198))) (node (node (node (lf 79791760605869319544422404) (lf 4832165912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488486564) (lf 868436) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122610245001371) (lf 114354578571272) (lf 122610245001371) (lf 122610245001371)) (lf 3506485)) (node (node (lf 1812127763) (lf 1035913683047972892) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 1130534357749841932) (lf 32439015923739) (lf 32439015923739)) (node (lf 1062977070777794724) (lf 8560036929110215540756) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3309929)) (node (node (lf 10537361557) (lf 9371810775139363586092) (lf 10537361557) (lf 10537361557)) (node (lf 125358017388738) (lf 1130511270018580522) (lf 125358017388738) (lf 125358017388738)) (node (lf 811091) (lf 7674593222366639472676) (lf 811091) (lf 811091)) (lf 125353386082344)) (node (node (lf 94569074278532) (lf 981884781439172662) (lf 94569074278532) (lf 94569074278532)) (node (lf 8707800064226900869260) (lf 747680004065902600) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3318163) (lf 1044931877553094704) (lf 3318163) (lf 3318163)) (lf 125353654517818)))) (node (node (node (node (lf 1138821) (lf 1138760) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 688186) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 90164651393032) (lf 16040845519) (lf 16040845519)) (node (lf 3293455) (lf 909831583300108350) (lf 3293455) (lf 3293455))) (node (node (lf 112710479093893) (lf 12214255640) (lf 112710479093893) (lf 112710479093893)) (node (lf 91880723694654925561987088) (lf 15435907174) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832738461) (lf 666609715362562060) (lf 14832738461) (lf 14832738461)) (lf 3547567)) (node (node (lf 46732801122309) (lf 426024) (lf 46732801122309) (lf 46732801122309)) (node (lf 140200686117023) (lf 1130507970141470742) (lf 140200686117023) (lf 140200686117023)) (node (lf 130857454854310) (lf 6493992586751244533782) (lf 130857454854310) (lf 130857454854310)) (lf 3539325)) (node (node (lf 6375858207) (lf 1035927976698888244) (lf 6375858207) (lf 6375858207)) (node (lf 57729259986953) (lf 138002266783818) (lf 57729259986953) (lf 57729259986953)) (node (lf 17181769912) (lf 828759099599880230) (lf 17181769912) (lf 17181769912)) (lf 94567328989228))) (node (node (node (lf 872488965) (lf 14630871130) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 12885688384) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027423888) (lf 101166478606344) (lf 14027423888) (lf 14027423888)) (lf 3277083)) (node (node (lf 647215) (lf 786456) (lf 647215) (lf 647215)) (node (lf 1387172460461703204) (lf 137998641561608) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 193520556802128) (lf 828753600296828940) (lf 193520556802128) (lf 193520556802128)) (lf 3178833)) (node (node (lf 12282224791) (lf 119853881704488) (lf 12282224791) (lf 12282224791)) (node (lf 106115557171377) (lf 1130517866014703642) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 7453340372176197894166) (lf 1941613) (lf 1941613)) (lf 9328607256)) (node (node (lf 12886196368) (lf 7114326068) (lf 12886196368) (lf 12886196368)) (node (lf 927853687049044106) (lf 138002668585030) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2105581) (lf 1044926379994955814) (lf 2105581) (lf 2105581)) (lf 126452897726516))) (node (node (node (lf 73735) (lf 868363) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 13690896460) (lf 97318390292645) (lf 97318390292645)) (node (lf 1826967) (lf 122058139484168) (lf 1826967) (lf 1826967)) (lf 3244331)) (node (node (lf 3288473609) (lf 94568469331996) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 1130484879725854732) (lf 105015642841239) (lf 105015642841239)) (node (lf 107598678076771388835266596) (lf 6051207677487115059220) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3318163)) (node (node (lf 120407060603027) (lf 7084369473998944649260) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 1130496976098770982) (lf 14161633475) (lf 14161633475)) (node (lf 13503584176538181550126) (lf 909828290133966874) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 94567328481320)) (node (node (lf 15235080355) (lf 1144014369366425654) (lf 15235080355) (lf 15235080355)) (node (lf 121509793849541) (lf 1044912086343319560) (lf 121509793849541) (lf 121509793849541)) (node (lf 1153061709118423230) (lf 8560199070791429079082) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 100064887128118))) (node (node (node (lf 221195) (lf 7113867288) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 1026940568922259546) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9224371956933029609626) (lf 936859778536783880) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3359035)) (node (node (lf 10403094675) (lf 125354795368476) (lf 10403094675) (lf 10403094675)) (node (lf 11585104749883086422042) (lf 1130494775867523092) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 57731273252903) (lf 7453277320681902964756) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 86322065875085) (lf 112161729380396) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026932878448541828) (lf 1130514568553513002) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056419) (lf 7453250307880231714852) (lf 2056419) (lf 2056419)) (lf 126453166161960)) (node (node (lf 1026915284114751620) (lf 12214599734) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 909809593067159560) (lf 1695823) (lf 1695823)) (node (lf 3383707) (lf 8560226095687728234544) (lf 3383707) (lf 3383707)) (lf 1138746))))) (node (node (node (node (node (lf 286725) (lf 1026926277485690944) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 12214681654) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 747682203089190920) (lf 5302214727) (lf 5302214727)) (node (lf 3293449) (lf 999906881764573252) (lf 3293449) (lf 3293449))) (node (node (lf 1400971) (lf 1026915279751708696) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 14630600794) (lf 3154468903) (lf 3154468903)) (node (lf 6241869909) (lf 1044957166320730120) (lf 6241869909) (lf 6241869909)) (lf 3162431)) (node (node (lf 14161207443) (lf 94563637493800) (lf 14161207443) (lf 14161207443)) (node (lf 35738356244535) (lf 1130507970007253012) (lf 35738356244535) (lf 35738356244535)) (node (lf 65428391780391) (lf 936849887495585812) (lf 65428391780391) (lf 65428391780391)) (lf 3473779)) (node (node (lf 14832345237) (lf 1026915279752134700) (lf 14832345237) (lf 14832345237)) (node (lf 56630151012419) (lf 138001058758704) (lf 56630151012419) (lf 56630151012419)) (node (lf 1728691) (lf 8560081973902582349860) (lf 1728691) (lf 1728691)) (lf 139646432772107))) (node (node (node (lf 1204359) (lf 119852807913483) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 786490) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395977) (lf 792724797103849480) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227927) (lf 1044942872669372484) (lf 3227927) (lf 3227927))) (node (node (lf 7527046286980976582794) (lf 105560230330392) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 137999045009434) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364451359) (lf 8781316788803793485836) (lf 69825364451359) (lf 69825364451359)) (lf 3260743)) (node (node (lf 10470203538) (lf 119852807700520) (lf 10470203538) (lf 10470203538)) (node (lf 1144019871287656606) (lf 1130534358420930582) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 57731139051561) (lf 8560036930209727168534) (lf 57731139051561) (lf 57731139051561)) (lf 3539327)) (node (node (lf 10671579287) (lf 12885426228) (lf 10671579287) (lf 10671579287)) (node (lf 12101532530700077006856) (lf 1130511271360757822) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1007675) (lf 855785095410728998) (lf 1007675) (lf 1007675)) (lf 100064886702132))) (node (node (node (lf 2483134469) (lf 786443) (lf 2483134469) (lf 2483134469)) (node (lf 11476942986) (lf 1144019866924957760) (lf 11476942986) (lf 11476942986)) (node (lf 1794259) (lf 101166881308680) (lf 1794259) (lf 1794259)) (lf 3440925)) (node (node (lf 1695889) (lf 139646433312792) (lf 1695889) (lf 1695889)) (node (lf 34638307680295) (lf 138000118136840) (lf 34638307680295) (lf 34638307680295)) (node (lf 6913024035) (lf 828759097855049740) (lf 6913024035) (lf 6913024035)) (lf 3424597)) (node (node (lf 1269787) (lf 1144039658134208552) (lf 1269787) (lf 1269787)) (node (lf 17248559289) (lf 1130496975964553252) (lf 17248559289) (lf 17248559289)) (node (lf 7315693613) (lf 8560226081394077073430) (lf 7315693613) (lf 7315693613)) (lf 9328820248)) (node (node (lf 2886000675) (lf 868404) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 1130534361910591562) (lf 44535388921925) (lf 44535388921925)) (node (lf 1810621) (lf 8560226090190170095654) (lf 1810621) (lf 1810621)) (lf 100064886734902))) (node (node (node (lf 1368199) (lf 774704900767711256) (lf 1368199) (lf 1368199)) (node (lf 130303739125925) (lf 125358016593996) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232909905947) (lf 1044939574134423560) (lf 52232909905947) (lf 52232909905947)) (lf 3211569)) (node (node (lf 14026940557) (lf 10469408796) (lf 14026940557) (lf 14026940557)) (node (lf 828762948696850582) (lf 1130500272888872972) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 130307766132933) (lf 7010501419716539875348) (lf 130307766132933) (lf 130307766132933)) (lf 3539297)) (node (node (lf 1286173) (lf 918828887084318764) (lf 1286173) (lf 1286173)) (node (lf 55531042054213) (lf 1130514568285077542) (lf 55531042054213) (lf 55531042054213)) (node (lf 17047609550) (lf 1044919782925189146) (lf 17047609550) (lf 17047609550)) (lf 9328607272)) (node (node (lf 29140078370853) (lf 105565330604086) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 855765297221763080) (lf 114912724033677) (lf 114912724033677)) (node (lf 3187075) (lf 909828291610361904) (lf 3187075) (lf 3187075)) (lf 9328721978)))) (node (node (node (node (lf 286731) (lf 9328820296) (lf 286731) (lf 286731)) (node (lf 88859811120685952352403462) (lf 105560230330426) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 936833390257324040) (lf 7449731143) (lf 7449731143)) (node (lf 3244301) (lf 122058139484230) (lf 3244301) (lf 3244301))) (node (node (lf 80999653353768227677749252) (lf 119852807651352) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468967) (lf 1144039658134208608) (lf 7449468967) (lf 7449468967)) (node (lf 6510321741) (lf 6051198665889813790732) (lf 6510321741) (lf 6510321741)) (lf 3309887)) (node (node (lf 1220629) (lf 11543085096) (lf 1220629) (lf 1220629)) (node (lf 69823216705583) (lf 1130534358286712852) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407277777123) (lf 909808493555925012) (lf 131407277777123) (lf 131407277777123)) (lf 3219847)) (node (node (lf 8117414155484147122316) (lf 9371972904725949218860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106405347334) (lf 909823890007081008) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 958517) (lf 1044936279626416164) (lf 958517) (lf 958517)) (lf 94561892663307))) (node (node (node (lf 1335435) (lf 9329000532) (lf 1335435) (lf 1335435)) (node (lf 57727649128457) (lf 868410) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396644407632502292496) (lf 91264163037192) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3408153) (lf 1044949469739221062) (lf 3408153) (lf 3408153))) (node (node (lf 385041) (lf 13690830872) (lf 385041) (lf 385041)) (node (lf 12886352016) (lf 138001460928574) (lf 12886352016) (lf 12886352016)) (node (lf 17114587355) (lf 7010456379322219577356) (lf 17114587355) (lf 17114587355)) (lf 3162443)) (node (node (lf 30238247673875) (lf 139646432919592) (lf 30238247673875) (lf 30238247673875)) (node (lf 21475369022) (lf 1130496975293464602) (lf 21475369022) (lf 21475369022)) (node (lf 59930564976683) (lf 8560081966206000955414) (lf 59930564976683) (lf 59930564976683)) (lf 112159246352395)) (node (node (lf 14966841503) (lf 119852807913524) (lf 14966841503) (lf 14966841503)) (node (lf 58829979607107) (lf 1130525565012131902) (lf 58829979607107) (lf 58829979607107)) (node (lf 1007709) (lf 936849888703545382) (lf 1007709) (lf 1007709)) (lf 4832264203))) (node (node (node (lf 10000375941) (lf 15301959780) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 14630469704) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544308438262509879364) (lf 936845484885409800) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3211559)) (node (node (lf 1695879) (lf 85766739132444) (lf 1695879) (lf 1695879)) (node (lf 11437512780695877238806) (lf 138001863180296) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15504007363) (lf 936849886958714892) (lf 15504007363) (lf 15504007363)) (lf 3359067)) (node (node (lf 50029859659795) (lf 17046683688) (lf 50029859659795) (lf 50029859659795)) (node (lf 4765294659) (lf 1130507971080994852) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 747682205236772890) (lf 15906480301) (lf 15906480301)) (lf 6442647563)) (node (node (lf 6644129827) (lf 918834384642457654) (lf 6644129827) (lf 6644129827)) (node (lf 42336231399437) (lf 1130534363252768862) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826975096895) (lf 1044936280029069354) (lf 69826975096895) (lf 69826975096895)) (lf 100064618512438))) (node (node (node (lf 79790579942186610048679940) (lf 10469212184) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915460010125) (lf 786516) (lf 103915460010125) (lf 103915460010125)) (node (lf 104576584825608357357895706) (lf 1044942872669356040) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391797)) (node (node (lf 1204243) (lf 112160655638556) (lf 1204243) (lf 1204243)) (node (lf 12886417590) (lf 1130514566540247052) (lf 12886417590) (lf 12886417590)) (node (lf 1062977070778040516) (lf 6494001592850987663380) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3506533)) (node (node (lf 1279072873654468620) (lf 1144008871808286764) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681079912863791333380) (lf 1130500274902138922) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1007715) (lf 6494001601647080685604) (lf 1007715) (lf 1007715)) (lf 9060384808)) (node (node (lf 88255274378863047984037892) (lf 981884780365381686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130305886822541) (lf 936830091722391560) (lf 130305886822541) (lf 130305886822541)) (node (lf 3252619) (lf 7453367408067613327408) (lf 3252619) (lf 3252619)) (lf 119855827861562)))) (node (node (node (node (lf 548899) (lf 126452897726536) (lf 548899) (lf 548899)) (node (lf 1035927981061849222) (lf 112157300195386) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 792723697592205320) (lf 16040730831) (lf 16040730831)) (node (lf 3211535) (lf 1044946176573243466) (lf 3211535) (lf 3211535))) (node (node (lf 112710479126669) (lf 426008) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416605737) (lf 17046683744) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241755165) (lf 828743704692031500) (lf 6241755165) (lf 6241755165)) (lf 3440961)) (node (node (lf 46731190542357) (lf 5637570600) (lf 46731190542357) (lf 46731190542357)) (node (lf 96114251527134608588390430) (lf 1130496975025029142) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 130857454854370) (lf 8560226080294565445652) (lf 130857454854370) (lf 130857454854370)) (lf 3441021)) (node (node (lf 6375596059) (lf 139649520484396) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 1130534360165761072) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248886969) (lf 765703200816054310) (lf 17248886969) (lf 17248886969)) (lf 918828891312324652))) (node (node (node (lf 1597603) (lf 119856096346202) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 12885590080) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912791199888) (lf 1044926379994693640) (lf 114912791199888) (lf 114912791199888)) (lf 3162395)) (node (node (lf 253959) (lf 688152) (lf 253959) (lf 253959)) (node (lf 3959873587) (lf 138003608412254) (lf 3959873587) (lf 3959873587)) (node (lf 1144036915530023070) (lf 6493992581253686394892) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293515)) (node (node (lf 10256632915856673923078) (lf 125351037141032) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12953575609) (lf 1130511268944838682) (lf 12953575609) (lf 12953575609)) (node (lf 109412288176133265261609002) (lf 909828289865531414) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 94567328481304)) (node (node (lf 10604478608) (lf 119853881704500) (lf 10604478608) (lf 10604478608)) (node (lf 99740291233317385788735498) (lf 1130525565414785092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056429) (lf 7453340380972290916390) (lf 2056429) (lf 2056429)) (lf 119852807651339))) (node (node (node (lf 13221666949) (lf 15436177510) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416781) (lf 15435874376) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308438262509764628) (lf 12348604424) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3326247)) (node (node (lf 1140957193) (lf 774704901304713244) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 138003608223752) (lf 105015777091751) (lf 105015777091751)) (node (lf 107598678076773038304280644) (lf 7674755338759085572108) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211615)) (node (node (lf 85232590831888008332066826) (lf 11543150636) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 1130525563267301412) (lf 13624713411) (lf 13624713411)) (node (lf 61030076833839) (lf 7453277323980437848090) (lf 61030076833839) (lf 61030076833839)) (lf 85767544340491)) (node (node (lf 15235063971) (lf 1035927976698921014) (lf 15235063971) (lf 15235063971)) (node (lf 100344827939109294114947084) (lf 855760899175186440) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773386943) (lf 1071950177185087530) (lf 140203773386943) (lf 140203773386943)) (lf 1026920779659116598))) (node (node (node (lf 79791760605869320014209030) (lf 5637472280) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707655931444491223180) (lf 139646433312852) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410684874907) (lf 122052099489800) (lf 120410684874907) (lf 120410684874907)) (lf 3522869)) (node (node (lf 3422773267) (lf 10469670940) (lf 3422773267) (lf 3422773267)) (node (lf 11585104751532957909034) (lf 1130485979774369812) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892455) (lf 7453250299084138692628) (lf 1892455) (lf 1892455)) (lf 3359083)) (node (node (lf 10537361549) (lf 11543314476) (lf 10537361549) (lf 10537361549)) (node (lf 112163408068740) (lf 138000118366250) (lf 112163408068740) (lf 112163408068740)) (node (lf 811059) (lf 8560036937906308562980) (lf 811059) (lf 811059)) (lf 125353654517800)) (node (node (lf 125355869642914) (lf 119858981978166) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854109071898132620) (lf 101165136265224) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3350935) (lf 7674755358550294872112) (lf 3350935) (lf 3350935)) (lf 126453166161978)))) (node (node (node (node (lf 1204357) (lf 112159514853452) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 1035947767908483130) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978771065200842) (lf 909817289648668680) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 3326223) (lf 936853181466984510) (lf 3326223) (lf 3326223))) (node (node (lf 112711552966797) (lf 119852807700504) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215841098488869093392) (lf 139653412798566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1826911) (lf 7453151215494289850380) (lf 1826911) (lf 1826911)) (lf 3178821)) (node (node (lf 83417800140907063963435012) (lf 139646432870440) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 140200551833759) (lf 137998776188950) (lf 140200551833759) (lf 140200551833759)) (node (lf 130857387704486) (lf 828752501456273430) (lf 130857387704486) (lf 130857387704486)) (lf 3359103)) (node (node (lf 1302683) (lf 100062672109620) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 114361558278224) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056315) (lf 792724798580326438) (lf 2056315) (lf 2056315)) (lf 11543085067))) (node (node (node (lf 1409359877) (lf 1144034161180262490) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 125357211287616) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 855777391849848840) (lf 1728595) (lf 1728595)) (lf 3293467)) (node (node (lf 81605370723245044590002182) (lf 139646433230872) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1387172460461703188) (lf 137998775795720) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1859683) (lf 747674508655378444) (lf 1859683) (lf 1859683)) (lf 3244369)) (node (node (lf 819742003734659206) (lf 14630469672) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559225) (lf 1130525562596212762) (lf 12953559225) (lf 12953559225)) (node (lf 7315742821) (lf 909809593067552790) (lf 7315742821) (lf 7315742821)) (lf 9328721944)) (node (node (lf 12886179984) (lf 786484) (lf 12886179984) (lf 12886179984)) (node (lf 981897982156300426) (lf 138003608223814) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2105565) (lf 1071947978161831974) (lf 2105565) (lf 2105565)) (lf 425995))) (node (node (node (lf 188423) (lf 1138794) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 119860458373196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14899888278) (lf 127555697704968) (lf 14899888278) (lf 14899888278)) (lf 3260715)) (node (node (lf 5435957257) (lf 819740897712701468) (lf 5435957257) (lf 5435957257)) (node (lf 100617327796375) (lf 1130488178260787212) (lf 100617327796375) (lf 100617327796375)) (node (lf 107598678076773038304034852) (lf 7453160227091591118868) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342687)) (node (node (lf 711654513434574986) (lf 8412535047308448284716) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 1130500274633703462) (lf 15235375299) (lf 15235375299)) (node (lf 140203773452495) (lf 936849887898239002) (lf 140203773452495) (lf 140203773452495)) (lf 9060122664)) (node (node (lf 12013887651) (lf 7527136373262611120182) (lf 12013887651) (lf 12013887651)) (node (lf 130305886871749) (lf 738671705165299720) (lf 130305886871749) (lf 130305886871749)) (node (lf 2105599) (lf 8781559999676346351658) (lf 2105599) (lf 2105599)) (lf 12214919222))) (node (node (node (lf 352267) (lf 327704) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (node (lf 9224362949183415074970) (lf 999910174259494920) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391803)) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (node (lf 12953559213) (lf 1130496974890811412) (lf 12953559213) (lf 12953559213)) (node (lf 61029808365639) (lf 8560081965106489327636) (lf 61029808365639) (lf 61029808365639)) (lf 3309935)) (node (node (lf 103914386186381) (lf 1026915279752036396) (lf 103914386186381) (lf 103914386186381)) (node (lf 125358017388676) (lf 1130517867088445482) (lf 125358017388676) (lf 125358017388676)) (node (lf 2056403) (lf 828759099465662500) (lf 2056403) (lf 2056403)) (lf 9329000488)) (node (node (lf 125355869642884) (lf 1026920777712959542) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465227) (lf 936831191234035720) (lf 5436465227) (lf 5436465227)) (node (lf 3178761) (lf 909831590682116158) (lf 3178761) (lf 3178761)) (lf 139647037456442))))) (node (node (node (node (node (lf 548869) (lf 1035933476740448320) (lf 548869) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1144014369366818870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 101165404733448) (lf 6375989323) (lf 6375989323)) (node (lf 3326217) (lf 1044942878038360132) (lf 3326217) (lf 3326217))) (node (node (lf 1663115) (lf 94565113888792) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (node (lf 6241869901) (lf 1071984262045827080) (lf 6241869901) (lf 6241869901)) (lf 3211583)) (node (node (lf 12013756563) (lf 981879282806915112) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956091) (lf 137998641971220) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 7453340371076686266388) (lf 61029808136231) (lf 61029808136231)) (lf 3252619)) (node (node (lf 12684861581) (lf 11543511084) (lf 12684861581) (lf 12684861581)) (node (lf 12027628456416746422278) (lf 1130507971886301232) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 137454121795762) (lf 101166076182564) (lf 137454121795762) (lf 137454121795762)) (lf 139647305891880))) (node (node (node (lf 1335431) (lf 119856096297044) (lf 1335431) (lf 1335431)) (node (lf 26940786647049) (lf 126450951569466) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750363153) (lf 101166210138120) (lf 53331750363153) (lf 53331750363153)) (node (lf 3277079) (lf 8560226106682844512324) (lf 3277079) (lf 3277079))) (node (node (lf 7527046286980775231620) (lf 12885426200) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 137999716098084) (lf 105564995944592) (lf 105564995944592)) (node (lf 12913153249393756454942) (lf 7453160222693544607756) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3293511)) (node (node (lf 10000416900) (lf 126450682773544) (lf 10000416900) (lf 10000416900)) (node (lf 139650796011678) (lf 1130493676758532122) (lf 139650796011678) (lf 139650796011678)) (node (lf 1621353597059530792) (lf 7453250300183650320406) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 9059893259)) (node (node (lf 12819095707) (lf 589876) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 138001460543550) (lf 1663051) (lf 1663051)) (node (lf 2089211) (lf 882806693175001126) (lf 2089211) (lf 2089211)) (lf 105557411659787))) (node (node (node (lf 4630618117) (lf 1035953267681312868) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 855780690384781320) (lf 1728707) (lf 1728707)) (lf 3490077)) (node (node (lf 1302667) (lf 17046683672) (lf 1302667) (lf 1302667)) (node (lf 34638307581975) (lf 138000520839176) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 7453277316283856453644) (lf 15504023779) (lf 15504023779)) (lf 3473749)) (node (node (lf 32437673631771) (lf 15435874344) (lf 32437673631771) (lf 32437673631771)) (node (lf 17248559281) (lf 792723702625468452) (lf 17248559281) (lf 17248559281)) (node (lf 7315497005) (lf 6493992588950267789338) (lf 7315497005) (lf 7315497005)) (lf 119852807421963)) (node (node (lf 3422871587) (lf 139646433312820) (lf 3422871587) (lf 3422871587)) (node (lf 51132727140427) (lf 1130525566220091472) (lf 51132727140427) (lf 51132727140427)) (node (lf 1153058959399813308) (lf 828759099868315690) (lf 1153058959399813308) (lf 1153058959399813308)) (lf 100064618414134))) (node (node (node (lf 22541666230281) (lf 819740897712504856) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125901) (lf 126457528238156) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232909840411) (lf 107756837699592) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 1450129) (lf 819740899725983772) (lf 1450129) (lf 1450129)) (node (lf 855785096552431766) (lf 138001058463756) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 130307766132901) (lf 7231862348601457147924) (lf 130307766132901) (lf 130307766132901)) (lf 3375461)) (node (node (lf 15944730714125) (lf 981879282807029804) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 1130517866820010022) (lf 55531042086981) (lf 55531042086981)) (node (lf 139654017630414) (lf 7674755346455666966554) (lf 139654017630414) (lf 139654017630414)) (lf 105557411561483)) (node (node (lf 55528357437477) (lf 12214403126) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510062301325) (lf 882786895388639240) (lf 121510062301325) (lf 121510062301325)) (node (lf 3195139) (lf 936849889374634032) (lf 3195139) (lf 3195139)) (lf 112159514787898)))) (node (node (node (node (lf 548875) (lf 9060483144) (lf 548875) (lf 548875)) (node (lf 127005875298467) (lf 119852807815226) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1044919782924828680) (lf 7449862223) (lf 7449862223)) (node (lf 3293453) (lf 127555697705030) (lf 3293453) (lf 3293453))) (node (node (lf 81000833945388945089052676) (lf 125351036878872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449600047) (lf 126450951569504) (lf 7449600047) (lf 7449600047)) (node (lf 6510321693) (lf 6124985642184786214924) (lf 6510321693) (lf 6510321693)) (lf 3350935)) (node (node (lf 15944596496403) (lf 1144008871808172072) (lf 15944596496403) (lf 15944596496403)) (node (lf 69823216705567) (lf 1130488178931875862) (lf 69823216705567) (lf 69823216705567)) (node (lf 128108608643239) (lf 936830091722801172) (lf 128108608643239) (lf 128108608643239)) (lf 3375485)) (node (node (lf 1302559) (lf 126455380754476) (lf 1302559) (lf 1302559)) (node (lf 12027736546106338197510) (lf 1130514568956166192) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8523800631) (lf 7453340379872779288612) (lf 8523800631) (lf 8523800631)) (lf 94567328596012))) (node (node (node (lf 1597579) (lf 688139) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 139646433312826) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 909818389160312840) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3424537) (lf 1044957166320730182) (lf 3424537) (lf 3424537))) (node (node (lf 647185) (lf 119852807913496) (lf 647185) (lf 647185)) (node (lf 105564995944592) (lf 16845283398) (lf 105564995944592) (lf 105564995944592)) (node (lf 140202699612367) (lf 7453178237092054122508) (lf 140202699612367) (lf 140202699612367)) (lf 3195211)) (node (node (lf 30238650343447) (lf 12885426216) (lf 30238650343447) (lf 30238650343447)) (node (lf 21475369008) (lf 1130500273828397082) (lf 21475369008) (lf 21475369008)) (node (lf 61030076801067) (lf 855785094336987158) (lf 61030076801067) (lf 61030076801067)) (lf 85763786211339)) (node (node (lf 12953313437) (lf 125351037141044) (lf 12953313437) (lf 12953313437)) (node (lf 99739700883462732043010058) (lf 1130531062570352702) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 893021) (lf 999900283486847014) (lf 893021) (lf 893021)) (lf 9328721972))) (node (node (node (lf 11074117765) (lf 1144039659006836836) (lf 11074117765) (lf 11074117765)) (node (lf 59926403964941) (lf 786504) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544308438262509879316) (lf 1044931877552914440) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3227943)) (node (node (lf 1695903) (lf 85767544438812) (lf 1695903) (lf 1695903)) (node (lf 105015777091763) (lf 16844898312) (lf 105015777091763) (lf 105015777091763)) (node (lf 15504007331) (lf 1044936278015803404) (lf 15504007331) (lf 15504007331)) (lf 3440987)) (node (node (lf 50031738740763) (lf 819749693805723692) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033730115) (lf 137999715713060) (lf 5033730115) (lf 5033730115)) (node (lf 130307430383788) (lf 7453232287984164061210) (lf 130307430383788) (lf 130307430383788)) (lf 1105944)) (node (node (lf 11208532131) (lf 100061195747382) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162629) (lf 666609712007053320) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438225983) (lf 7453340383171314171946) (lf 69826438225983) (lf 69826438225983)) (lf 100064886947894))) (node (node (node (lf 79791760533807327459983364) (lf 94560953106456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 15301640276) (lf 130303739076749) (lf 130303739076749)) (node (lf 104576584816600607743361050) (lf 1071964470836232200) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3424565)) (node (node (lf 1543675923) (lf 981870486714220572) (lf 1543675923) (lf 1543675923)) (node (lf 34638576115739) (lf 1130517865075179532) (lf 34638576115739) (lf 34638576115739)) (node (lf 1062977070778040484) (lf 828753600833699860) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3539301)) (node (node (lf 10478164980977407000588) (lf 864785693569187884) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840311491) (lf 138001058709546) (lf 125907840311491) (lf 125907840311491)) (node (lf 1007699) (lf 828753601907441700) (lf 1007699) (lf 1007699)) (lf 9328820264)) (node (node (lf 125905692565667) (lf 12214501430) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898132676) (lf 1044916484389896200) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3260675) (lf 909823886718713904) (lf 3260675) (lf 3260675)) (lf 119852807700491)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126453166161992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052375686) (lf 13690830906) (lf 126456052375686) (lf 126456052375686)) (node (lf 14966972619) (lf 101166075904008) (lf 14966972619) (lf 14966972619)) (node (lf 3244303) (lf 999913478834339920) (lf 3244303) (lf 3244303))) (node (node (lf 112711552868493) (lf 100061195714584) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055115281) (lf 15301689444) (lf 26941055115281) (lf 26941055115281)) (node (lf 14832853197) (lf 7010429357724455305228) (lf 14832853197) (lf 14832853197)) (lf 3506497)) (node (node (lf 46732801155093) (lf 6442876968) (lf 46732801155093) (lf 46732801155093)) (node (lf 96114251522628260181950494) (lf 1130500273559961622) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1071984270166999206) (lf 828747003898052630) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3473789)) (node (node (lf 4228112407) (lf 100061195714612) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874311) (lf 138001461477438) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105529) (lf 7453250308979743342630) (lf 2105529) (lf 2105529)) (lf 94567328809004))) (node (node (node (lf 7158066364012550996100) (lf 119856096428122) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 119859653066816) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912791199888) (lf 1071947978161569800) (lf 114912791199888) (lf 114912791199888)) (lf 3195163)) (node (node (lf 385055) (lf 14630469656) (lf 385055) (lf 385055)) (node (lf 12282388643) (lf 138004682154094) (lf 12282388643) (lf 12282388643)) (node (lf 1585320401457348688) (lf 828752500785184780) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3342667)) (node (node (lf 10256632915856606773254) (lf 688168) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575601) (lf 137999044624410) (lf 12953575601) (lf 12953575601)) (node (lf 109412288167125515646877738) (lf 936849887629803542) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 100064886702104)) (node (node (lf 12886196380) (lf 14630469684) (lf 12886196380) (lf 12886196380)) (node (lf 120410416455883) (lf 1130534361507938372) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056413) (lf 909818389160575014) (lf 2056413) (lf 2056413)) (lf 125351036878859))) (node (node (node (lf 13221798021) (lf 1144040757645852683) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 868424) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1827027) (lf 111063023042568) (lf 1827027) (lf 1827027)) (lf 3162411)) (node (node (lf 3288473613) (lf 774704903452196892) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 138004279394312) (lf 105015777091735) (lf 105015777091735)) (node (lf 107598678076773038304280612) (lf 8191264172823892541452) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3244383)) (node (node (lf 85232590957989897477251082) (lf 1144008871808237612) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 1044925281758674980) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291535) (lf 882806692369694746) (lf 69826438291535) (lf 69826438291535)) (lf 10469212171)) (node (node (lf 11476983971) (lf 100062672142390) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082885) (lf 76970511663112) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153061709118554334) (lf 7674755355251759988778) (lf 1153061709118554334) (lf 1153061709118554334)) (lf 100064618692662))) (node (node (node (lf 1138699) (lf 119852807553048) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 17046683732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9224371956933029675210) (lf 127550328717320) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359031)) (node (node (lf 5570256915) (lf 119857237147676) (lf 5570256915) (lf 5570256915)) (node (lf 11585104751532957909018) (lf 1130488178797658132) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 61029942616135) (lf 8560054943508725055508) (lf 61029942616135) (lf 61029942616135)) (lf 3457387)) (node (node (lf 12684861595) (lf 8412634126500250615852) (lf 12684861595) (lf 12684861595)) (node (lf 1026932878448541828) (lf 909820591069544490) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 679987) (lf 6494019616045590200356) (lf 679987) (lf 679987)) (lf 126452897726504)) (node (node (lf 1026915284114751620) (lf 9371927874227233570870) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8707854107422429315212) (lf 882787994900283400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3449251) (lf 8560199074089963962416) (lf 3449251) (lf 3449251)) (lf 9329000506)))) (node (node (node (node (lf 1335429) (lf 112159514951756) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 119853881704506) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712209) (lf 936838887815544840) (lf 1712209) (lf 1712209)) (node (lf 3195157) (lf 1044939574134489150) (lf 3195157) (lf 3195157))) (node (node (lf 6346382602072256233604) (lf 7114014744) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215908654132681342992) (lf 17046683754) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 69825498701915) (lf 7674512144379207122956) (lf 69825498701915) (lf 69825498701915)) (lf 3162439)) (node (node (lf 83418980732527781374738436) (lf 981884780365135912) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105565935550622) (lf 1130514567211335702) (lf 105565935550622) (lf 105565935550622)) (node (lf 1908841) (lf 7453223278585886048278) (lf 1908841) (lf 1908841)) (lf 3383707)) (node (node (lf 1302679) (lf 7114014772) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 138002669437008) (lf 44535120437257) (lf 44535120437257)) (node (lf 1040507) (lf 7453277330577507614758) (lf 1040507) (lf 1040507)) (lf 11543863340))) (node (node (node (lf 2483101701) (lf 1144034160575987723) (lf 2483101701) (lf 2483101701)) (node (lf 94569476931722) (lf 126456722931776) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107603027) (lf 882798990016725000) (lf 6107603027) (lf 6107603027)) (lf 3326235)) (node (node (lf 1187979) (lf 15301640216) (lf 1187979) (lf 1187979)) (node (lf 11363716796102272647188) (lf 137999044263944) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 7181475939) (lf 7453232280287582666764) (lf 7181475939) (lf 7181475939)) (lf 3342673)) (node (node (lf 13745439023113) (lf 1144034160575987752) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953559217) (lf 1130531060154433562) (lf 12953559217) (lf 12953559217)) (node (lf 7315742797) (lf 936831191234428950) (lf 7315742797) (lf 7315742797)) (lf 112159514787864)) (node (node (lf 1335331) (lf 15301640244) (lf 1335331) (lf 1335331)) (node (lf 981896882577490058) (lf 138004682096710) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2105533) (lf 8191264187117543702566) (lf 2105533) (lf 2105533)) (lf 1138740))) (node (node (node (lf 319495) (lf 139647037456490) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 13690994764) (lf 130304007577771) (lf 130304007577771)) (node (lf 1794139) (lf 130854232637448) (lf 1794139) (lf 1794139)) (lf 3309867)) (node (node (lf 5436219409) (lf 981870486713958428) (lf 5436219409) (lf 5436219409)) (node (lf 105015642742935) (lf 1130493675819008012) (lf 105015642742935) (lf 105015642742935)) (node (lf 128108474425541) (lf 7453178241490100633620) (lf 128108474425541) (lf 128108474425541)) (lf 3408225)) (node (node (lf 981871590655615114) (lf 100067101294636) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 138001058676774) (lf 1613893) (lf 1613893)) (node (lf 139654017630414) (lf 7453340374375221149722) (lf 139654017630414) (lf 139654017630414)) (lf 9328558120)) (node (node (lf 15235113123) (lf 8043645207327418089526) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 747678904554258440) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249067201) (lf 855785096081817648) (lf 17249067201) (lf 17249067201)) (lf 12214951990))) (node (node (node (lf 614411) (lf 94561490010136) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1035947768177016922) (lf 3288719399) (lf 3288719399)) (node (lf 9224371956382669815962) (lf 1044946171204288520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3440955)) (node (node (lf 14161191059) (lf 139648446742556) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 1130500273425743892) (lf 12953559197) (lf 12953559197)) (node (lf 61029808365607) (lf 855785094202769428) (lf 61029808365607) (lf 61029808365607)) (lf 3342703)) (node (node (lf 121506572230797) (lf 11543412780) (lf 121506572230797) (lf 121506572230797)) (node (lf 43435608825923) (lf 1130525563669954602) (lf 43435608825923) (lf 43435608825923)) (node (lf 2056371) (lf 7010555471708161441828) (lf 2056371) (lf 2056371)) (lf 1105960)) (node (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 999881586956746760) (lf 5436465223) (lf 5436465223)) (node (lf 3211529) (lf 107764488126532) (lf 3211529) (lf 3211529)) (lf 139646432919563))))))
set_option maxRecDepth 524288 in
private def p28671 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3dc606d80d715713dbe10d822115813db6128824b16893da62d38f689ed71c1c3004f5380be08847a94f6983560b5c1934f6780ba04ca7b2c53116c93c2602e8f089ec7037c05e4f618576076c17b4f5f8e3e19ea7aec0e903753d6e06d80d71df23a8c55c4f598b52021c1de8aeb07b22eea77bcef70c153d5e32c8ef79dee0a727aac24915bd3d4e01e806c9ea3169c2bf81a11d720b941934f4f96ca141c5dc4f4d8e1a182a749ce9305393d2e1618e989d4f2ca42838b369c6b15e42d88e350e0517ee2fd85d08dcf135c2bc8ea70dcd3d260728f47809e027a7a2c2c3064d3d0e11c8f418c9a3cfe38686589e173c2c3274f3d80be3c7a79dc14f14513ce6309870b0c113cde128829c9e6b16a45408a29029623f2799c03b0be601c410485fd002a179434f83889d4710447514efd881210345dc45f58d5202f42fa861c8be7192c32985e50be617f43538efc9e6317b4797c61701793cb677c82830b523bec5968b75158a10345408a29029e3cae05e86130c2e17942f685fd0d463bf677e80709e5302f41c486171e4f1c1c3514f258ca61b6c3534f2380be01845b14a9b80fa0a0c2d48f2308062a6c5408a29046a0a7433185e50c26192c05e8f1f029e2ca2791cb6717763c7c20686530be61a9c1c64f21837e091278fc1c504113c762838f189d4702042d48ea29e3706040d94f1986a20e3a78bc03104893c5602f82071d3206fc1228b6c9d2f020c74b4ee99182231c2a988c295cf3ba47678ea51d722b9c5b74f118c4a04c25c2c0ed01e63acc5964ae7970a2e8c7748eb91d9e169c0d08323064e0b0c16f8f1115cd3c4e036800302613c4658c824b051201f40328f11032203cc7894f039e06100c5694f1380ba035c125828900fa3c4c78a80d107f63c2278ac5a90b4e031425a8ba1132a260c24f89869e27021c3cd853117353c461948b311d0a3afc00e803102ca07cc5a580d7008a3b9c046829b0c163bde3868664970b3ae45c24eed810e10440684ee980ca3ba40e78eed03423bda782cf0501793c3e38386249e1b1894785c7070c2d3c1630c8f019cb204c277bc0e11dd2020477180651746169c191832701a20ca416f8ed91dee091c77d8f01170a3c1458c4f09817a185c783c5ed0c4a04da782c05d07f615f4781841308b93c0e1418ef9017a186c14f86698be619a2780cb1903222cc277fc191032a2c8a77ec00707113bee03d807d16593be606f80db15a53bde0e78ef5809e07ca774c0811dc601945d185a703420c8c193832905aa0b7c07080d11db23ba477a8b6f16322e145988289032201ec1fd805d1d2a036c5644ef5970a3bd45a54e8f810206047474ef584922dba779c70b0c413bc60f489549d233a442fe4eef80ca3bb616a82109dd71bec31d4ee98b4e0c9c16a8b4b1dcf2e141138ac8924f169c11a892d0aa6249a772c1a1064d3b8e0eb82449dc3169c19982d506413b7e16183291cc13b7613f805f0b4e02f474a8617065217b4190864f0586081a76dc19102613b660ba8ebe9daf179431081329cc30a6c73082069dab1c2c3254ed39d823b3a768c70d0c6d3b3e2dc85b504ee09ec766c08503a20912763c5a90b4e0f7c1ec8bbf176e2f241a683911d8e2f34765c41709693b26385869e9d8f0ffc03081951d8b02f430b8ec38bda1a8c1c346b38c6e17c638686148bd3055431b863b0bd217c430a86b3017a00241d74ec18342169c19b832297473ae45d14ebf8b523af6041815e9d77169c1934e8b8afe018c03282e51d153ae62d381a1066a0c8a75bc0bd0c2e3ad62f6862502653ace0d38e849d6303e409e4eaf8c4e1bec3284ead826201b4755c6210e1617f230fc70d0c3d3aa616a83269d4f1c7c3814ea5810a0902751c3d907793a862f986529d3f0b5c09e4e9d8ca602f42f9861a9d2f16a474b41fd9c8a2f320fac1f5003e07f274dc0831d2d02d605b80b51d3307141034e978202058a74ac29b1d2702f43318e918e16184a747c04d013d3a362058bbe9d17169c06583269d130194743c1cf04211c7603281cf042517ee38e85fb0e1f1c3c2d84e858b5239d6041816283b739d433d41d983b2076c2c34e83891e12e2740c14b02d519b6389866c8bf31b842fc869706591a462fd86909cff074402781f69cfb163c2e84e7b8bf61a441964e798d2219de38f86769cef1b0c38986de8cdf167c2e845f78cde0cb42fb86949ceb1c7c3354e73857a07562d881d50cdd39c615882030595191632286c58e121b12366c6cd0e3e19022ecc5a70bb118c62fc86309cdf1b04736c71f0d9939ae3228e3b8e1219ba268c0310066134221dc57b1c7510c621880c5087539a62ee859a84c3163c18482ca847f0744130823e9ccf03f40914e6581f2048a731c123006207e2730c64b1cbf1c2c33146858e161a1272ec0c5019e06d272dc6a51cb31bec3134e578b121374374c5b10dd20756384871483a7074c0ea85869cab021c56a84170781394e2a6898a837b106c06841b7837a030c0db4e51882610e2727c5a7145d39360738e4b86820ab2724cad108ce2b52723c1a30369390604383551c8139160d18e43882612d2720c3d708220ee271fc5b106561c4438986929c7b126c18085c69c770bfc71cc49b0b8d38de24385a3075614fc23585b10d9a38d638f870e9c67075c11f4e318a82252210cc1d70431) (q (ReplayFast.packedGroup 6 0x3b3627a82129d5b016c75d86db0ca6081c00880051d593aee02d86050c523c4a746c40f1d193ad6785820a93ef16a42d389f7060e2742748c5cf06292d2e37d868a96930ca45a2c247054d2cfe2d38fac8be3005c05e85f10bcd2c4636d865e961f2d247668b6c96072c0c5a0425b83a2096a581c2f1170529d60c9807b14e92be60e8827695ef03e474f4af58d1e1aa2547c333055929ee040825d048129d61888153148b1a344fec6db0c79271e79c80bc936b013c13189a383a207ca4cfc61501791ace17880bd0d66054a4c9cb6d05e22e1a4b7c0851dc5096e042825b0485224e0e78eee8e4b016c06a8724910f04fc5814725811a01bc348cf6b0c1919f607981308cf70bc411b456b8b4e27f20afc2610e42057c74b80830b7215fc2da819d1db23b4c33e82e282bf1a442b58b4b0e423a5c2b586911622020c2d4819d02be05cc57c813f0e4206747d78b451126221c7d4867a8d231c84130869103e63a5c2bf8031039e3acc1744691810616a400e819d02c519f61748ee31c9a09da2e8c307065515ae4a4822703c21c8474b808304c216742d3819d1d0a3b640188a450ad607942e8899312d21a44175896e8ba316e42da824504f115ae130859d0b4e271c4cf89b505d6268c19783070d261a64389869b0cfa1c9417b856b0ba129162bf82e31d823b9a348c30705663c0417b82270d212836389867c940b1bec32e49fd834e0c8a4f9c0c305591c8655f894913e62cbc3908b3093e722647db889904c215fc4f989f986820b8a4f9c89904c215fc4f9834105c127ce13082d91661267635f86118d1e1842462c65f0db6183a452c0e304d20a9a44cc0e70559217e04080e304d23d1a3ebcec1165d19ee2ce85a7118a227c45283071e010c361ca8b3484c30c3442f8261145a1f5c33d8af71d2e06747428af500620b1c44c467b945a098418585a714ea0984516830b0cf6169c08b89c68fb302f4748806e861b0c3442f8261145a1f5c5228a0d12921f6457b819d1d0a00c4581834115fe088444cc21115f51f661308a2d0cf60c342d38a070fae29145068949027e2c641a087d9161e2cbc0cf8221045a04f45948b3f0062116c10a85111f711f6674b819d1d0a2c5c018822104222c4a186c261145a169c503830f061a16a44f987d9148a283455f8e97033a3a1476c8abd01da2ae44fc849f15922b541a084b5158e0fec06b8f0890bf16a444c808301f605cc0b047d78b4e217c18587d6913309845228a0d12922afc5988341165e1c861168599167d19ee2d388990616231233cc06301f20c860cf813c84c32524130832116662e5c1768341133e16e42da8b870e42067476c8b4d04f607944b443218b4e0c847d683351661098633d82610cf2267419a89e2933b2a3c33dcb970cf226745568679129215ec2ce85b505660bdc33d871f0cd60aec0f081e9140a27f233cc2610b3a169c15a867903c229ec1908aad1ec2268a53dca7b151e2e5a73ec1a11d823acc76c8031003a3b3c0f94a8f9d76069c5984a8984723ad432d4a7b866a19e4599872106822e1a390c0830b7216a42da8291033a058c76c8031003a07cc12282768cf33ed42c782b512921674390858d05ee19ec33f86830e3e1c2434d866b0cf21c9415d82cb03d2080c2ce8e7d0af616d453d89bb0b5229fc24f8a8e94f716a453d849f151126ee29484ee8e433ed42ce89b51cfa3e8c39049b58b5226d424f89ba9f471c4c33e8fa29f6b0ad42d389c70b1a169c4a4859d05ee19ec38f866b1f6a2e5c7d68b309f6b15ec2d385b5138e0aec0f081e9153228162cc84ee84c3169c1948321140a2a7c2ce82b505ee19fc38486790cf61c7c3358aad12923ed4130821b0576271273dce7b0cf53eee30d80bc9f672ccc74b8b1a96332c6472fce9716611b0e38986c29c9f163415982bc948b0ca45228fb31c9d195e32b8e5f05353d0e0e28f431d3128365228a0c9f732d042e78b3c9f6f0ccc5984a458b4e3edc182830b14893ede2d38a07060e278a7dacfa30d230cac348867a9f670c244eb455f9e3e13d42af4fb185660aea7d7c08304813eb60d383269f5706fc1214fa9845e0d0476c85ed15ca09345a44fa7833a3b6274bc1a51d2d05ee04185a902f53e9604185a9007600f45748b0502f703ec0bd81609f470ad418582f69f4303847474f9f8b4e3e7620a85648eb31d644864e49965a14c459c475985221d645738eb91c911d6675c8f9d0eb239265af82211591241e7248abe8eb33a940d0857f0b4e0c9c75c8f9d05ca3a5c77d8f9306460ca42d4890f1206241c3ac856507f6106420a841b094a3a5406f8bc71782119c59d44a5829e129459e4f9d8b4e068419382df0afa3e6e22e8f998b4e3e5e20d85649f2b10540684f9384fa09fc5ad4b8580ba2dfc5c28199026d3e461a880169f1f3e0c1934f8d844e2d0a7c5c5a70ac93e2607d8eb29f0f073c0f94f018b1a3c0274fc06303563a7a7c2c5a70ac13e0e06785649e030acc7b045579e02017c30c8651017a155c1064f6d817a17c432c4f558e16195a2f6cf6d1eaa2b8a2f2c05f050602f430b85ed0c9e184c2f286631f053b760428241048a091c0df8edc9f07169c74c82c306423e0619482a09eff0714283820c9efb017c74c820b0a0e2dd27bdc0bd1ef33c2c74c4f778e0e193a7bacb1515fa2b147b9c13f0261) (ReplayFast.packedGroup 6 0x2d6404e88fe96b32bbc5708aeb15be0e64283821d1e551ff62e780a51d1a01ec0ca83031f7e016c05e86170e0e1a8c309870b0c1216a4230857b0a3a021c2d38b7516b6141c515814b202e2df47f9841100763f94047452f810e01ec7e685a9170609041228247006a07441df8b5907863b1c01f809115e5118680e80a508ce2f1423084651d1a065403d8fcd00b640845bd828920561ff45d48f91017a185430b86190e1a1c1c37d86590c9e1a2c811852e9f23036c7c847fd96f6169c17885cf10021ff4816c0e901a140ae0528467178a40845bd82891d1a065403d805b018a40ac05e80db171e0ab41a08b9aa05702942338bc520422dec1448fcd0b4e185c383864f20522ea419383230586407c8118b64a053186437d868b018a2f14144819505e2173c1899027865206ea810c0a508ce2f14746819500f6408406d80d5171e29ec57650258442179280ec467178203740528bc508c21194746819500f6016c8108b7b051202f430a86170c321c3438386fb0cb2193c345852f203a2ea4811cec115cd3ed62e78a308a5f0a247e685a716ca14bc5d4832706460b0c80f452f96ca07141448ab1032a01ec2ce82f10b9e08dc11e83170a8214bc7da502180b60214771824516ca06fc0e8828d16a208747a78e9ca03f016c74c822117360ccc5c7501d978a0bc480dc5cf0b4e28c2052d00d014940567b5865a814b3e7c2d380a50ac905361fe805b06a205327bdc05b029b0e641c440a5814a2f0c5e380c9177a0d441cc9015175a05345bf8f7b2027404c77f500f9d32402c2f94f7b8b4e0e640528bc306a20ff402d8f7b201d2e861998ba09ef72f0c1fe80dd00f6016c35187070c2e02f413e9010829b3f342d3832705862f1c06e807b00b63b8c1228b69037e07445aa821d007e01c42fe870b0bc6005c0a68f7aa02b02945de839906a203241fe80dd00f6016c2d381931ffa2dfc14380bd0c2e1c1c351900f8712402e27a85609ffb016c771824516d207441458ffd16a9402606d80d515c93fee06d840b09f63f2a7f6cffb01793f5e35d842a814b169c2b280a508ce15f420c900b08b93e467608b8e814b169c7ce80a482a302141228027201102962d3900f1f220a1c80a8467032a054403d805b0b4e3fb45e080f301ba100405e86130c2a185c385870d0e0e1aec31b86590d46054c80d8bc10802037406480cd018a2ee41cc8ecd014a08da7c8c467032a01ec2d48f911fae021c20c8029078140562d38f9d202940262dc85b5010a090412280d103a2402280ac06302a2169c7eb8287201e119c0ca807b00b6169c5e080dd080202f430b87070d46405480dc56909ea2ee480cc401202f016c1cc838ca02b01ec2338bc101ba065402d8401017a185c38386a30c2a1c3432c86370c261c2c35d8063019203145dc83991d9a08dc05281532007004c1c34ecd80b606fc00a81c507123b345b240a582ca16dc2da82472006027c052805107dd400e5e084010b6e169c2da83f515da022c50c849f08513f5e233819500f63e44803900316e93e465e084011ffe2ee20a8c14f02a23f5c7c88bad1d722e82802c02901a13f5e8068fd708ce2ea475c8b9a9faf119c2d482f1200a009c0118029019a09147eb50139ed22e827bdcbc700f60ff48098b7f050a3dea809cbc707fa01ec76e90119d822e4a7c8c07b0b4e0bc45bf80851dc6401c1228b69178606fc0e8828b16aa00fc7c88f9d178d3e4602d80dd07fa02f430a870d0bce3e445de500f88321592806c4191f15402e5d48f691735401623382f1200a2dd48038bb8a013039413d5007810a091401a85a908320f02802c2f1029e3e7c801c40b08ce01ec7e685b70b5216d47ff808708320ef41e0835507f2400607080d09fff016c5bd8bc1010a3b8c06e824507322d940e8828b16a23ff605e821d007e3fee30b8f6b00e13fe67c58bbe9fef2bc47518bc69feb2bcc7518bc89f8b2eb45d58ae908ce3f127f9cb7f15c62df42338ea316f53fc65928bb101e60bc40ac4fef9dc22dba30ec61d01793f4624482f10b3a169c298846708d23f3c517823b047a0ec455a85cb1fa13fb65918467163d3fae38385ea9fd33b4c5b8828917612e961e08fdb06aa2e927f3c5cf09513f961e183bc9fc704fc0994fe1842e0a9c161832906212d2602d80bd0c321bec34586170e0e1a8c30a870d0cb20e541a6838909ea084c10b81bf058608dc5a483109fbf057c7eece4916810ed629883b49da70a1c7694fdb8c2e1c1c351834b006a016c1ca8ecd07113f6616182109faf0f045bd4fd59dc22e827e9cf6b0d793f460e681cb0a8e38d27e7c28705e2004c00a8159075a08f27e6c57d033e068c22e4fcb845a0e6c795c05b1e553f262fa838c861b0d2c1aa830d070d3c463838f109dfb3bf45df840517893f1e30980bc9f8b3a8c5d44fc39dce0a045b84fc19df62cb40e28e9c9f7f3efc146828f16c13efe5b5828b17613ef6123829c9f7316a42d38b7116f6173c2338a829f6b0b241628e349d3b3a741044fad8a622dc27d4c1c505e2091c11b4a39893a3e8a4fbc5a90b4e27dc18283091445277e2d485a713be28e41858a089f4715f422e4f6180a6048a79cc05b043a00fc0364f1385e20c42785c0cf1f153b5e76b85fc9ddf2e0c12d8b589dcf0a1c13e8b8682f700ec01e8ae102f62bea769c28f1705))) (q (q (ReplayFast.packedGroup 6 0x2dd45c48085048a08840df820888533e7c7ff425381e602961638f08812702940498253177a10a4496852f175a404c230cbcd09fe0a24206807b00b60714230850712963a72297c92d00f6064c178852e925b035406e8ff68a5f2f34144892d177a103402d80bd0c2e1c1c351852f15e22e4c5aa8b858b4e28c42a98a2c96ab016c05e86170e0e1a8c30a870d0cb23cac1c48fcb044e00541a68bcb16aa08dc5da81cf09d2015c12381f695e324b45e68bbd081a0a2402d80bd0c261c2c30b87070d4614bc03286190df61a2c30a870d0cb21aec7e68aab178e2bc47bd84f50426085c0df82c3047a154c18b4af1810e16a41a58ab5877e17961e1842a8a5f2f345de840d00b62da4283838c885302940498bcd04a62ef4206808700f62dfc7718b69051a141c2978429175a064c2f2452f8a5e094a2f2c0871dc62da44968bbd0bca3cac4a5c221172524b62d48bbd072a0e645da8e41178d17965de80871f9a3ff45558399178d094e0528093179a2f0c12980db01aa2e4c5788ec1175a29ec5bf85058a620bc451644a58a0e289a129c0a501262f345e1840904a62eb42148b7f0a62129427fcb691faa2b9a252c0a501262f342148b7f00f605142d38461172608844a585e5094a24a2230cfcd0b4e2e8419144299f9a016c2d380851dc63a945b48245064e0c8c123828d037e0744161832916aa0874103864b0e16198c14d901084a702940498bcd081201ec02d8193051e02f430a870d0c6e1964357825312de2dfc29882f11fa208f4008815284a702940498bcd081201ec0c9805b051e02f430a870d0cb22da41298b7f0a620bc40e2823c84a7024c5b480a5179a102403d819300b60a3c05e846308d210a45c9822104a510b6283838e84a7021414780bd0c2e1c1c3278ab50b3a3a4c1238243037e074474e820716aa141427f82c504a638d2214c0850c2a1c342f386130e161824049807b00b629ec120824515e2091c0df803b07533b1c04683a90293052400b4093814a1184049842d085224b406a80dd20463f12496c093014a118421684290ffa0a240438e8d032a01ec02d85a9017a184c30b870b0e0e182435d86a3125a2b9c5c38ba709fa2eac5d88fc496e7092c5c2492d814a3a3403d81950126118421684290ffa0a2402d80bd0c2e1c1c35186130e161aec7e68aab125a2dcc27ec08700b613f2496cbab1dc22e7a451c0bd0c261c2c35d86170e0e1a8c04384fd8b520e6421583c3070e0d2c1df4429832a01ec178842901aa03747fa85cf0b4e24b403388a288530a1c11784fd20363a34143805b017a185c38386a30c261c2c35d86090b4e2efc5ca8e87085228c2743c0870b523fd45e48bb1849610445c2cfe51d8d13f6746805b017a186437d868b09fa173c18b831305860ca403285b90b6a0ab40718e8704f20aa227ecfcd15563a3402d80bd0c321bec34586170e0e1a8c309870b0d7601945df8bc908520c5c16184fd09ea085a27ec05b017a185c38386a3203110b6230842d170a036c06a80dd1f8a3b0427e4b858126029421687fd051216a423080871d1a065403d8fcd00b602f430b87070c9e2ec479a8fb5170a10441e0802920593ed6746807b032a1ff4144805b017a185c38386a31f6a141c80c4fb596c23e4675c8b5e9e6b1ff45d38b63204a2e225d8c0a51d1a01ec0ca8093085a1ff4144805b017a185c383864f08c23f345558f3500f60654144805b017a2ec47984f69974e0c8c1998b989e6b2e145dd4bb197622dca798cfcd0b4e11965b0846506452ec630b87070d46141c80b4aab810e16a45554b8585123f3402d85a716ce2eac0e28507064e0b0c1064b739d822e9a216c0a508c2024c0ca807b0b4e0bc47da842c96b30d5407183f8885b10b406a80dd1fe910b65b581c5050e16a42bd851d010e3a3402d80bd0c26185430b86190e161c3438386fb0bfa1aec32c86a30d1608dc2168b9505de092c1aa8af307be0efa216c5a9177e021c7468fcd085a10a45e48aab882203ac47fd005078110a602d8399085110b62d38a2b062e080c4964429810e16a424f838708520d2c1e183be81273f342d3857d012610b44b78b710e0b0c9c16f845c885b1c1405280930ffa11847e685a70a5e10b47df8283051a0c8c5ae846586662d7a216c5a9010e091401a83bf07860f0420881d10482091c2bd851d1d1a065403d805b017a184c38586090d763b1c5ac83df013a119424f8f35085a2d9c2838bba8ffb2e8c5d84705812611840528e8d032a01ec02d8b8316b62dc4146852f1e6218947e685a7064e0b0c5c28b151ed22dba27ed0091d462e42232c5b70b4e16d41fc809d1f22169c47f42ef80b62dac5df8b95176e0884020839500e1024e2308087014a3a340ca807b00b616a4297809300ca25bc5ba8ed3017a0bbc720841116e63f6c1e042ef88ca119c4b78b830b9e169c518896f16fa0e64746807b032a016c76980bd0c2e1c1c35186130e161aec5c185cf155616742d382ef202e13f428185790e0a1c0437b8a9f085614fc29b452f810e3f3406980db01aa03747f98245004e03442088b9114f62bba049c0a506063efc2d48461010e3a340ca807b00b6169c05e86130e16182429785cf0ffa0904122803503a20f041df841101263e460a58a309d8f00ec04840938786091c02d80bd0c261c2c30485a70126) (ReplayFast.packedGroup 6 0x16c1c3801302aa18460b281b4885310640c980c907320ffc03d805b039602f4143828b08522d6c1a88a7b04820e1c57082470d520f2c3088ec68397016c30a86170e1a1c1c31b86a3070e05260c9809300f6004c1a8815905e210a2049c0930396052406d80dd153e3b045544aad9f161ff2231c57b0b4e2d8c2318b888293024c2d485a71f9a052425a4a9f8b52169c7228baa95370b7c19345fb8b52169c7228ec11755140e2d48465810e0f021e4ce8b01a105260e580930af6169c20d87fd02922e9c1e48b8915ce2d8c231c51d0442251c4a4855312990f267e685a703963da40a4c1cb0126106c3fe84130af605245d583c917222b9c5b3851d0a0e08844a343c99f9a169c0e58093082605245d5832306662e7a0a4c1cb0126106c3fe841707f6127403d805b0b3a169c1cc81490512119454d8ae717522ab42318531145a2a7c0a780bd0c26185c38587070d761a8c215814d0792140c2fd4a9b8126106c209846503961ff40a482890732105c1fd807b028a016c2bd851d153614c45cd80bd029e28b254dc05b171e2d947a7822115352e6e30b87070d4628be1cc805b145d11960e58093082e119471b8ba91dc22e6a71bce3708ca072c049841b0ffa0524144839907f60314066807b00b60d442988e87042606fc11e8ec30cb53a1e27a814d0d420aac38682470cb208ea71bc093082e072c71b8ec1175138de1fd807b0396024c20d87fd02920a2402d814f15bf02f430b87070d460e64517c351070d11960e580930292105c7e685a7145e11945d4832306662e6a232c093083615ec28e81cb0ffa3f342d38531144e141c2324a2f8396024c20d87fd02920a2420b83fb00f63f3402d85a7029e02f430b87070d46193c79881c50a0e05341068f4517510526049841b03960524517896f15ce2dc2517c0930836104c0a4839903961ff420b83fb019205142bd851d142609041238a19029e2e145144a19942a01ec02d8adf171e2d941108e92942b0a0c1468b5c9427016c5b68b5b0442141c7964149839605244b78fef16e105260e5809308361ff420b84130af614740a48fd11426285453d8ec116e128560e58ec115d1284e2db85b501120f2c1fa85a7142a28642a98a128293072c1fd807b1f9a169c0a7814b145e07340a48a7b16e20c8c1998b6e8293072c049841b0ffa105c1fd8ae302922b82517c1cb0126106c3fe841707f62dec5b28149851a05220e6c03b06a20f2c047860d0e0e1a8c74341cb812616a42d381cd01ba072c5174bb188262eea0e5c0931f9a16a42d381cb09692ac603280d08397024c20b81ca955316a42d38e4517212a9e2d485a71c8a2a8e5778a7b16f924a65c18a7b15e5072e0e680dd01aa036c057809300b6104c78e8bc117222bbc1a88a7b16fa0bc429881cb0e1a1a841c380691251072e31b86590d5e072a517ce45177507362d480930b4e3f3476581cc8b97094c22d8b1c839b024c0e684698b52169c7e683fb096907365d88287032601ec02d80bd0c2a1c3431b86590d5e073423481cb177111a60e684690125094e0c9807b04a511a67fc835388362efa0e6c0931f9a16a42d384b517620a1c03d819300b602f430a870d0c6e19643578f9703962ac455480650c2e1c1c35186130e161aec1788093093a104c5e083991d9a08f45c2838908560d4c71b41cb85e20a1c0c9807b0b3a169c23484631f9e14c41d8823d0fee08ec51783c30a8e00440e181cd0396091c2e5815302ca022c71a8aa3154e013c0534aa99f2e15445d8828700f6064c02d80bd0c2a1c3435786590c6e0bc42bd851d15523f467a78a28955315442bd851d05e20a1c0c9807b0b3a11a42318fcf0a620ec411e8a270476151c0e281cd0396140c5548e349f2f024c2d38fd11f2e2f127e8cbb1050e01ec0c9805b017a185c38386a30c2a1c3432c863701263f3c7438fcd0b52169c25a8f1d8826106c5e44e8780b63c725d8c0931762105c7e24bb181263e6477e8bb1051e064c049807b00b602f430b87070d463a1c4b78b7b16ea3cd64b7805b06a23cd47e2cfcd1f6b16a42d384b49e6b104c5be8f1d87320e1a743cbb1051e064c5da81491d0e064c03d8b63051e016c05e80850482091c309870b0cc60a3c5c48eef84420a72743c28f00f6064c02d80bd0c2e1c1c32786a315be2d947a78b8f0442082400a838e95bf01ec02d80bd06a20ea4216c0850c2a1c342f3807b00b6091400f8031037e07445a1803f002e03c40938afa87530d4402d80bd0c2e1c1c351842c8293021403d805b017a096c53d8241048a091c0df81491772185438685e70c261c2c304807b00b62d3c575803f0751052603d805b017a185438685e70c261c2c3048adf007e2f2c5b28ae106a205225e5c05b0a0e087474e4adf8c2a1c342f386130e16182403d805b16a22b7c1a8803b029305240464bb5851e01ec0c9805b017a185c38386a316f62d6c5ba805b1e392ec60498f990b52169c5e28bb107fa39145e44bb19706021477183031f7e064c03d805b017a185c38386a3177e2e867e685a90b4e0d445d083991c862f225d0c05b070d2d5630b87070c9e2e0c0428ee316d60c0c7df8fcd00b63bbc10e81c1048a081c013803105860b1c09e8b2495e30b1c756494b92962ee41fe8f9f1775252e20283ff1f3e2f02496c28105162d7227fc05b16c6)) (q (ReplayFast.packedGroup 6 0x2ea224ac07b00b602f430a870d0d5e196431b80c5028e05a403280931f9a16a42ce85a716aa0bc450f8a23169205640ab85cf0b9a2edc009801101ee03d455b8bc91c8208dc81485410a6612541d741cd80f616a42ce85a7083210545e08bab15662df41a8828705e202f450f8a230c2a14b429985cd0e1a18dc35781591d86055a0a3c16900ca024c03d8fcd0b521a2c42081931d82039c0688081010e1fc45d38ae91752051c0e648419d821a2c5d28841179b3f342d485a7096a2ef25cbc531177121065d28b9710822e9a5d2c68b02d225bc03d8fcd00b616a42d38ba51f163fa405e8bc3096a2eb25e1c6150e1a1abc0b4896f1f9a16a42d384b50a5f024c03d8bcd16fe14bc1da8bc2974b1a2c0b4896f00ca024c03d805b0b522e5c7f480bd0c2a1c34357884116e21ff41da8ba9010e2e92420c68b02d225bc0328093028a3f342d485a701ce03443f888410b9e2c0a5cbcf8b0d173b0434543b586a20ed2230c46116fd2c6e20d845c8d171a2c5d3816912de1a2c04985a9141f2dd41788a208d173ad40b4809300f6016c1cc868b0326064477087fd1636105c5d483511e5a1ac438386a3172d1a2e0b4896f1d6a3fa4049807b00b602f450786150e1a1abc3458bad0ffa105c5d483511e591a2e0b4896f1d6a3fa403d805b017a186437d868b0c2e1c1c35186150e1a196431b8a0f018a01940498f2105e2056400980111ef608dc27a82471fc13c864b78b7f082e185c38386a312de3cd45bd4a0f87323ad40b4807b00b602f430b87070d46283c51c8b979e422e5a507c07b00b602f41cc80930b522d541788a0e96ab186437d86d901263f9c5aa4f2180ca0b6410b84f507193ad60b4896f012601ec02d85a90b3a169c20d84191dc23ad45d38aaf16ea2ef45dc82f1050e287c51180bd0a5a14cc2e686150e1a18dc32c86af02ae05647e78ec39d860eba770c193032a2eb275ac07b00b63b8405e8eb51e420a1c5cb4f2182d225bc75a8b6e9dc33ad420c839903962e5a75ac0c51c95052680586170e0e1a8c30a870d0c6e05347bd81491751172e75a80bc82d33b040b44429850a3a620b4c169012610a47c585cb174d38d65d48ee101a1125624a8e349dc316a40428fad106d172e3fe8b610b5215ec2e54429885205a45d58b61012616a42bd8415174e147428087fc82d3024c0b48469107a3a345e6840d1e9d20f61fd8f8a82d305a42148fc5012616a42bd841308363c745d88b670b97147428041698852024c7e685a90b4e172c7c5816916d22d9c5b585cf01d620f45a7c84101a105a60c9807b00b6172c7c58fbf017a3efc04985a90af614747a781690a03141c54041698c2a1c3432c86370326024c03d85a90b3a169c5e68ab716aa0bc40e28a1f1446055c0ac8237143a173407880f701ea091c2a085011c6a2c340b48fa115e5172e21485cb1f7e2d3c0c9807b00b602f430c86fb0db2024c2bd851d1dc2064c03d805b017a185c383864f0192024c2d485a71e56141c50e8a8305e20c2c2e78b7f1e420832795c19300f6016c05e86150e1a1abc32c863701263f342d4859d0b4e2f3455b8bc916aa104481482f11f9e287c765ca2302ae05641d7852d0a661734761c49501ee03d471a45cb832610a403d805b083210545e08b6717760d4414580bd0c2e1c1c351838f0b4e402a214ca2f0b962d842148fcd0b52169c25a809300f6106c20b8ba70ffa2ea42838351029a3cb471bc6a1176b1c3435745cb8b9628be1fd83ff08063fe22e5c429145e3e2c7df85ca9767021406845cb9f1601ec0c9805b017a185c38386a315d6172c5b14b51810e0ef2575c05b073238da517c193085201ec02d841b082e3efc05e86170e0e1a8c5758b63145e2d92575c07b0326016c05e86150e1a1abc32c86130e16182420b80c901262d441cc835317722ecc1d983af0a62001c5754b5180f6064c02d80bd0c2a1c3435786590c6e184c38585fd0836105c0498b5117722ecc76183ae96a301ec0c9805b017a185c38386a30c2a1c3431b809316a20bc4801815896a301ec0c9805b017a185c38386a316aa2ed4283825b1e56053410e8b50885310a47658ba69f2f10045de4ecb9d9610a40498f8b1e9d3da607380d09e9f16a42d38bbd177e173c5434f4580b602f4309870b0bfa01c40028e9c9e63039c0da4ecb88523b2c5d343c7878e38d2796c3b5075e2dc41e58a7b15d13b2e214805b01263b2c5a74ee196d23f9c5b54ecd868206ca5a7c0930b52169c5de8b63177e173c51182f116ea096c5a7821d127d3b2e0c983fb019201ec20c8bb916c60a2c05e86130c2a1c2c38686090c6e19643578bb3075e001c7e78aeb96ea29ec1208aeb048e02425d9c28b018a032403d83c3078a0f2c5d98aeb14f601445ba8fa901453b0e0c9807b00b6001c7e7807116ea087412d8b4e885301ec02d83ff073210a47c58fbf1d962eb40ca8ec29d9710a47c58fbf07320ffc03d805b03263b0e05e86170e0e1a8c71bc387071a0d2c1a885031e9e2f12214c39907fe01ec02d8429175a2d840ca8e370ffa3efc2838fc89c6f0ffc049807b00b6169c20c8ba906a238dc743d00b029938de35086a30e1a1c1c3578617075e02f41e582850d532ba453d8b7088530ffc03d805b032610a47df80bd0c2e1c1c35186150e1a18dc0c980c507320ffc049807b1f9a) (ReplayFast.packedGroup 6 0x185438686370cb217345b082f10fe205640ab801102ca08dc123824b04922b847a48b428b9b185c383864f082a016c2d382210abd052627f80f5012616a45b38149175514b62d38f9d09fe03d45b38b7d17560a2c04282450482064c0b4c1bf048e05a227fc0f5028e024c5c884ff0a5a14ce5c48ae716ba2e542dc85a90af616d4283851d14fe287449c821d161e08bc2988235171e260475182768a5b13fc18180f5028e2e442a88415155913fe0a38b89028e2e1c0c9807b00b613fc5ca828f017a185438686af01ea2e440498fcd0b52169c296896f16da2854721852e8a5b2e4450c84131f8913fe0a380f51f3e2e4207aca2f01e9118e17882c713a1052611085fa81ef08847c840f58292051c07a80f715ce118c5d140f78292024c2d480f712de283c5d340f781ea052404980f6878f3a4c74e82471f5505a603d805b017a185c383864f0126088474a8207058627da07bc57b14262efa07ac1491f9a169c07a832701ee0b545cc40f7828e2e247c58fcd0b4e0c9c161807b00b6106c5b18bbd044209fc0ca8edd017a3de45ba40f58292051c049807b00b616a42ce85a702d213fc4b78f8b1f86106c20c8ee1155e2ee45de8ba716ea02f41788615143e288c386852d0a66173431b86590d5e3f3c0ac83af01ee03d41e344ff8b4e05240b48565028e01ec02d85a708363b845b18ba70516088405e86170e0e193c8058b6300b63c7c27f4169828e2e220a4c147012615ec0b4814915ce2e8c509c51d132505260a48fcd0b52169c50984b51dc1284e0b48a1312de3fa40498149073201ec02d85a9017a184c30a870b0e1a1aec3578ab50ffa2dc41da883b08563f945d44ab582d2284c4b7809302923f3455a870585e21c1255ac5a90b4e2e0c54385cf096a2dfa509c1690292024c03d805b0af63efc28e8ab5142602f255ac6170e0e1a8c5754a198af614742d485a7170e2d745ca8b930397173c2838a8282d33e2c0a4c147012616a40b4896f02922b9c0e581931dc21ff45b88417175214c454241cb8126051c0b4896f02922b9c7f4839900f6016c2d485a7017a185c38386a303961c1417887fd150e2a142a9838c8e0b024c20ec5a91441072e2d485a716e22e0c5438a850b9e154c5bf814d082e2dea0a4c1691f9a169c20d81491dc22a6c77f4149883605a47e685a70afa1c1420c814700f6016c0a4841902d225bc1cc81ca82d3024c2bd81690a3a1074509c1930ffa264e2d485a7150e2a142a98a80883b051c0b48a1300f63f3402d85a7017a107430b87070c9e264c1938ba305863dfc7c84993828e05a4509841d045e01ec02d80bd0af614741cc8093156a264c50c8b6916c22dac20b82f117363f424c9c57b0a3a16a45ae8993172a141c50e4ab5845e051c5098093142a28645b08a3916d5286603d805b017a185438686370c261c2c2fe8093028a08847a280710a0e000c3fe8b0302b128565c38a391729284e7df8a15174510760a380c9028a107c1cc8169142609041228247006a01ec02d80bd0c26185c38587070d761a8c55a841d14322e845e24ab5873216a455a4a138af614745098b8282d30e640a38fcd00b6169c20d8169016e06547708b6917260c8c193822106520b0c420900f16fd21060648245048206fc1238e6082d3051c420822f02d23e4c1428b5c82d321047e685a702d20c9c1618323083201ec02d80bd0c2e1c1c3278b1b203e2d9258dc07b00b62b7a420c5a702d210640648399028e01ec02d8841048a074458d8b4d04fe2d945a1803f044e01c42fe870b0d3e3a1a5a6c14700b62d745c78b0f06a200fc10e8071169317f4385869f070d2c6e06483991f9a169c191832910820904123841900b602f430b87070d46193c58d8f851d2a13d4110814d16c92c6e7e685a7064e0b0c0648b5d161e087478a48418b4e2db45ad827f0442402c7a245fb85e224920b4c41901920e640a3807b00b621042fd824503a205a45b08b87169a09fc110803f1fd905a61cc814700f6016c4968168908310640a3807b00b605262d38ee7029202f22fdc4190397051c03d805b16da2dc41408169839602f20a3cfcd028e0fec0b48f8b1d1a11a45de416982d20fec20581cd15563e2c77e41cd8b52169c25a8bc682d30fec2d485a707fe12d47cb4147828e05a40c98ec10bf63b820b4cec1039a051c0b4896f00ca024c7e68ab71f162d245e6884116352d265d587fd01d62aac71a48418b520bc451c87f110812c6e2d485a717062dc45be85cf01d62d3a55bcbb116ea11845d38bbd147316a42d382f10b9e288a230cbbf082a2eea0e6c16912de3f342d381cd064e0b7c55b8f8b14723ed42304ab7839a05a47e685a7064e0b7c0a3896f012601ec02d868b174628e42308413082e2df45e08289156d2ace55980bc956f02f41da8ab3976a1852345c57d163507360a3816912de024c03d8fcd00b607347c58fe9017a185438686af0d162f0c03d805b02d225bc0a381cd1f163fa405e806501263f342d485a716aa0bc451187f10b9e210606880eb179107360a3816912de01ec02d81cd092a3fa405e88411756104c5d648418c2a1c343578147092a05a44b7809300f63c842978413082e3c741da8bc0892b106c20a8bc6839b051c0b4896f012601ec7e6805b039a3fa405e86150e1a1abc24a868b96e22eac3fe8aab076a)))) (q (q (q (ReplayFast.packedGroup 6 0xa3c1cc80dd07f6057c59485070a5e392420b82ee8a5f024c02d825b14f62c9c56e821d1e650bbe0498b411652141c2bd851d051e03741fd805b0b4e0f2459e85cf10ae02f430b87070d46405a052c0931f9a16a47cf85fb014a2ccc5d5808302c600947b480931f662ccc2d480831f9a058c07d8b05027e3e9402d83fb08322ea45d383510a5d02962d385651f3e024c2be841b05de02940e6c1cd16750bbe049841b07920fec06680c91f3e17ec7e6805b0b5213fc59b807d050e3a5c0b180bd163a03b407d8617160e1c1c09f8625026214cc1638b62814b024c20d84190afa029459c81cd9d2e1172052c0a512de024c20d83c907f603340648f9f0bf63f3402d85a9039a3a5c0b1803101da03ec10984f5029a03d435282870df62c5457e86271fc50736052896f0126106c1e483fb1f3e17ec596828705dd0296049841b079210641fd80c91f3e17ec7e685a9039a2d942348b39051601f405241cd8126106c1e483fb01923f342d481cd02c600c412286a9050e1ac61458b5a8d530d4403f83991f3e17ec02d8ec4839b024c20d83c907f63e7c2fd85a716520a2c0e6461b8106058c0128f688bf7024c7e680d501ba2bbc76c8b3a8b9b3f8c585453381263f3402d85a9166e3a5c0b18b1d006203b407d8b07027e3f6409840a59d2e058c58f80ed01490eb60498b2d1d2e2c542d480831f9a058c07d8afd027e00f40af805b083211a427f83ad0a5f0e645a4806e8a5b3b242fe450181263f342d48b3316e21076041841c89ff024c7e685a9166e10745ba446981263f342d48b3916f6107678b81628793065c0cd8b231d2e2cf2177c5a7039b402c07ac05b00fe17d40a640939f9a024c07a80d301b603740e682ef20122e440408533076b105475c83c885df3b040e6c0f501ba036c049841d08d207345548a15172507362348fcd012603d406d80d501ba10740e685a915560bbc3fe8ba90a6224ec03d809301ea02bc234841d05de1ff406e8fcd174e036c06a81cd15562ea41da86b10e0e1a8c1a8805b00d20e1a24acb610ffa16a42bd851d174e141c53f42ef8b52024c1778469812603d406d80dd083a11a48048aa916da02047718a19171111a604980f501aa037420e85a90b4e24a455386a908d225bc5bf85cf1172019c49f446981ea035420e8929012610742bd8a12839b16a45c88bab17922a8c1788a39143e2f1c2988bc1082e073220ecf9f01ea037406a80db012616a45c88bab15460bbe178892501ea024c2d48067113907f60b281b2828f092c4b340f793ee277a07ac0f70b52169c0a38e8d01ea05242068e45177905262d485a703f903d607b8e8d01ea11a45e34147907a03de0a3809309fe05241778ba315ce03dc2d4857b0b4e24fc49d85530a3a24e21e3c05b04422102177c5a7029203d47e6832709fe0bbc13e83c71f3a0b0c03d8b6705be2c8407981911e110f1e27f82ef04fa3f342d38149064e0b0c07a807b00b6088474c86530db6186c05e8195092a1592177c4ff01ea05247cf81519f9a169c19382c306460ca402d8b7d010a3b8c752824516ce091c0df822104fe39820a4c09305de05241e38ba682930bbc0a880f50a5a01ec02d84ff028e05244b78fc3017a185438686af0c261c2c30480930b5210745d587fd076a2ea40438ea308222dcc574441d8e0a0bba1e3c2f108390bbe0a4896f16ea05244b780f516fa2dc40a88b830a5a01ec02d84ff028e3f0c05e86190df61b6430a870d0d5e024c2d485a71c8a3f9c297415181ea14b403d805b09fe051c0a4896f1f8602f430a870d0cb218dc2d3815105de2eac20a856909ea14445d38fcb175d0bbe07a809300f616a417887f102b2055c00880f102ca08dc123824b04923e7c5858aef16a63e2c02980c5013d05464b785a716fa10542b484f50a222dd47e58b80829303d429684ff00f6016c0a48fbf017a184c30a86170e161c3438386630c6e1964327815105de2e9c04980f5045e2adc7df852d00f616a41788a1f02b2004411b824b1eb20f1c216cf6516d50f1e07a852d00f6024c178815901da16a43f685a714463f3402d82211d323c7c16183c7027a3fc2177c151174e05445b1815101ea14b403d805b02923efc05e86130e16198c27f80930b52169c11082ef02d22efc49f83c78b52154c50f830705410bbe0a88b7482d3021405e86130e16198c2e58e9d058606fc4fb8243048e0a6a0a8c0f50a5a01ec02d81491f7e02f430b87070c9e185438686590c6e184c38585fd09fe024c280815102d20bc45b087fd0442141c78f41698af614740a3809300f616a42d38a1f14461fc40ac8157143a004407881650aa608dc58682ef048e092c02a8af301ca027a0a8c1491f7e03d429684ff00f6016c0a88b6116e21ff411080850a0e0f1a0a8c09301ea0524280852d00f6016c7df80bd0c321bec36c815116d62d6c0b48fc51fce2da20b4c411085a0d445b241518126051c07a81490a0215ec28e852d00f6016c7df80bd0c2e1c1c32784ff1f9a08840b481510b52169c5c18f7d0a0e28741858a8282d3024c07a81490a0215ec28e852d00f6016c7df80bd0c2a1c3435784ff0192104c20885cd048a05a412045cd970614bc2838fb88a0315ec28e85a916ce14045e4414981ea0524296c193153e3b820a4c52d0292051c77384ff012601ec02d85a9017a) (ReplayFast.packedGroup 6 0x2e1c0498fb3166616a40418fcd02c603ec582813f06d63d4c2fe870b0c4203b402d8132829302940498149058a25bc1a5900d061e16a404380931f9a15f416482ef166d0b262d480871f9a15f41b682c906190ea602d86130c2e1c2c38386bb0c4a0ea42e68b2087530e64215430d8126016c186436d8126016c74b830d965e3bec5a080db081a02f430986170e161c1c35d86a306da0c34281436d81262d042068b2f01b6104427e8b3a858b052404982c5061f0f2420b836c858b029449685a90292021c0498fcd058a2e2459b8b6301b63a5c0b1822101f60ef2162c0a5029216a40438fcd0afa0b14177ce970593058c01983c1082e1172162c92d02f6024c02d8b41165e2ca4753840d01b60884162850306aa2cd41ca8f450be6003410442c58126104420b82ef167505ee0498fcd00b6169c20c90070a0600cc1aa8e85166a2cbc59b8b29165a01041ca80db044201c42fe870b0c96157a0a4c09302be0b140a4896f06a63a5c420830f17720b140a4896f06a616a40418fcd02c603ec07680a506d63a5c769805b00fe05ec77e80bc82f7024c0af896f085a016c30b87070c4a05ec298846082f7185c383862500b614ca0a4c30f10ae3a5c0a481971639052605282c5061e3efc42b85a901063f340b180fb06d63a5c0a48443171105261628fbf014a0c3c42b82c902f6101c20483fd02922f220bdcfaf048e01fc2d480831f9a058c07d80ed1d7e05941b58e9700b602f430986170e161c1c30485fd0c4a0ea427f817b16262bec046813f15c201b41318f8c89ff01fc02d80bd0c261c2c33182471ddd0ea602d8b1715fe1fc45ae42c985922efa187c2c5014a024c0af830f12de0d4c74b836b10823b4c1a985a901063f340b180fb01da3a5c77e809302be016c1d4807f017a185c3838625085a13fc29885339fc62c3227fc05b08c33f8c57e442d8aae2c921d4c05b16f62c7c584807d027e3ada187c2c5014a024c7df830f07520f241b6842d09fd0ea605282c51f7e0c3c2d480831f9a058c07d80ed00623a5c1b585a7075212d416280a51f7e1fb418743a9848a2272187c57b0a3a3bf404985a716822ce45948507075228a41878a9c875301fc0498b2f01b60ea21decb1d077a2c1a221cb65163e2c2411083bd858e04fc756436d81263f342d485a7096a0f221b5cfcd1db24022162c2c51f150d2e7738fc316d90b16052841b0fda024c20d83c9082a17ec1fd805b165e2ce459d8b37050201fc56f41cd86a23b12052c09302be3f3402d85a9014a07345998fb30ffa020c0b18fa5006603ec582813f058a01f4144853117520f045d383fb0822105c2fd8bab175a0e640cc87d8858b14040e6c0a51f9a16dc2d485b5039a0b144b7853308c20d4c20f8087077a0f045ac8ab0858b0b140e68fcd0a66215a164c5a901063f340b180fb01da3a5c049815f00b601fc204853116b62bf458a813f058e04c431386fb0c3202f406a8ed915c50b160528fbf039a024c7e6805b0b52186c04383bd07820f0c01a803306960d547428b3516822ca47538041072a10341c7869f0d421a9c385870d0db61a742f3865306da0dac122809302be14f425f8aa500b6167477d8b2d038a3c7c7bf8017044a087416482c508861b9a30dc1cd1f9a02947df85331dfa024c02d8b4116522ce41a9850706a2096c1c78b270d4e070410e86db0ca60822299c5a90c350d4e0498fde839b0d4c0e680cd014a25bc2308e970b520324297cfcd02c600c42bf82111c9a0b8a230c09302be3f3459d8b41155639220e6c09306a613fc064815f1f9a16a40e68461166e058c018824516ea14c45dc8aab177513fe064809302be3f342d484131e3a105c59d8bc102c614c4018824516f907361a980931f9a15f427f8aab039913fe04983c9014a3efc064815f1f9a16a42bf84ff1d2e058c174803101da03ec122889d01aa14bc38285311db22bb2297c57b0a3a2dfc354853289ff0fec064809302be2d045948b391c9201fc12d8a7b048a2c9c56e81bf01aa2f2a1a9c3fb019a032405280931f9a016c2d480dd0a5e0d4c1e484ff12de3b4c42b8e9702c600c407680fb16ea2c74583807d027e02f4451c2110c2e0b0c78844ff812614bc1a983c9014a3efc45143538192024c0af8353082e2e5c27f48a381ba0fec0648fcd00b616a442b8e9702c600c407680fb048a2dd45b18b1d160e01f4163813f1e0922761fd809302be016c44e807d017a185c3838625114614c45b28b1f0fe22c22451c05b164a2c343f88b6a913b0fec064805b08d22d6c58a807f058e02f47868f7490af024c59b452f819a0324052809302be3f342d4852f1d2e058c01880fb048a3b4c216821309ea215c20b8841073203741fd80c900b603d42348b1f161201f401e813f0fb1215e05287ed0a5d10b606485a91f9a058c018824501f603b474b809302be15fc17487ed082e10b4420c197164a2c7c2abc531162910b676980dd07f6024c0af805b0aae1aa403e80bd0c2e1c1c312842d00b6141c5928b0d0fe30b1c7b945578af6147406e83fb0192016c2d380f5178a2d942348b1f1612071403e85568fdb3a5c7d147059db22bca2abc2c7027e155c50146a99706141c5ad45338b4e2e0c5ad8b150b9e0b1c501452f81ba0fec049815f00b62d04147852f12de3bec72484170792228a297c0931682)) (q (ReplayFast.packedGroup 6 0x27c4b381af037a241a14bc0650afa084416c8f9a828f024c5638ad10b7216dc2d485a70b6a09dc55c8147049639144b4896707ea0b2211bc0a512de02ca0e5c0e7055a05a60498341159103ee7b6823c814b02940af40b79326141c79d40a582a2024c568807b0326029449680b70b52169c07d8e45046e096c2048169061e072c2d485a71c8a0a5c07082c5834606ea14bc09315a616dc2d385b515720fd41e58a17060e29a2120c5a7058a0c1c4f54169816e05a211bc5a90b4e3914496819300f60ca412d840902d20c3c0e5c08501262b0c77c805f017a3c0c30982470e16090c33181d11ede0a820b4c25b0293024c2828ac481f7024c56880a5016e024c07d8ac304b60c3c02f81490126241c56a85cf0b52169c49f89b51edd0526204830f125a064c03d8093120e2b547b880bd0c321bec36c8fe681f702dc07d80b2816f3c2c2da85b9014a02dc0428241048a074413d80e1004e24b40c9807b107a034420a841b1e460c3c042824503a2024c2d38ac3120e3be47b7900b02d102de2d38f8301262b4405281cb01660c3c17885a90b4e3914052892d032601ec0498ac30292241c56a805f038a101c05b870d0c2a193434380bd046e03dc50482c305323a6211bc06305e2064c03d85a906523c4c161813d01da056431d86fb0cba08dc14b8924828f024c2d48907028e2ae2187c093158d0c3630c80bc839702940e542ef87fa3d8a164c3ab12c9072e496819300f6024c5618ad3158a2b1c02f80df07fa0bc40e280bd0c2a1c3431b8659046e091c125824915722b04040804f1f42038455d809f01e205940a940a581262b2c05281a303950b162d489d713a20eac4e6425b81262b62052c0a502bf024c55f40a5814a05460498aca814b01ec0c981511dfa3c8c0528085048a009c120824714f6096c0e5815f052703ac118c41301a1072e0a8857b0a3a024c2d485a715862b64567890703962b520a8c093157e024c565807b02a23e7c05280850482091c53d825b1e46252c0af417b802e3fac306415f81262b440498ac315a62b0455c828b008a0f2c06c8133938e0242052c57b014a0544099819317522d845b887fd0a6214745d384950a0e053c513415182a22ccc7cc83c882a33e6477041498afe0ba404985a915862af4565890708c5029605980a501f604ce7ee872081f7024c2bd8ac315962b4456c82f10a6214742528ace814b3e2c0498abf0836024c05a80a515a902d60498ad0814b3c8c1fd80b3014a3bec07d870d0c2a1a8436a80bd08ce3c8c1fd8f9f01262b4c5678351016a129a07dc3fb016f1abc32c863708ce024c2d4859d0b4e2b0c5658aa1038a0bc47e78ecb047902d621383868167024c56240a5814a0a1c1428b60814b1ac45b84093814a3b04059809302f60292059c0a501263f344b780b5061a3b6476780b30eb239f42f640b3812602941868ae71f9a02d404180651d7e169c19183270362034420d82df01662c5c0cc8b92816b02940498fcd0b4e0c9c16f896f061d024e05282c9016a021c07d80b3015602dc05280931f9a16a42d38b29165e04cc5968323064e091419482c3006a0f1c1e0413381f6024c5978b29044202d459b80b3017202ac05b80a502be016c2bd900d17461474753892712163c7c76785f31d460e6459d40b5829203ec05980ab016e02940498fcd00b6169c5948b2f044202d40428ea5048a091c1918327037e3b7a05ac22101262ce405980a51f9a169c1a98b2d064e0b0c05a86530aca158436d841509ea1a9c59d814d166d02ce05280b302660544186817ba01a2b9a099c133014905460a480b301f60294049805b0af62ca459b8b2f044209fc0bd8ba30a3a10342838fc10ef23b72059c0a5016604ce1628ec106d502ce05281331f9a169c19382df064625bc03285a905de02ec18780831d7e3e240b2830d15ce3b640d88ecf01a20ed41a580b304fa1d6457e8151075a0a4c09f8876816702cc049815f15fe2db45728b89172200f409f823107321c921a5cb1704fa2c52187c5a706a61a2c2b242ef814a04cc7e685a70646019402d85a905de020c75f81631f1203b40d880d107f60c3c05e807d00fe11a2187c0a51f9a169c19382d50586016c30b87070c4a0c3c4438130861f02947e685a7064e0b540498b18861b3b0405242ef814a04cc7e685a7064e0b540498b30826702942bf8133058a3a5c1b5856b167e0ccc17242c581b6029404987d68267029409982c505933a5c7a842c5814a3f342d3832301262ca413f8fb7165d04ce09981499d2e3d44052413381f602941818093165e2ce4594813307f6102455641338442024c59c807f014a3f3402d85a7017a3b7430b8b2d0e0e193c7a5832681f702940498fcd0afe169c19183270666397c17240a581263f3402d85a9014a05245998fb301063a5c0b1836b006200cc07680fb02662ea41e083bf174e0fec20c8411082e0f0c28082451fd22eb403e8199075202f2099c09302923ecc59985a901063f340b180fb160a04fc0768025006202941b5815f00fe04cc5b0896f16e20d2c29887fd05920b140cc8f9917590b1602d82c501790b262028ba6858b016c451413380fe024c0a48fb3166616a40418fcd02c603ec582813f1d7e0594052836b1f4a2e1c7a985ff0e1a182c0998199175a2a7c76c8ae90796023a099c0a50292) (ReplayFast.packedGroup 6 0x10b40c38189181600f411080db038a038403e8281010211a411c82470492028c6a481bb068a171c2a481f688d3071402f807d0cb61c1c2f586010c9e005c0388f1f0702358a231c0e10c220d4a221c157185e353c0cf80e100c604f423084431b5511860cf9026888703b400e803105e2064c070807d0502020422182271ae210b40b28189030e054c31d86fb0cba08ec12380a303ee15242e383451485110e07682f10326036c03e8281085a05940a986370e1a1994150442d81c206d2190c06306410f2603d80ed01f2054c0b38cfa878f153413943a980fa0bc411e865f0db6183c1a98003011907f611c86590cbe1c3436d86650c1e0a6c046832903f90d4e03e819305e20d4c0a9429f8326017c163867c82af0a7c0ab8db51bd6357c6e78c631a7609fc110807b038a036c1e3813f1a0e03841d443c781e606440e2807b04fe017c1e38d0701c23a3c1238a88878f03cc0c883c181b6017c76b8f5287530604747824704721964386866507820a6a1b6c07b06d9055e14f81571b3e365c6178d4f1a4601f4178819301e60ea40ac815302ca01f414080e107560f1c7238dbe878f196438686870c2a0f221d5c07d010208f411d81c3048e3d1c6b843a985e201f4140863b0df6197411e823b037e070c1238ef51ae10bbe079819301b6016c178807d05020bbc0ac815302ca0c4c6df80e11c8d0c4e7848137094618a41d5831685df016c03e86390c761c1c37d86250cba19f411d813f048e3e846784157853e017c14582ef058e34646958bfb1a4e01ec0c980db05e2071411e86590cbe1c3436d86150d0e18f405e83fb02ae117c1d48d43032603840d18313065206cc1dac07b02ca06040a980f119b90c4e0d1828b0626172425a43a981b602f42058d3c82af01ec0ac815701da03c40b28cdd062b013409142ef8516017c1778c0b1aaa354c68c80db044201f40e281971d323ab4327813f0e0e337c32d8fa1048e08e2177c28b00be01ec0c982ef05e2071411e865b0cb21c1c386864f0d0e3a64789836b06520bb2177c193051637246938c430442036c75680e1027e33d40c08e4707520c540db429f878e0bbc1da8d9f1b2e30bc6a78cbf050201f417880db0076092c11d86590cbe1c3436d86650c1e02340b283c105020a7a1e4c0db00b60a0405e84a306260f0619481b6876b0b1c1da8d1885df0f1c1e083c705de01ec0c983c91b3e365c6178d23197e0a04178805b01e6092c216823a8793064c03d805f05160f246e48d2b05e20714079823d085b3c1c32d43c98516017c0c9807b07920bc40e2823d0cb61c1c312864f1d3208845fd80f3026d0f2614581931a4e310c11080db1d5a04fc67a83150792068c21681ba8793036c6ec828b04a6102c6e9431581e60a2c02f819300f60ca418a84431bb10c56079828b00be064c18a828b0946094a1e3cdb51bd6357c6e78c6319a209fc03d81c50442036c1258f5704710bbe1e482ef0783353c6058d55195e354c02f828b044201e41258f4285df0f2403d8193078e064c03d828b05de372469582f1038a03cc1b6c15906a70ef411e42ef8516017c0c9807b05de0ca41a9822101b60db41e080f31d5a04fc67a83a90887118422185c9062b0c5478386888887068c221842688c3017c1fd841b0b96374c2838ddc88870a2c0c28e47085b03a46eb825307fe374a1d4ccf5123e11fc23d844b030a04921a9c19300f6310c5fd82f11e2603cc522815885df0a2c0c9807b05de0d4c1d4822101b60db41e080f31d5a04fc0d18cf5036e06ec0b28185018a055421386370b921c3434383148753310c17889ca86a70a2c02f819300f60d4c1e080f30752310c66180db0076068c0db81bb02ca03a40aa8dd70c7218dc31a87070e1a1c2c30086150c1201c405e8421011d109e25a844508f90ea6145805f032601ec17883a887830a2c02f807b1a4e329c1788e9904963d0411d43538516064c03d8221052a310c5fd82f101e60f02177c2ef06a627d21e4c3c91a9e0b1c68c43c980f6064c1da83c79b3e365c6918cbf05020bc4079824b0783056411d83bd940a18ea1dac07b05160b1c6958bfb1a4e329c11080db05e207141258f5704790eb6074843487571b6c346436d8516017c0c98f1306da3a621d4ce9902b227f4329436d8c9e1c1c344436b9bca088462b435388f616f42ed434b859236aa177ca0713c60c1c4eb42c9858e34d214bc68f0d6d09860a380a50b4e0ccc4f983228483182411bc70b0c6903de03c80d704a2011404640a581ee02940498ad1159601fc0ce8ebf02e6059476c8e97012616a42d38ac7157a3dc455c8abb050201740cb8043046e0234305870d0c2a0bbc05e8ad3080e391456a42378126091c1258faf158903de07b8065014a3a5c04185a90a5d072e13c816381c60ab20a4c03306f503de05280830b5206740b18031048a029474b857f05d2024c565819d1db205141308e9701ee051e0498ac881ef0d0407b80930b6e16d45618ad1157a2b1416383ab0a62051c56c8f9f07e9051e12089dc814b057c0a8823705e2072c052896f012616e42d485b5158e05240a382c9124a282414a8967159209cc0e782968593024c7cc8906828f02942dc85b306920a5c00f81468293024c568814915b1051e4b7814701c202040498ac700ca16e42d485b5052e073c56082730492))) (q (q (ReplayFast.packedGroup 6 0x118e0e2827f06fe196c7878f77040e0884631822103260eac5fd437f847a08e4178824b19a10c5617780a5017a0c541618dc9038a37ac1438d5506fe067c3438cfb088703c4231437f832637241788287038a08f432d8f0f075634aa18ac2ef014a02f42218d53188609fc11080db062a067c0708dcf032601ec02f82c30d0e33d4078803d06fe07046bd804f03760ca427e43838706374a1bfc19f0d0e33d401e80db044209fc02f82070c9a3a843028fbb00e2179c1bf8dd28d0f060421643159b9e064c1618d271d5a04fc67a8181062a0ae4174444385de029422180bc8a0308f479f86868887071403e827f00be0b0c2808c631abe088406d84290c9a3a847bb8f3f0c0a08e41238fa11a0e03c401e84a30bce01c409f8d3b0d5e110c79746af86fe386a280c1c504fe0b0c280819f0d5e0884605842d0302118c0788bea8d5f14040cf81c504fe10a43268ed51e7e198c11e82f11816036c0709027054114060e2827f0a0208846058bfb05e2064c079823d0cb6199678781368a03071413f84290c9a3a8479f823d04720bc41238c0b1a323e8406d81971d7604fc66f446181e20d4a177c0a5017a0b0c6a78db51b2e367c178828703260bbc65f85010496035c11d865b1e7e2c4478786650c1e30bc01d808d02ca0eac69180f91ec235c4113829c875703cc09b42ef9b6a365c6cf80a5017a0b0c6178d4f05de348c0cf819305e20eac230818119e111866a782f103260bbc691819f08c20eae070828703660eac194865d16960c42230cd4f01e203841778d23050e0bc40b2846114e90c4e0cd83128bd301fc2f4452f84fa14ba1d4c287075104ce03c81328d5b017c74e46ab84fe3fea07ac40501e917ce03085f286a70a1c1a9467b80fa19ea354c40f1fcd094e14582528d47101c78c469f80a6398a34ec3ff1ef51a6e03c8ec68d331694780468f8126241a346c5a91ca901c602d807080db016c036407380b601ca037c05b00dd01d602d80748a73168429c45378b4214da29ac5a10a6911b62d1846c88d7168c23544d98b12136226dc58909b5054e03d8152840f017c103409180f2024211cc07d0471055603d815482b301ec0ac438b80c20e2a1c4c0610711023603c808c876301fc1d8438780c20e1a1c7c061071d0e36030838c841b017c106420980be0822105c05f041504de02e8136826b017409a413180ba04c21d7c07f075d0ece03f83b2811f01e404742bf8b1a0afa15ec58d05790b062c682c088a3162c22844558b161152229c58b08a5113e2c5844e8577163415d423d80fa08f217ac5a505e911be2d1846e85f7169417d42f98b4a0be217bc5a505ed11362c5844c847701f411d44dd8b12137226ac58909a9135e2c484d68c5f1c24317461b8e26186a321c7130c8517ae38385ea8d171c2c7e345e38e16178a344c70b0d591a0e34d86988cfb1a6c34146758d3619d2319c69b0c65198637186e08cbf1b8c36446598dc61ae232bc6e30d55191e37186468ca71c0437b464f8e021bc2325c7010dd515e638f85788c7b1c7c37a463b8d1e1bfa31bc68f0db918d634786be8c531b6c37e46278db61bca312c6fb0db1179e38685e68b631c6c2d846218e3216c230dc7110b61186638b85b08bdf1c542d845798e0615e200bc5ef002d17ae2f580168bcf179c00b45e38bc6005a30bc2f103260a1c188442980be10a230ac0f300ba3b6a309c58d1f61182e2a48e528c03014c733423f810a08fa2fdc0e91ca10ee604383b8814f020405340a38102028a108c06504210eee04383ba877f021c1df421580ca0852109c0650425085e03282168bdb02147194243810a090a2ebc5a70bad176e2d385da88f316a423c447b8b5211ea23ec5a908f911de2d48476827b018c09e40a18102028204fc081013d0576041815c82c3020c0b0447f8b5211fa122c0850489086603282188b9b024c56a45cb81262b4a2b5c093159d157e0498acc8aaf024c561453381262b020abc0931571043e0498ad6817b055c08780bd1b6914be32b8238817b19e46838d5f18c637ac6e780bd0887065422d8e20817b00f411080db01e2071403d827f00be116c70d80bd1c410f262a485c6821f055c221810f1aaa367c6e48cc700f6064c14582f1038a08f432f86db0c7a0f24190410f821e354c6cb8c43032601ec1408dcb08b6374c6ec8ffb08d316646ed4385848e07ca05ec40b017a3a7430986150e161c342fe85e700e20e0400b410f8cf20a0403e838519be353c6058caf007a071406d8221049608e432d865f0e0e1b6c300860f094602340878468870b19e40cf828100c6064c1788501027a0a0403e82f1038a08f432c870d0c2a196c383864f0bd6017c0c980ed06a6141406d8221017a3c7c2978167007a005c1c28cd28a5f327401d8017070a3432282cbeb02ce2f62280c07d197e33c412580f102ce08ec1de815289ff018c758444382ae110c6aa8d9f1b920a2c0e28063033e04f407684628887055c2218d531886067c0708d97204e067c031813d01f233d401e801d01c2088402f819300f60a0427ec0db0102116c6e98dd9081602f474a8613048e1c2c05185fd00e20e641ca8dd707ca3742253c6010e0e199c15044a58ce2125638086608887055c24a84428947036c7a94495838a067c1408063027a00c400e80ed01f2118c66f8d5b033e) (ReplayFast.packedGroup 6 0xb0c33c834a85330cdc15642759a9e365c6da826f85e2227a0d6c1ad052507ee0d681bc81ff0d341c340bd817a03fc6f241c38356018c7ca40ff817a03fc6e54183883607ea091c2db0b0d03fe05e82751ab502f605e81c304de367c6e481c51aaa0a146638b8f03420cd462580d500760bcc67d8123036e05942208247049a360c02980ff1bda183c14283a1078201c2091c1c5050a2e3c10e82251b0637dc02981230b2a05940c1818505321102179c33503420bcc09f82d71a550bce5c68b8b0cca0bca220c03b01aa121a179c16701e200ec06a81c500f60a1402f806d0bfa17fc76a8f550bc6187c2148f3d047208f42c884c3049a0bcc220446985660bd2231c61303b60bd218ac3d1011d09be13781c3062a354c65781c50496035c60582210ccd0c56137827f00be070c05e807b04ea330c06b8c4304420c542318d2708b637646e981950d5611a2231c335034201ec0c8813f19ea3d74661803b066a375c231868b0bfa01c41cc8dd288c706845bd83fb080610040db8ddd1bb2061434f43159886088419a80d7062a118c6934315807601b42fe8ef30a0909be18a8d96838702f40e18d9f04de312a1f3c06303560342137cd551b920a140e281a1066a09bc1f38d2b19f60644079813f007a174c3438415063e37bc6fc82c30a0e3d9c757820c802f3d9c72c80168d0f038421c45d3866a06846fa85d30ccb0894307c5991bed174e06e828500da0f0635785fc838702f40e18d9718860f041f38cf48243048479c43e783421a1a1e0cd5301e209bc6938191027e0f02137c33508c509b6137826d0b8d062e072818b07ce0282297cf5f0e1d070e07081c283f717542b340ff824e00c407f80fd03f6138c2c344a38d1618742fe8af50945070e18a81c3044209d460544a380e207f6003838683870c540e2827d017a0c0c0fe8c0b03420cd40d9868702ca337c16b803d1a3204fc07781c3094617f42ff8f550c3e08f434c811c87531a2c7eb436b8ba6171a13ac315017a07f41d48221038a09f413a836b066a14bc57b82ed04722fec161865b032203cc332427584fa14bc11c8b110c1e1b8413a452f84962f621d4c1a101c21afc1b541fd87521ae418a80bd03fa03a406d81c50a5e1b64665452f8db6036c0e2827d066a2bdc36c81a100be01f466a8ca703220c8c18f82c308523a847dd8401080614bc66b46db838a1b9c36d8cca8dcf068406d81c504fa0cd435785fd0db6327466a803d00e20e6466946db81b61b6612586668d5f071436d41fd87521ae418a80bd034207140fe86c9199514be2ea8cd883fb036c13e807d049600ec0fe442d8baa0c9a1dec5c70a9207d20a9c153077a08f21d4c6b901b60c540e2807d017a068407088c30db21abc07081a101b6024c0e28d03027e34d41d48d8903760684027842d0312027c070807d06520ce429785c7048e028c2a484590dc7074c0fd46db9daa081c161831e88830474220811e8387036c13e82490385110630984410af219aa35cc3150db61ae4370c0d717b11ae60e2827d00fa2f6412586b88dbb175419144fd89fa196a36dc0bd18ae1b6607086c983421afe19a81ba85af0b5c18f46b9847214bc32d83291eee081c16182ed18ad1ade1a683888d630fa40514505832203cc7b3427597b214145f58043011909c613a85c304e11abe7d08181048e14bc19481b28753071413e82490751027e02780e104da061c04f469f8baa109a333c27d0751193637484da89c303c40c88f6682471a7c300812309c2142607f85868387070c01f8239202a01b2243c08d118a08e2231c2d705d90c5605e831508c630bc1168dab0b323702231cdab197e035c125827d066a30bc01d866687533d5c11c43598b621a0c1964315817a068418a868719e236ac16b8d23185e04fc461435786b20d5c2c34385809e09bc1f680a2870701b47558614862b36ac05e82ef866a0a6e0d0831e824317f47798f66817b029405e82ef062a04846aa8dc9198e37ac0e281c719f60a1c17882c3047a196c7bb8207014a0dac62580d5043a08946c18df70b2a07240b28183030a0ea414cc5c7048e139c0fa41c980a6180473282e8838f059c230412185de0a6409082211885048605280bd05de0a646a9831519860a6c6e78c430076035c0c9807b04fe017c090864d1d423d343028fbb00e20fec0e38d7b070a023c1e18421075a375a0e3c0d71daa198c13f8f368243064c13f82c3040e082c00881c9038e07046bd8385024233d412ac0f9046f014c09341218076035c03d8b7716f209fc02f8237133e3cbc7a6861f1da23dac046808f02a605540388255090e17bc71d86c50c26048421f8361089908de01d80d716ee2de41c185fd0bfe08dc7a6861f02a60554046808f04aa121c2f7870f1c76184c090843f0af214246e94383870601c21c2c16502ce1ac467a429b9b9e349c62182210586035c13f819301e6310c756813f19ea118c0e08d7b00a606fc1c2803b01ae0a6c1948667836e059477b808c8537035c161829b0cca199a231c20706ff194472c813685330bbc13f8315014a02f416181c508c61abc0e2827f06fe196c32e8f771696081c1108c630442086c0e28617052a0a645ec8c1d0752059428286b181f23d82231c2ef038a09fc18a80a5017a0b0c23186af995e092c11c8c0b0cb6088427ecf770851)) (q (ReplayFast.packedGroup 6 0x1ec03f8343087e1b3c270c6c5089d0d4e24783528957111423c4343890a0d0a0b7c11902dd1186329861888870c0c19643c19ebe19021dec70f05663d7c17d43b585660bea1c0c1d104850db603f807d06950d4e03d807902d90d2e25f8536868710fc237431780be1a9c7938ea11e5e0034104431180fe102434542f381024002164c01d03e50abe24b847c853f0144050429985e20c5a029c05303f109d67a686a084630e2429680708393068c0748230826301743518e5b026d048602080db045a0e84038411f82020c8205ec4ab088a11da056c54d07ed02a60628564808f036402383d10121019e05e80671c9a372a033c0a9017a047c05680d30262019c06a81211ab604840e4804d199507260908311033e054c6fe82990375054e0cf829e82430d040908caf02a6337c09f86991a3104861a08285038a07240a98275194e2bdc33c8cd105860bc4090427581e606ec0db81a102ca0d4c66841538302054a0e4c1c50d3206ec0db81a102ca09d466e84611a75071e1a0833a826302b405e8c5701a6392a056c11f017a02b4307831301ce06840cf81a31abe34646b481310816358a098c285038a017c03e81970c2d02b605e80a9023e07240568899050a071419b8341038e37f2026c181009a04a2056c0e702620c440cf80ad053f0cdc0dd40ad82620c440cf82f301ce0a140e2805f1bfa0bc40c980ad047a0fec32e8eeb05320a7c1de4299838a0b241de413181ce0d040988341062607140c7819f03460a64078813f1a760abc1a94299850a071402f807d1a0e337414c8d128627039c0dd431185e634d2164c1c5050a0bc411e865d1696064c19483110592340c0cf844285e704fc68142af82ca06da14fc0810366034403183b484eb03cc09f83531a0d072608f8285038a02f407381c9181609d40dd8285038a017c03e818f0342067c0d18c6317f631f414cc2f101e60b1c189836c8393039c0e28c0b053e059414c81c8853f054c62b4275866e318c0e3c2f10a020bca08fc11f1b55062e57a8386826306840dd411f9c9a02f207dc07d050e1aca056c07d050e0bc407d40a9817a09d408f80d3015a02a462180dd01aa375c6618d5316f604c46bd885f009e09bc2204131868608740e08dcf0262349c34f8dca82630b1c14f8eaf040d02a608f80ab015a034c13a80bd0ba6024c06e80d50152359c657813119be01340c0826f031610840db4131838e00f4098833703421abc6b185fd00e60e546b0825587ca10c20e3c093043a35241578d5a8263357c0988d190d3e356a098c2c701de10a475781308153047c2e980d501ba02b40698275017a02a466a81c704aa33446658af70cca329a12ac1c505e208f432d8f0f1eee0a7c6538679058610a410e82551971071e64e80f1038e33441a1c3370675071e0e282f106a608f40b2865b1e1e0a7c0e38343077902a608f85d301a609d405e80a907020d2c19b83c0870308747d082691c9a36221a5c0a9023e09d405680bd038a3e840c082470472196c7bb8429058619e40a9834b1bf9054e1a081b68153047c05e80a901a60a62054c5d3012609d40e2811f015602b406980bd015208741c08dfd1a06362417880f110be05940a94381870203c427082af1b1d13860e282f1047a196c787829f06a6059442f83431a3d0e061578ce88153047c2e980a9015a09d405e8e4d1a0603c401e83811bf911060c482ad08430d1c19f85c68703071402f82f1047a196c7b58f770bd601cc79e83811c110f060d08f1a84df09ac35841c998c611845f5412189fa08f208fc275017a072422084211b960ccc090821d044a35ec6ed88a50676330c6eb811f19ea014c1e0826f1ba213a41c1c1f9053700d41bc411f8b2a048410e8d7b044a376c19988a51986354c0b380f1023e0a6c30a41218666354c2708cf515ee349c0908cc300760e0c14dc2c305350f06199816501ce0f02090ccf515ee349c0798191066622940908d7a89c3354c270859585ae349a270c03d00da17f477984e0884307246e581c91aa6373c0c982750516110403d8b7b00be02f443d821d044a35ec6ed82af19861aac3008421053e095469344218076188c72c8f4d0c060c34047806f07f60f0c21085951bad18060b286870682180417482ec8d572dec6bd82af1986354c67a80f102ce047c14f8d2701ce1a7e1a08699833e06ea08fc03b0c4639647a6861f0c060234047811f00de091c1b081f509d23742157c0e3055d1a1e0b280e70685110662181c9817a121c0e4433b81d60ab20e4c5d304ea0a140e280bd03920cec07384410bfa3d5411c82471ab6199e1a082a6888332bc01d806d044a35ac2cc8d5a8677038c049887b043a35241578d5a839302f407381c884df00ec1cf83d100de1a4404741c98ba609d443d821d050a071405e833b04de363c6fe8cd10682199c68382ed03920594220466782ce11065a28440877b199c6654343833e3b320e3cca7038e337219dc09304de363c6fe82af90be09a402780a309360abc19d83bc855f0d0c1574667838e340a2e9c0bd0ba6039c5478c568c2f185c4cf42d783560ccc16b466583420cdc14281c5063e0b0c30a86230c2f0a9c79f82470471174e2e98c0a8c1f0d046ad433b86760aba2e9c26f18c51656075843484eb02f413a8487866e22621e0c1a103650bce19483410c2e) (ReplayFast.packedGroup 6 0x2f7c116834119d920763d5876b0032009c10188150f2a204c0fc81e917ba08946754811822e1152102cf390bfa081434547fd8a521f7410188508fab1f5410188468f471e8c10187ba8fe31c8c15d47ed9056080c3e647eb8aca146a3bbc7770e9d0dfe1bf820c8faf009400c81268eef032c0608025003206ec3c587770fae049c68247d780c631643d2c13f1a6d1dde2cc82eb0f4a1ddc3eb876a8fbf032c06087db83760bfc0da47d98436313a3ebc75d0e62009400c876d024e045c687839b1a291dde3b58065005200646398c8318620e4c27d8c6b0eee1e541bc47d3822e2fba3b0c2eb0ec21cc42cc8025003204fc1638127066a34223e8c49b03691e960328019004e1e940fc87950fa231cc6418c3109f621423e8c06500d61f1c40a82031b8a08b41a08da08f9f01941cd82251b711f2e06082ac8f8b12642e347bf99fa2f841128cec8f731c2472747a580ca1e943dc8d73044a307a3dcc065043e08ac61847a580ca320c6e2821d1b211e6e110821d1af91e6600a838e8f2f032c06081ba8f2b019425b47938032009c0fc478b819a030421c477980ca018c18c82e68be7180c3528399070e001c03743158be60822120c0d9032a059c233831504821dc23bac28d04111dc6078816702a91dbe14180d71e5d1d7e0ec82108ea7119c0ac43ab83220eaa1aec44706ba161a3a4c28504191d160cb8136876f125c1db80bc8c7b18f4335473b8e761d14434811711e11d16089811911611cee44788e1022a26ba228c065042600b4068416d8d9a05b21bec36506fa11442b9857709b61c8c15e437d8d8e1b2c325867506f91cde25f84d48e0f0c643834725888a117238dc3010a9a027413b4149803a052238ac30906591c4e2c6871a8dfb309c6d383951b511bd601682110282032404380850ac61f7c3c1885510ba080c308cd931b5614c46d944b7898e1462235c5e10b35019e03387fa85f70c0c2ec41df8916162c15a830b03bd093e1288cc080cf050406480bf010200bc00d80670e1e1bd43a4843306ea093c4148811106a207c242843f06c2113466486c11cda11ac1e58e02849f05042f080670e1e00bc00d874906ea032405f84330dea0bfc2d28715096e0bec39b87950e26093a17dc79305f6093a25bc797101a209c40e82fb084a120c25b86df173a186a17dc53b1c721c92127c48b0b161bea033c6f50e1e050439f86110de21cec24086fd00ce20ec3cf82b5010e021411a8dcb046a119c17d4067810e0204042802d01061e6c416883700ce162c233824e8e770bfc0a085e10b3612742f087150b8e050406480c7017e1cec2b185d7064e1d1239dc5290e76153a3a4c49b0e751d1615583488e7f00b4108473b819202fc0438081005e006c37b837908720fc237bc0c9017e021c04085490ded18460a086110fa21bd606380bf0dea12640da46fb8cfe12e2308c6110ea61e2c3e782ff0fa6032405f802f00361f2437d849b0f9610cc1ba8737884a0d8470146fb8b16120c37d85a50102020c0c6810d0dd5184606380bf0c21093e15a85a51aa232ac68b824f0b6219f417b82c70422352a39ac0810056006c041812703191cce24d83f48e4b151c38946ff8102021413b82710a961bfa391c64b0ce11c86158811305791c7e15882bc8e37075430947198e3207940f587748e331d7c0f387b88e2f12fc26b4715818e021c2d3832701491c4e2a0882082831bc401682110e1e0bfc38987bf05fe0cd41a080810056006c042802d0106049c0c685c10902126c24c827703e605043b888270e921e6408b81e519b633841638ce482830ac40a0873b0fd6045c15e87090e21050615881411c9e0aec38a81170e66079439a47158ede07943cb41418b46163433a81410e2e045c40e87150f2d1c5e33a85a30e7e1cd438ac5470b610506339865f010e02040a087330e8a1cfc39a843f03ca114c67483cd19190506339865f0c620504388876f00d62032389c0810056006c04187c50e6e1e943e982b30e260af4339865f024e1f3c0c6848b0932113c21f87d08e27045c3e7414182822f941638bde8e2310fc227470f817e031c0da470d889e1c2e15e87098cea1b2a383c5df0bb51c1615682708a5f14342c342fb8b4a021404182fb165614ba381c0bf05591c0626385868dff006c01681f88dfb21742a0879e83bf16940ef46fb8a821f6a37bc43907e91bd604380830de7111423e46f18056031c09e46eb887e138627085ee8dd3180422646e783ae084a051c0510145077e2a082350e1e3d7c17a41dd83ba077c2c345e380be07042f1466781ce199a370c40906a2141c1c746db8a0e0e3236cc3bb08ca125c25546b9845a36c2359c1a702b91ac607386af83460342355c1a1066e0c7a351c0e901c2327a34fc03b0796023a34cc467075d08f6304808c80131024298828901b20f2c04786091eaa1a241d883b300120054188814f04791a1e7e9842a8cff1984310467981de03cc6454665831206e232ec05d1d6d196e02b8036814f13c42a4854b014d09ae0d3831e81c709ac07180a28c2f38ec34a4615830a171a307c4b90cc21c8a094c5e10b8d0496094801d02490df615f857509b50dce1b9802106f9180632f86208bd7127c24184b88ba714f41b64595860e0be229bc6190ca614da296c67f1c76393a280c49d08f111b624f846c89fb))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a427d878b186109a641581170f7505ee3c58c828197027c1af80630e821d2c096848b093a117421e844d0d861b7c25d409f88460e5c1cc8027013e032c0608029003206d43ef817b06ea209c24d85c707da16645ed409f813e009a0bdc3450f2d027e04480cd005200641ba880b013e140c1ed85970fbe171a04fc02900320dd420f80cb01821f44014801906ea202c1fa40598cfe12ea024c2c304d5009e3e380270846018c0248bf507321e2c3d240498f8e009c09f80490846314c1c8878b18b101263cb8065004e1f1c09f8c270f1631641348c1703820124014801906ea009c3e3813f07861cb407784230196030402c81b502ca126c04f83ed07ba2f4c62b80d9011e0d440bd4269804e1f1c09f877f06d1027e03280270f8e04fc613814700c61f7c13485c68093019401387c7027e309c0a380cb0182018c021804b00922f4c6298c170bc6027c1c285c7037609a619c82e718a20b1c3ee402788461f1c0318019004e10cc5fa80ef0f1631641c883ff06d2314c09681990e4e3114301804300922f4c1348c168c071e8c1e1873108661f1c0318bf501de1e2c62c842307fe0e44629812d03321c9c62286030c463d341b48065184e051c060805910161dfc60b81c10bce0d4462b83db07be10845e980d9168a02423d1c4330f16316421183910f9e314a398c43308461e2c62c839118a61cb41e187ce8e4f018c5fa8065184e09fc06f87268c0710cc3e3806317ea03bc3e5812c886710cc03487308bc700a400c83eb06e910ce211839b07320194219878b0f4636b470c8f3910f510ce211839b07321f1c01e80cd018201940318059004e17fc7a685e30f5636c469c8e1901de10cc1e183d707ca385466783510122210c12382431b99178e2ff86030f16178c3e3842307323d3401e802900320dd4065802507860f7c666808f02ca059c0ae8d5c8bc71f1c211839900c634dc07780651b5a17f401e8e1300fe0d442f1887b8efe362a40ac0ef1ecd1f2e0cc8f668c07108c1ca83990f16380a211c0cd0182108c3e586030fa62052301c4230f96033406086031c1e0e8c40ac4391c15180e3e584230f8e018c699813f01de205470681991ece108c3e587c700c634cc09f878b1c1603740328da91cb2180c79c877f1b0d205624e812c8f9f00a400c83748f971f1c211878b0b321f2c43d813f0f9e0cd43cb47cf90f601943e78dbb1c5a37cc70f827f01ba088440a47cf80ca0e8c3e78db91be2387413f80db102921ee0318d3f0746350243bc877073e0e8471648779c460e8c71247cb86821f2a434c1870b8d108e3e3842318a9210e03e81c50bcd108e0318bf901de108c3c58c7288471e5c0318bf9066a31840cb8065185a0d04624827f058e21a406f84231e12094c03c8c0902ea2f5a211c423108521a606580c103690906025824090af1f8c63683911905211e03285188fc70e5c3f1482d84a202423f6c4c709d91f5e2cc8e028f8f009400c8127108e1f5c41687ed0736166406680c10f8d1fb606680c10fd9214618081b2908f1f5c1cc882d072e16645f747d7905a1e2c3eb8d0f17d20e8c2cc8d109083018c41ec58108b920d633a82c0905b1e2c41687d71a0920b641a8399105920d63eb8d00905b1f5c5f148298b0a1172036c0db044209fc345865d0bfa000c0364827819a00a42818eb9014920860e286ac89bb1c8c26e481f850a3cf240ac19715e1204e1e683ae901f0c7c6304711890a1c42405c02900320de42a483748ffb08746c547ed88722fb23f1c39318d51f6626384ee8fab1f6461a47c7887234523b9c773071d1eae3d583a1072a383a3d5cdff0736381a3d1ce0b0f270e54701477f89d21e4a134c4e904d207da3bcc54d013a0fe23bbc5f5071d1dce71b83ae8edb0d441d7476b83d6151426e472d80f201fc3968bd307be315a393c7270cb91d763e98c548e5717dc727412d825a1e5a1b4cc55072e3172118c015000a08c2100c06318020e5c5fc412d8e9e17843bb80cd019603040328063004a00643ae8599025a1de417382e51d161614093845d096a08040da87df0932171c3d183690e56314c1c88c548e570e7c09f8d3086d30da41cc839f1a150da65f4839117cd0806407880b0fc6162c24585a5019603040da87df0df6126429d85c6825b1d743d587fd005200643bb877f06f21664096876b0eda207c3b9412d8efe1f1c27a87dd005200641bc806300b208045fa8c5318aa04b41ff834d07220e34395880b10261a841b485e68f8f00a400c83790fda1f543e3820318a631541c888148f8f1f1c40fc36518a51fb63f6876c8ffb1ddc3ae87ab0efe1664014801906f220643e9c399073e37fa3bfc7fd0efd1eae3ae85990f56019403180250032348409f812719dd1f362fe8ec9070d1eae0328c2684eb09d404747a38052006427283788ebb1d743b0c2eb08d51d762f08777004a00643d5859b0ec20e641cb87a30eba049c3e9876c8f471d841cc839700ca30d400c80270f461e540fc8c2104360d0462747a38ec20e5c0328399186a009400c87a310a2080c09387d30f991d860328019004e1d846168c77103e148c10f8c1b03f21e54428481f804a00643ae81270eda045c5f4476180ca018c1d1806b1b761d846a047ab8f561f1a40ec54b0b8d1eae0328025003211ac405876b0f56049c08b881d19e6) (ReplayFast.packedGroup 6 0x174782444185fe18521f9c0e508810fc61f985c107e1082e28386e11e4a082a558c39f008201ba152c2a501a12abe29d85ee955b0464727412d825a39ac7274645891210fc08a844f889e19140964aab863603424f9c9f315352aa6122827887ef020404383f6827304e41724aa7880e119c3b6479594ea1e524c4c58505c5236615983070bed02f624c80bc8d07121446c447d8d061c5205ec98908fa02f40d480d0877f0efc0524759899607bc277463d833a39d212bc23504ad14d631e853488d30c3c3ac8156845f08bc2344aa5834229fc0dd432b860e0caa127cdc7049e35e2550c08715412566184830712b12a8e05f82a6943f056c50f42f5846a0bd23accea50eb2092c05942c980620b22550c355006d2a7e01a80310b5239d475980cf153b140c052435b86b60ee22fbc5f70575284e14382f114252a6e183832c952f29d42c34a8f807a01ba4c9c48d1325290e0f281da8f37290c60b879b1add2a260f2861295070b94082858694ff030c1914a7b872e0e8c62a4a75856e29d2169c2d30b0d29a622c8586948729a45214a75857200da036c05f00d929a6113821b184d0e9621283a494c73174530cde9044236c252fc4490572161a528c09d0e6529162c282e0877b16341de4a439b361e6c622412780aa049a51cca59084a29a2284c0fd0a1128be06280cf0375289e15c82e0943b28746cd82251889288e24d80ac9313126423b49799312122c4bc4a1f889611e250ec223045a309a50cc9ab084a269a26ec4dd0575285e20c88fe917307ac45c4a158a4a24f2509c0f114e91bce24e86fa874f0e9c3794a0f81be10aa504c5830a29281e06f82831d2528161b38365149123fe04388fe904f0ac441348c583d62312337c48b1365183e307866e918b23144ab47d1822e17bc49c86c50fa1243e48785410a7a262a25fc4bf0a692646245899093fb079c43847f183d61c5e3f887168dcb18cc37249f7865a27ce30b82bc93d719b4316450b8406142a4f1c5dd0bc6277e20d85da93bb007c01881269147045c4b4489d913a228a4ebc2b10e15206608b88c88033006440c49d1882e2d424e6c4470b0d272e2128a4a936b01440c6470b822e1c2c3884993884a01624c8c48314d52626536849114bd260620b83ba92f3123452d4977822e1c424b4c2b11271259e24e85da92cb007c01a8374929729841b08a50928329cc2a0897e8edf126c2a4809b0edd0cae14a832a8f1712143c5493f882e1064492493b817e031c0dd49398b1a39ca49ac3550775074e0e981f2925b079445248d98b46236230dc61b0d260cba494c1eb1cad249e1aa83be924b17742eb490f952e15144c8416b891e05aa484c1eb03d22422485c06b0285241e0f289408c5318a43534905822e113a226c365089923c6108851891c3015c1bc48d9887e1ba2468c1e5126923263858454918b07a44874579856216442bc48b983d2241234ac4bd03c213ba317c6950c5e050a374c58b0dd122c60f588a585620aea41ac8350b61227629e889c9147228c2a2854312f1228e4c4854714c522762a0853f12ed1bbe37686ef0cea197c15f857708a5212e33986750cbe16c42b784528a6f1ef429b884a910f169c2c3487b8b3e016242bc03308c9211e17e8128908717742ed4841806209123eec0cf0fb920b60198021024d20ae15882be904f045c15e434b8a7a0d2a405c10d028a06323f6c5df0bad1f8e32f86ec8fbf10643eec245006a11923e8c577089d1f3e07484388f8f14a40bd47bb8a521fb2300c60108a51eae2a98a548f4b154c53847a38aa6270a3cbc13d08b91e5622485868f1710fc1a18e6f08991e06080845c876b112408543a981be0ea20edc3b503b6184a29cc4c10aa614e23bfc05707f11de636586750e3d1dd61b881f109e11dbe1b883f88ea704643a7c4550e971c2416045378b1a14da3a4c1d103f114de2d0853d0a6d1d064e1855313910ef62d283bc8a6f12fc29b40fb832603ea2f9c0dd0be51cc603c876e826306640984299850e0a6207ac0dd01e9080620f820082a7039c0a9472d808a20b2393c39b0fc51b6e0ca87528d53103436d466583461992236c48308d919ee143867a8d37066c354468d89361de20d5c1ab153513f624284fc84df0394137467f81aa1a6a301c0930d190db603d807f16722cdc03e8b2d12de2ca48038b410af60db20b0c5a902c200cc75e80cf08ca069c05244338bbe10ca2f1c5dd0bb11256283823088c301ec03e83b484b3216c12c87bc86db141c28e885284b316341b685a10a761e7430c807900fa125412c81e50f010db62d0853b0a96212c230836c88670c642ec4423806200740fc43db8b06146218ac0db046308c418a4369838a1d221a2c4ad095509a645f88ad06ce22d2100c39910ed05ee2638514826703642018132825b12247404109821211d473a40cd82023a7a065c0cb019a23540f488d8819b07940f388e08197232446881eb1195027e0ec8212804f141c3ba401980c600640138423013e1e2c5fe85990401027e06680c108720e6c1cc80630b32351200cc0270846027c1ca8399073600643c585991c4d027e00c87c7004e108c04f874e814305d4050409f8b3204b442b849d083e2104423817a8033009c2cc80188053121421f844c8033027c21187c7019604fc014801906f21e540bdc06502f6)) (q (ReplayFast.packedGroup 6 0x35dc10982d905aa10141a8839b01aa13d468d8d7f0712064414385f4818f1e0c115822d0046050405f801b010a00b4041851f0b7e166c0fc80c7054e07cc0648d471aee0b541788d7e818f031c05f885083f3031c05f8851045608b402d80bf010e020403b801b010a00b404182a703e603246a38d81196a35dc6c182d905aa10141a880d50076346c6bf87f7032203cc3c78287046617c2011c02302820bb2064c0bf003600b415381f30371008e01180c7019202fc56b81410a3e02fc15684090f05050628f8761028211aa0dcc225045a08ac6b6417b8c1a3c9c55f400982f60abc14b81f90a3e1d840648563018e02fc00486f7093606e2004c02d0426032405f843710aa00241bd8c36801302141d7808712ba020404184f909ee00246a643af875e13e427b8d94875f375427d8d9886f713ec63c42af852e02fc28f8761055905ee14b81f90a3e131c0bd8519019215942d3851f1cd2177416a82d10bb6115c3804297852e0abc06386f5063d0abe0fc802d0a3e0dea14bc1f9005a147c14b82af06f7131c47842af8bc603242b1429783f20abc42a80c90ad200b410a829713090abe06485650f8d0a5e27d83ae80cf031c033831e83f31c6414b82af018e147c1bd88590fea1d841918807060e006c01682130ef607e4614821f18310dee14b82af08f6147c27d837b0a42031c01687610646084c3c387650eb630a21bdc0c7005a213c3f9876106462014183821318510a5e157847b052e0ebc1bd80c90acd0ebe0648567005a08541d74297805a085414b837b075f30dc27b885486f713ec043802f0036021440b8379072630fc6348c6f050a10141a885310ab10a5e14b84fb1092205c292877a852f00b410a82970de22fca14bc02d042a17241d78c330baa02146118083180a30a4178819101e60a5c017801b06f60e4c1bc8c2a86f71f2439e87af13ae203214bc087185e0d442028083180a00bc00d81590c7218fc793829706f50ebe0418c050322021c6178351080a00bc00d846709521b5c36a8f27176a0dee1c383af07260f0c1bb8c2a855f0f343b482af0256147c1bd8427907a14521bdc71906f50f36043808313721c6439f851f0b52032406380870106109c2de85650a361c142cd437b81921592157c4f508f60f3422d876908be021c5fd8351080a02045e8802f0036020c222838f055e1a841bd8bb510262fda3b4c7190ed10f361e6851f0e321cfc063832701920b7c3f543cd89ea11ec043808317e22ffc5fd846708160d443b9808717f602045e8802f00360f0c1e6837717ed1cfe38c873e8ed3032406384b48e7f147c3b480c90e7e1faa3b4c51f0ec21e7c3e1875b0fe61d9429287e48eb7006c01681f9010a020c18388050f521d6c3b447c3803600b40fc80850106213c40087870f861d6e0f4875a8f3f006c01681f9010a02045ea8c3d183209343cf8c19017e08a41568c468f3f02fc1568ac08eb7300c1788c128e33147c73487fb017e020400d8085005a07e415682710f3e304c61c871904521d6a3fdc2eb02811e7e040808504e21e7c42e82350ff511ee23d884c8e0b031c754447b810630240428c41010e31c42b580c9018e147c3828e690b3616f42b2842718f22b4c23d88368e0b020405f801b010a00b428f880f0ec207e460d870501022f5c0428c41049a2a8c3ad82291891203e27a8141005a0844616801b122e0214620821f101e3d0440f480f810a31040e28083181202045eb80c7049a19ec407484d92a6213429087829373111423f48378a6220da4c2cc7909f230b24a9c77b003600b41098c2d043e245e0fc8c1a912f152427645d7895a175a445c307156e2a6a433c88b112e04644334909922e26e40f389528707015c1c149079212241c4c24ad98aea0aea072c3d901ca104421a427581b22afc1e5827495630374558450b8b22142a17dc55105f51f5e3eb8e268f2b1e5401b4a9d88361ac2259c4b30bb5288e1018a229483052c1f6854b01451f5652087d5184129065208221043a3612520cd75044e368a004cdb91b7a36740048cbc8543036c11682a0835b24940d685e294172a741aa80a489e7152427949e19482282c18589e0892b103424a49df81aa01c24ccc56113be158a4aec95d1b6e13dc6e1495d89f613e4715494f929e26640f2895c929f07a40f3894e95af1cfc0684ad580760232569cc7508ce31c2568c16102bd2b3e01d806e85ef104449a42b5856a0bda566c07d00f632a2565c07d04fa092474a42a184fa0a82564c54b09d926ee26389ba958f075c10846ad801e0054356498184562f7a314c3551301156627b838f0c521562562c11508a9298626685189293105c1dc486980ae2a82204ca1d14c10c5613f83148767252429f8932847706740ae414b831221a2048c54d05510026298828308120f2c004824b000e00141d8823916221ad2004c3cb049614c414180df0812002404886091eaa1a2411d814b07652b0e02d8fec9583021404082710eb52afe2028351070d2af619c83310b8d2aee0cc8136956f2adc34949678606259a55cc0db00e12ade5068ab585660bda511c2b50595287e1ca8e2683bb077412245f387fe17ca14cc19305311dd604e8a22897f14f425f47378a9a1dd2396c53d0e6d035e06b872c8ccb038433247598932287a30ac54b0eb1081602f82048b83) (ReplayFast.packedGroup 6 0x3440698159192e0a74647805f0202322c03d8105035600cc2e485d5194206541498c9d080e119c18686250951070e0e181c7853a323c0ac8c97179e088464a82d71925070e64d81c3193e0a746478299108232441fd805f0202322c03d81ab038e329420d8419194232740ca86f90399071e0e283fb0202322c0d580270a0e19543138af5032a071c6508351082e32720e1c299108232441fd80c502b2325c14e8c8f0202322c0d5802b0386104c64d8ca51942141c0ca86268533056464b800f055a327c5e780db19260cdc7ae41c78d3a2f3a0acc101191603b40188299038e3bac0ac841b08320eec6504159838e3bac14c85690202322c14e8c8f020a040c0188adb08f213d42978c9b1946194433d8193035603b401982f10c4e0564202845f0d37119464e4651844a2f3a23cc56305310eee64e86db05e219ea149c4650776125c23c41c7853215a40808c8b03260a74647805f00f606ac186878f05320404645819300f606ac14e8c8f00be15a4186802b004a003c1fd81c7194219440188c9f0526324c5e782210ac613d440f867a8ad30094015800f01a60ab40688415193d0a660808c8b053a323c012802b001e32942b480d3055a034464f84130822326c6508c9d08ce0a6233dc24519210a6637082990d3515a665281011916064c14e8c8f00be01ec0d585691e5e3c9c64d86a9192a2f3c1cd859919450a7636b829c8cf300c4109429d806208420d5c67b0062084433d81ab194a0a3c03441378ed204da0d5c67b01da00c414e84150836106464f8c9b194232740d5821505861be433c8c8915761da672d8abe8cf300c433d81ab042a2b6c08282df192e077433c41ab853a157427a8419193a106c6508c9b0cf603b4018800f048a32441438c97064e06ac161813119110a7633d8025005600c400780d1048a32441438c9704260a743b9473d8a26161a33dcc8f050a21046484679850e324231fc403051e3cba31dc2211571170664b873d11310ab606e8bce801f326c00782ac833b0e4407f400f886a327c1ff800f191e06740d08bcf1916325c06e8252886b033c0618438881f1c64649422b87ae10d20e3c40b193504d606d8bce801f067c00740698c72325a007c00f194a071c5e7400f9912003c10882c3179e32540ce81a30342322c33c8ca1192e01a455d400f839e075c648800f018606740d08c8b192e32541788e4b1922323464982710492240a034c6230c563cfc57a8069037e073c0eb8c8d192219ec12382490cce324a034c21309ea144464d8ca308160e6c1c6400f979e003c64481c7194a32543d4822a801f04d41618bcf001e071c0358ca5045606740d1871d0cf2328427a8c9b1576102c207400f831e2f3c007871d0dce085c646822b19220b0c1138769194a01f41448c93191201a419d8c9f0f1e03740ce86790b81003e00782ad833e3222007c63b194614446528c9b081a2f3c0078135979e030c10881cf191a089c64982ad00d32f3c64a82270682324a007cc9b194a13d40c782c3026a18ac57a838d071e01a400780130b820a3c144863f192d18ee5e780c3045a1f5464a422b991a08ac3e48ca2881f18ac57a838c8533189435241c78ad2067c0ce81a11912322c64b8299192a323c12980db01ba324c0e38c9e8533325402e80c30532036c3ea42998342325c14781a31942173c207819d191601ec0c7830d0c3a2d2c31d855b09ea085c37382c3053232423eace4b19251f2606785110ac51f1e563807d19211f0e16182108f7f037456147af81ce324a31fc63f19211ea616c8e88841b065c02e82c706fe3cbc7848f77002208321bfc00b001a0dfa3cfcc8905be325a14ecbcf1936144465180d3007e0e6c11580710c0a039c3348c9304fa092414e478f87fe326a3c3c13d19111dee0cc81951912047c64542199d9218e410c8c9b09ea14441c6839b19451dce64a889319191da610e8c9505b2323a32dc3570cb51d9664a82d919111d6e649822701be0a0c373829d0492324239fc6a3179e1be4113803f0e091cf61998c948e3322641a08c948e0b037403846f987322f3a378c5f1191e1be479386d509ea1c7236bc2d919291b561cc840d071918fe563863985aa3252313c07d104117d61108bce8be32f3c2dec0df051a08841cc849485ef0f5c17b4569881a326a293c527045a2f3a293c4f7072e0ffc1c686a70c4e149a2acc32102021486645819508f7116c65044098a0e0d34206838e879b2784515830514050ebe4f08309060e2752185c3af12b6258c1858972875f25644b0830512d90e261c483af11ae045c46a43af822604544a843899106219408c887e86b3045c4d442af90e221d408c8862854f2674215429b86aa0de214bc2971b1a36c410e8c5c852f0a5c112821f182d0a5e6b7822b184d08ce43588f3022e238a0aeca1d14c505063df814117de08846794107820e05720a0c14104462f7a0dcc7d5052e06e411987d5052e06e460a42978faa08a4115821f184908ce1118c1083f30e641c88c6c803f007c14d41f385661c2a0a0c225045a33b2064cbdd04522f82063c54d1c790206247835880ef04fc67f402d856627ca011c51f073621da004c009017e05040638023055a1bfa011c7830046050405f82a7045608b402d8087010201dc00d8085005a020c0f980c91afa360c6a38d81196a))) (q (q (ReplayFast.packedGroup 6 0x3282003c025001e04f46498071191e0b0c23d827f179e0884001840b0d461be40e381cd000e062c32a40018006034c5e7805b021603d464f8399000101c6012800f0dae04f2000c4a30002071a020c40b1d92000c5e7838d07321a8a01cc041073e1c12001cc9b000602e4038400380e2000c01c8c97001e1afc64a406385860094007812f0f0d000e0318c9f179e103c09a8003191e09fc11080f500d2329411883951932082c64e8411045503d62838069194901c62078003191e09fc09a8071194a103414c407180c601a464f4063881e000c647827f179e088409a800f0b7a01c41cc83ff194a08c427a80f5192202140688063191205343948136829b065c0c18c9681eb000c6478bcf081e088413f83ff026a0e6411884f50b7a329403880f5192e05340c18c8907ce020c29041838332060c650414d8006323c03e83ff179e0e64207827f044204d409bc05b094503d60018c8f038a01f41ff8bcf0732103c13f8221026a016c25183ff179e0e642078003191e09fc1108039040e195476a85fd0c76001c0c54039832e0722001c065081e04d45e7805b001e000c64f8eed193a01fc64d8039080a0d441138069191a3254652871d11263a2416c828309ea325c64481970eed00e60018c9f00ca003c01c8ca108262ecc0688c9100d2083201cc003193e103c012800f00d2329401c8283026a2f3c02d83110cc6003c1418f811eb900e60d581990f0d000e032840f179e003c01c8ca3001208b41d180d101ea326c2938ca50386106c20c82151942327416181ab0eca04dc55f800315ea181c0e340f59946326c27a8bcf081e08b409a800f0a4e329420c8c9d029a1a9c33481bb06520a841518c91048e17b201cc40f179e003c56d8c9b07fe0a7427a85110a1e329414182ad0072089c6468c950de2224c74482d90ab6325c1688c890b9e161c0cb8ca101ea327420b847111fd00e609a8bcf038e00e40038041007e1a7464c8c8d0d4e13a40e786691f7a07da156cbcf0bfa3b2436a429d9936103c1488bcf001e1c74646803f044e071c30286690eb6084c0e18450841b3294298877c83930b0c2ac8c88838f0e64382415987fe0e4435b40719936323c13f8061055a0fec2f88ca50832106c64e8ca100fe0d4437c8ec5004a003c0cc8c89179e2afc3538af51d42181c0ac80708387329420c8c9d0836328437c835100fe018415683fb03ae324413e8ec50ef606ae0cc819b0f3d0566161813c826301fc64e4105827a1164169406981d2009e20a8438804b00cc64d8027191600941fd840b080a328464e847308c90096012802b001e04c465081c3194a106c06886a3193601a464786f9005600940e18ca50262328454e8c9303922f3c18a84f5020a32240d5805d02b2071c25181970306325a0e4c1c3194a01a46478131194200940158a9d179e088464941c3826232840e18c93020a32240348c8f02b206ac64d85070419070e64d8069191e04c46508025005607245e785bd193d01a60e18c9b020a32240768031179e0e6433c84f5071a1a9472c821105861d1403441c382623284012802b0392327a0acc0250056003c06982ad01a2104c64f41318062056464787c302b2323c0828c89033206ac07681311e1201f44b78c90826300c409884f5042505660828c8903860b1c0ac8c968387326c0e18ca50a0e04146448199035603b4098837f1e1105660ac8c930386127400782c3192a0ccc4928324841b08342e041c382b2324c0828c89033206ac076800f0ad2071c78482c30385071e01881c682b305645e742998a0e17d40854159826a04146448199193606ac110810b09f6056465141c780fa19ea0acc5991929042e18b86ad071d009e0858027194a0094015800f0ad23da40138ca5020a32240c8807b193601740d583fb0832105430e8c9d193e2bd40ac410b804e32940828c89032201ec64d805d0356324c09a81c70c3a2bd40858419082a327464f815986a21be41c3410b992604d40828c89032206ac03d805d038e187431b810b191e05641638c970586009c652800f085a328419381051912064401985c90952117c233869a838f0414644810b191e05641638c970586009c6528c9b001e102c2168ca082b3326c012802b001e0a6464981350539009e64d810b191e141c0828c89001e056401381350262324c0e1c2c7192e071c64a4027993610340858c8f0a0e0414644819100f601740d58fbb0c3a3a8457a81c3192617d401341c3820a32240858c8f038632541638c9702b2003c0e341c385ae326a0accc9b081a042c6478507020a32240c8807b035603b41618f090263326c0828c8901da0094015800f01a60ab40688c9f0826104465081311939042e0a2810b020a00c40ac8214821700c408586390421042e082803102160ab409a8c9f1926084419d82b913f1042e0858ca30a22070c64d8ca505af103414ec105191201ec0c880ed03563c22085cc9b004a00ac007810b05330fec1ff86a301a1042e08281450a3e042c2b48c89032201ec02e81ab061a39640e183aa8217282428a85810215071e199831e80e3071c03841cd844218ec0e3c005040d070e01887c282b30ae41da40278f32009a082cc9b020a32940e3802b004a003c0e180d1053a323c0d580d30d461be424a8bce820b04140e18564820b00ac012800f0386) (ReplayFast.packedGroup 6 0x26d2226caab026d07e60fc8c83143e38b2100c5830afe16143af851883f308040fc8c76885f1c440f0874a84cb099415e85710aee1802216c5af0e9d073e10a84cb039e13ba207c3cb0cfd103648389088493092465b4327863e1fb419343e780f201fc65743bb932a0a545234285869a0a121dac9cd0f290a16030840d1e5108e6201842e838b0714142823880ef01dc62841bd810a06f21d5c1eb0e250ea6462891d03ce07a44ab438b80ea21b408c889486ff100c1d4436b8bb22a742ed432d8552379a169c2d31c6e2afa0e4c1c9065904b6089812c86b71c2438843058cda0cca15ac3051cf60ad21a4c1131c9e27ac485434594e614fc52d43338dbe1a4c196896709710c3617e830c864b1304285414d83d20532038c071115e046444643178f721c4218ac485087e046422742b5860a0ad2058c113092602c42bb893884e30acc0f48270862314ac2cd428b917e14f4461428785160a1c6c9430d860206da083c445095a0d142ed8887034e041a177c1450a0108ae0cd822a85d3122c22641f9872e07e212bc54104ad05be249816e85af088435c42d3880a1db2013c0eb004d06761ff819c84c7098c73f42cb833e3d7215dcecf08d10ab606a8ace854300ec4ef429f80f22b3214ec1a51d3502f622280bc85330ae4541427d85fa2aa2138c53d0e2d09ae2018a0684cb162c42542538a821fc211fc0e1053d028607080a08467092c56a423180a20d541ef837684570a3c74842198eba382a066c4ad068a210c0668724826f177c09b420d8b22288a105c2130e3a132c2774209896e3a243ec42078b161baa058c58b01610816294876083ff0b8409e41fd83ca079c4df41f7899e09120ebc24504e1075622d884283a3139429541cd8b16138209bc1370bb5072673c82ca838707a40c541ab87fe10aa0c5c58d0c3216c4325867515b2135a0c1c48b0b1a1f420acca0514960d8c52d414d8566137209bc5df06922a742ec413580aa20b41bc41318112092c127412f846604bc08a8119112104be4598113136104862498752815f1a842ff8387015e01ba085c4070d3103d60e383ff0f9902ee0f480bb058103062c68e3e81771c8c26c40b189260454270407580ea045408b88e480eb23d408989b280e301c44778113135901c608a811711bd01b620883d916a1019604384170d5d018e2dd85c30691012669b8d05027e3162020ca5d0a8629f201cc0650081009624981190f72115200ac4a5057500460ea892c801f1534528400d8b060b82005c40103361a2a003c3df124d001624b83f880070f7c05140018002000c0738c930502325c13e8c910506329413f8c8f01762f3c00282190bf9001600180e71926326c0008281192e09fc647873f0ee500060008c9b00060ffc35140018002323c0058c9505aa0bba000c00b192a0cd45e78001191a070400180d30016004400285fd1daa081c161800d0412001c644801504d608140c88c8a801b000464681c1002200142fe8ed5040e3254005800301a62f3c02d80630d160cd40064005800232345e7803f0022000c01c86a28003004401285fd0002195457a8bcf00061a8c64d839903fa071a000c0110006003c35180250bfa001410380630002326a002cbcf000a00e60e38c9a804b002c5e780071912003c64a83350022000c069805b004a2b6c76a800d0d16018c0c88199040e10a46458ca1037e32443598243047e05e4132836b14fd003603d800d19160124103400f8022000c06987191926003c19484a7002201b2007c7191926004400580071912000c5e7800f002a00e40cc8ca10d46326c2de86dd194901b600186a301a62f3c03a86f9193500e638c8c93000e32240368bce802b001c644800301a62f3c03d80b119160124756401180062f3c11087ae8017000c3d7800b179e0044113822101ea32340e78c8e8023000c0698bcf00b6001c6448c97032e00547978f771e1e00e464782c7021600443a240398016001c6448c97032e2f3c02d800301a6005434585fd1d1201c464640158016325c0038c8900060304012807d00fe00346488c9d002a32340e88869193203d401c85fd1daa042c7448c8e82170b1c10340f5979e08841088c8e8073000c5e780390d45005600580071912325c5e78227002a323c1638762802b1f1c005cc97002a323c07a810b1932009403e8c9103ae01fc64e8003018221a4646800b0586001c6448719192601c42fe8ef30e8901c603880028217000c3d780f500f6322c03f8c9d00fa324400186a302163b2409786e682172f3c1cf8003018a2b6c2fe86bb0242328c3738c950a1e0b442c38a0f08ea0f0c1ad40f5800e32240cb800301a62f3c02d868b1e5e17f4793810b0e3203d46498c990072089c646871d025f326c27a815882171a8c00140f5800e32240cb8bcf00b6000c069868b0bfa030405f802515b61c646498c9505a2010464680718e7e326a020c1cf0cb500560018007191207fc64b819701a60094007825305d2322c2c28e75179e000c0738c9304421a8c00380d3193611741cc813708e604c2003c00301ce326c6498071191e09fc5e78221000e17f47648ed50082042c07a8209002a0e2a085c0070bfa3b240208c9300e2323c13f8bcf04423b540128c9f07fe0e1c00a820705860c82020c0070bfa01c46478bcf0732327c07a845b0082)) (q (ReplayFast.packedGroup 6 0x309a01ac21902e100860a385a90b4e00847c78f830152285c052402182e200840198035044609841d5856b0abe0e4c1e0422386660c3c12d85570af6147411183c18b32043a199c03504210c961e0816e841b0bfc2d385df079105c645489a714220acc23a8a4f041a28cc2f08a4b022e122c464870b1c9e24e452686730cea14ec3598647064a23ac4ba86e502e20f4c524420d841a2964159830713ee045c5254325848e163423a848b0a4216c2106c20d14210c16245811706660af633686c3057908362ee881b134e0acc527820d13ce19144548137060a28ca106c0cd0a6a14a452a851f1262269c2ee88a90e4a19c4335864f0cee083418185d90aa20c9452b4535949603342ee89a71cd21c9c51982eb13ce24c445487250ce6197c3358677149e0acc24581170e1624144088a4d0ae60d7c2eb84ad0aa2176c52b8535060625d4106854b0f762952393ca4f134e0acc2ee88a9060b292c24583048e4b209c5254645915223ac527848f0bba292c3228a4d134e2ab433684a3066628ca09bc2eb026d0af615e8577120914d62a082350a6a393a252c29503ca095c2528a888e47260c14a893c8e3b07c40f7803680030004037428580fa0a241424719813e1cf428882d1040113e6030807f080a3cba111c4f90446251a38bc97d11a226ba389cc570e13316c2338c068ca3163441a431f81860c7a0d5c39103550ee61dc865111011be60d081a31085159e51785668ca30a5444443b9852a229a00ec01d0ca10d761ae83b88de328bc3e741ad80b6018462a4027804e06b2376cda9081636ba375c5290b35158e2b189248997152c26581ef09e11b962d48497092917ae2f58e770e211b862d385dd018d0ae62ef82b8826f0bfc09b43c989360f2236ec58b0b1a26ca1b8c36f06e20c6a36dc58b0b1a26ba36bce6b02e119be33789bc8dab28ec2458a348d7f0a544aa41e783ce3bc448641e783ce07ac48d44d989b20b9a18cc6bf10de07a443f42b9863211ea09cc2b9027104ee09d81a30b43262422e44d58b4a168444f416b892e05aa174c4d50ade0ba437646bf83d627f235dc545125116163d189c485d3197c17443b58b0a0ed204dc49b01361dfa347c8571ce917be06f80db18b1071658881c488a70d9c22944898b3e17ba15dc5a90b4e3914052826105763e9c347416d891205b2038c16500e11ae60f2898a874b0d841d246b78e461daa359c2ff0cf11ac66758cfd044e2fba277c4ef0af6171a357c615048904de18c8136851b250c246893282670a3409941bd8dce06f2356c02301991aa64c3848b12fd0b1e1638c648d4f169c0ee46a39112151c45646998d322a2a326c5890c9913ee27d88a8838f00fc0e3469d944a122c50d4485932229e42428a6c8d37150c2d8454f87c6153a34cc545130d19ee53b87a514e519e62d487c4840f168c103407780ee34ba331c46718fd196e19a80a48ca300cc1bc463b89360dca163cc01058e30d227dc4fb117518de31b8c268c7304fc699461d8c3a295a27dc425115913de27b84f909f6384227bcda909ee36ca1bdc37b185a13dc61b46379b520e646d6462786e608621bdc4f906f507e66b78cbb049a364a000c03d00760002011c02303f118662e5855f072215aa29ec53d0c4d086610c86190f263162313cc5d1c320e6470746258a5211aa30ec7ab14b118663e9839118a5185e72e87ce8c031b940a145f98b161864325836509aa15cc37445f583ca247a2f8c57308a50bbe2a0895482d73a0c177816a8bdb07a445245d589d21a322e8c899089d17061108dde8b7b1a341d5800e874b01ac1d2438b871601d445a450b8a7e22b211cc0df047108ce06a8232858b03a416244c98992142a1f3c07b07cd06160c281248b5f16e42da8aa886ff0a0c1bf42098a52082207ac39901e904c614881308b07038452045798b1a15e22b4c5a50e25156e3a089c48ab314fc5424327882610541934493892623d42478a6c8927122c24988f8879b0ac41ce43af875e0f321cec49302322322011c0230e4e319c1ce8c728a7b29ec62c839b1c15149e2d285a11459148652b854112e91466180881c8a170dbc44b450189c60ed2270c943091624da26ece311219135e26b80a489b3262404f44d784c20aea260c30d04f112fe30986170ba1083e107851888df167c2d08a988537003c3468057053505b60b6846e897308d425f447b93321762129c2b304a50dae2ef833706d5019e18c806708f5072e31e818c837b072c1394019803206f2226c01908990ed600c83b486d700641b54137803204da032c01900c912a600c865a894f006454b41ad803206b2152c019054911ee00c8aaa876f006454e40bd803202f21d5c01915410c6e00c8a7485e7006435841fb80320bca0f9c01903f5034600c80d0806f006401b4183895a0c6a066c0cd1495041e089872a819b07cc0c183ab092e17740668e69076e175c083850d0ac503360f98183092e03321d5c5a7030628442ee80c714a6293c4ba8545091611d41d589a686371114421831b0e0e1d643cb418388ea292c524847b149e22a40c189a6894712b438344958a9a211a0f9ca4b142229344d381f3115111ee2a18a5288f312b44214305822e0c1415e44758b4a2842238c5f9097511a6384882a88a30884692444f860202742a6827a815702ac037405580aa) (ReplayFast.packedGroup 6 0x4fc6778083024a06bc44c401981060c4c04183470056348405a8c27027e33bc2438da5032e017465d80d916be06d40b281730882352c07980191b5e100407d8d9304be3a9200cc0d900f202d46d483ff01f6364c00c80651b6636ac14789c70d3d00ae65d819f008a020c09e802b018a03646d48061033e13fc677811f1a96059c09e80ed0062054c6d280fb017d011665d80471b4e020c042808d02ca33bc02180d900f2107c613805b08b2116c6d486371b5e1bb413a8dab010e0d5405e84871b4a01140cd828700ae1a2c0fc823c817b2d7c0ee408d99de04e4161819f016a06cc19483371b4a07fc11d82b71a96059c50980be810b011c05e8da68107107c31b808502ca32ec613803b1b36020c6b7879b01ee1a443824083810a059465d80471b4e309c01d8d9b01b2015c0418dab06aa039c06f85ff1e9a08cc06b808c81cf015c27481f506ee1d2438d4083810a059465d8c2700760f2c1fe808281af364c12389a2817b03e40934085984e0214059c06b02e1021605a8e471b5e10046138d9b1976107c31b803b01b21c1446686050c0e19a431a80850855022e1d18170810b022c0db83290545020e06c82a7011d011e65d83d106be107c0598047090e020a023c0c5184e016c06c807916be121c6d28085048e011c7a68899068e0cfc05e8f31031e067c4cf8d21050e04fc12f8cef030a171a05ec33f068e091c02386091b4a03145af81af054a02f4143828f04be36cc2e38441076e10640bc8cef1b5e36ac1208d4a817b369406c8079016a1a2c0058197032636bc6908d4b082e040405e863c810b02d415540839b4a020c04280871a96364c1f882f10fcd02ce6138d9b1976039c1e8860d0cfe035c12380b281cf3c9c070c19d1b51034e3168142818b100c2008db3076e36ba061c25d048502fe1228d92816b038465d80e91b5a36a41ff80e7016a031406180bf184e0bcc6cd810b01fa03ac0698da7026613a46d580cd096a117c16940d381d236b406981ab0d7a3c9c0ce40eb9b3635bc075869101ad04ce1aa84e911c1042e1e180e701c232ec0748dad079636ac1e886291b4d039e0738da881fb02d40748dad01a61a1c06f40e7818603140748dad1b5e07ec65d81331b5603f406180c503f632ec0738d9b0216030c06280e91b5a07ec65d8c2701ce366c20080b50cfe18347938f6b01be03ac0ce838d1b4e13d4274852a826703a46d680e71b36030c06281fb1976309c05a810b02f6103a085c24704a202ce12580b31add03f61e183d1126a369a075cc270f36071c6b740df85ae0a8205ac0e90c6d02ce1c08d9280c7116c69040158cde005405a86d50d3a03ac25284e0802b19bc00a8493090a16a417f85e1079225e200ac0b30926121424082ff0b5204a405a81eb0d3a0acc0758235002a0c0c2314015816a08d424281eb09020054148806301be076c33881450ca60e9c1a54015856602d40f5801504ad037e05a81eb05d6184c45880de81d729cc2458a9281bf273c24589d2816b1aa44bc80b50dca121205ac6a9092625e437080b4816f259426540b589260c0424086d50d3a02d42458a950a4226f205ac3011366148453b40b394de122c545403f801e0e2c01f40ad919e24540898874807f13cc2a58615000e00fc17e85c707d609f2053cceb17de0874679403f8a961f64279800f024a0d7c05382c3007e05c40568523126e24ac4698025123502b65388a291386009447e403f8a961f6430a84d319d62fbc0568ceb17de00fc123821319e607040f686491daa10a41228cf6815b08741058cf2814f0bb42cd404586360b82003c57b0a96001c26484ed008a0f9404bc5cb021e05c41cb856a808b16a42bd85a7021e135c1eb84650ad6172c20c83970a2a187412d4007814e001c0f78244800f029c4b7800f02c20db42dc85a90afe15ec2be83c30a96091c216836f15a214cc2ab805f000e09ec0ab8261008a0f5c3ef86030b96096c0ca8132800f25bc2ab805f010a16a41e18247000e025c1f2825d014a02d42e5830f07fa037c10d827f015a096c0f9856b0b9a0d440858195156502b6135893d029e24aa053c57b0e6e16e42d4800f0a9602b413c80a7078e001c13040ad8b7216dc2a584e907ee3f340598277015a0fe420880eb01a102ce27485a90b4e003c1e1824710be02dc7518e45014a157c56880b3016a17347cf8ae7069e042c5d185570d6a14c40e240b78a9616dc27483ef050a13a4007885f0aa202dc573855f15a202cc18781510c3215ac77c82f10326056a05bc4e9001e217c1e185510af61474791816106da2b44187856b0aae02dc07e4285a01a096a0adcb85050903f630c837f0b95003e2b98a2f001e0b1426480fc801f003c074853481fb126c37b815b0ae628bc232850301f90b162b987cf0baa17420adc5730e3a174207ec573013a126c180815b08961d640c682c5034603f434683130b0e138c22745738ae616bc27487750d1a10443e745af8936027422783010a9610842be857b0afe16bc54f842d0062049c0c645738d5e1c6c1a383410b3514d621c800e8a430c1c04e8a9b0d2619b45068e4f10162ad2132c58b04c913c624781130dae1c8215fc2bf0dde19cc26d84758cbe17c215ac145056910b627885b50b0d0df608b842d06f90f062748372866711cc4a442238b121b6a054cbf505be)))) (q (q (q (ReplayFast.packedGroup 6 0x1e09282370592108c00380c681bf1adc458403d90ce00f4473811711b90376240849481b713ac0fa40d9892207a42a18367057d035e1138d8681ab1be47ae40c583720012061c7fd18b103061b2837c817f19d456c40bd822e099205dc2eb028d02e608c81e9058202ec23a8672816302c444a40b58b1a03042b485b10522078433e822f04e502c60f48004815b02b408a8117119502263cd8005810a0494002408592560206040828d000a043448d85a505660ecc49c4081923624ac002810d1c9e19b434980810bc217744978a9b1299020648d8005021a24ac15985a5126e005418b893d0b52031c26e8938804b0d6c38f400590fa24dc48d8117128600942ee8305125e0204042893d08f2128c19a892316020012042c91b11a60c544954081926e246c4a185dd060a24bc3c181370169009643e89371236045c4a18015129a167c2f5893d004a248c040892f0bc202e4002c91b056221f44a188d31cba02c4278839d0f9e14ec04483d306be00144994025928624dc0b8891b10fa045c4a685eb127a005404288d3036e39743b082eb0f9e2f8c495805b073e0092042c59f123602f42f086b30a76021205ec91b125e00b449540b98d6614ec4b440b59246246c49b89d7030624f2057c1a1027502ae24884528147033c193408f899e083a046c36102e1021649c82b31255020649b83090b1e167c2c58943002a183c24e849f127a1114042808d11a604540408715158a11c43498697079e190c330816b1265023624c84ab056a24aa042c47d0d9500862d48021077d020e295876080e7148c0358c3480df12e417d82f480cb0eec4a640639a5a313c09f8cfc80c30ee443e405b8b323412027cc450b32313a026c11708d22042023c5c118a101164a78911120207ac4904043875225144c681e5138100c618c8030807b045408989968077080c00040118b1a0042018c885111e079443c402b844a315200cc54b0c2a002e1868aa88003010c01d81650016067c0188cef016a2d7c613803d00021bf47ae80690fb60ca46d9801904aa32ec01583c307c20f8c047845b031a2af43048daf023e369434282c3045500ae21880428033035412a8cba800300c4677803d008600ec0b280011b5636a41a8806100fe00645af802b157e02bc65d8af50c3e05d43038d4b00e62a3c07880db0bce04746cd81e307e635bc027826e808718dc6d68043000236ac6d48abf15ea181c0188cef00322a3c613403b8016067c05a81b4801734846d480011b5600c46778019184e00f40058045157d002e0188cef184e00f401d8d2101de00046d58da906a21014030807f003218dc0348db3001636bc0cc87cb002e188c31581bf176a2bd41d8838f0c22155432e80db01aa366c0618cba808b1a9457a8e590c0e02ac40a403b9a4200ec6d683c3086100ee1e180011b5602d41e583c51976369c028823f014602840b28d4b0076010e06e8c26807706440188cef01de36a40008dab0076188c7878ed109f205542338daf034607ec20d8db305060a246cd825d1b2500ee0c8803119de006440a400b816a3942000c0b5000232ec005841107b210da005c00b1b59004e22f84648017002c6d38019002617f401d40138016011c6d340018112309c06a8c270016369c0188cef003236a437e80010bfa3b2477980ff01721bb440a80628017004c0058cba80270f7c00c80e50089002e00582f71b59002e61380d9009a36a41ff803119de010c1aa80190be601bc77585fd0bfe181c7648f4d0c6a0e1c009805b1a42116c6d7800b1a9606540b38771011e117c1e1892680170d546d4804d01b200640188cef008601bc303863507fe17f476483870026016c69081a508b636bc22c8087016a047c005841901a1002e6d483ff003200c4677804301b201bc2fe8ec9071a018403c8db309ee36c40328da5051e002a032c019006233bc02180d900de181c31a8f6b16be121c0918d9b09be08e439880cd094222aa02dc0190be639641ff85050f96352c6d785e50665013620f863680772ac46134031803200ec6d38c27006236b455885fd008f3b240704031808e00ec6d38c271b5200c42fe8ec901fe17ec3764031803200c2023c03b0df9011627d8dac8077049c00e8da900322d7c2848c2709be138c6d88297073621ca018c2ad009a32ea015c351080a1f341564019816a00646d6802b086a06d2015c0191b5a00ac65d8c270076035405a8b5f02ca1bc421c843107f6104420a83c3093636a46d5808f06a2182434483b10c221254752402b984e00646d6804507b236ac1f483c3005605d46a5818119de03c40c4816516be04fc69082cb0062116c55e84211b5e36946cd840708ce0a0406d85e8808b00642188dac805702d40da8c27033e01146904019816a00ac0da819f1a4200646138045827e0134677402b9b520ffc0308019083e02d45af8165030205d40c48cef1a9603c4613863701ba04fc01e8d21033e06ec018802b1b4e0d3422d8daf008a36941c3807b0d423c9c768863f02aa36cc23381fb083236aa022c189007a2af40a9833908b203d40ae879b009e139c13686e28063065422d8dae80570ca461380dd00f62d7c0158abd084236946cd80fb0502364c3df815d0f3613a4131402b80a202d41c283ed1ade028c07182671b361e6c5658d92803300640158d21184e) (ReplayFast.packedGroup 6 0x20e16883da80e716041da406b91721c5a020c497000500ae0158e0e800f05c4218853c8007010400183c302e201ac2128431000e134c1b18a1506e61f5a003c9b7000605c4535836100e6005445b8007130501ce00183c3010629f42a580b7041208540028083041222dc0b889f5150200ec2cc807280d7005445b8003010605c44f889bd14da0ac408b83611191001e041811710321d3c15885f48007178403582ff14ba126c04283c9001e15242bd81470b3213b427780070592072c04a80030cb502160358171116e29f44db8085018229aa041c06b008202ec17f85e101060f2452e8a79136e041c3398a2114d6393c08b88b6820f195c02087610a3e05c40028a6b074a22da041c10709ea020c020410780821d8428f8107150a29f44db8a2104e20012083c5291501010651b89b7020e001402081e911b22882084c2b1061217da05ac3070169041e53e817100d6041c4c1800f14ba156403581071306003c53c8a5d0082167c2c68992820f041c54382470652042400281e5097e2882083c5c9008102fe2a1859f0c9a02fc08a407186ca05c2035c9b7144201ac51b88f700820c1c08388b680d722dc03882eb024a26dc0898171000a01ac5f141138226045c47740c183d20302038c015116e26dc0b8800511ee01c4485862d0cda040438f89ec81d3079c35c40cd840600ec2cc8cf2817328644de406786021482031c141027e11440314023817239a421880670046001415c80cd09d200d2066c2170dea0dac3cd40b980ce177c19a847a804710c406683730172008a068c52b1cd1019e37c85df026e249438388430aba0cc4355833500ce1bac07480d0826f04dc09c85a708ae1d7a09cc7610a2210ca09bc13713c60eb409c8599096e0dcc35641398bbe1bac068c6270199019e06886ff00cd04de2ef83350dd60334218862681fb093c07e8249198901fe1bd807e82670054085c1eb021504c649c8577039901e62d381d2802f01e400b412d80f2179a08ec0791e11046603c8e9481b3159428a40ab86ce07a42a180d90aea15dc26d87e30155043637585bb1375042e2a2818a8173166410c4041950e22dc4db85dd14f2010405c8a36808322dc0208a7d127a26dc08589f5056200545358a21150e26dc0b88349103223dc1b0820d14b9042e45b883b150e26dc0b8893d021604dc510834911ed042e51b8a87136e177445b8a7901730c145354041802a29e40b880410a4a0012020ca87136e29ac0b8836509a6042c35d85f91306010437088f701720012085c3650ada16ac17441098e4628da039c2030586073c0394101822e0af207ec24f026209346be4081872205c203fcc3518ee141c643407d802a15a203dc295000901e603e808100f601fc03c80fd0f6a1d443d9843f02d903f608485dd00fa040407e810b104a1d0c09687e88217042c4198803060a1d1a085c07b00fe01e40854109908a03f403e807b00fe01e4084883f02da10fc418410980f601fc1a986411cda11b441c807d821201f43e0807d010204043a887a7137a0d4c3238697088611e203ec10910c201f451285dd00fa04043f087e9060a1ce203ec08100fa1d440868755022e1cba03ec07d00f601e44de811914d901f6084807b00fa0d4c3208f5f08c20be418184790f8104260808109101104661928460822b162434d410980f601f442280fd06a619047af85950ff103f63ab808182020202067c11714d9020607e80cf00f60424040878d11161e22084c0cf0f221f8403d807d0211020607e80810ff104263d381db03ca1d9a040c30700f601f417c8a0d0d260cac04040fd81fa033c3d087ff00f601f43e08a430f0903f607e80cf1d4a0a7c2ee85a7002a09640a540fd821224fc07e811508e606a43474115927e177442181a70d1e05dc33c4109819e01ec03f807d02123a946a94109819e04242ee85a702fa05fc07e85c6821301fc03c807d1d4a330a067c1090232033c1f3829d02661174224863c819f04cc0848119022a033c44c871a819f01f403c829f15c6033a08ac13302121f7c49281390646045409989250212046403d807f00f232c46598cad0b9e047209cc1090fb904ce0d18109023204cc4e8807f00f201f4661841d07cd04ce370854d096a105c209873282130054084885b001e01fc03e853682130c0400a81090bba096433c411d8ffe20fc41883430da619f423087c0821304244224119813a0472084c11902e1033e14e882908ba0d740678108823b01ec03e88451046123442d87f90a7e0ef43de411990461094246807b00fe01e403e880910c2216c3fc853f0b2a0f5432c8680822b1f7420e410b86861b340b741018216040408c882f0906096403d807f00fa0d0c3c584fd0da20d7c329811d112a04543a882ff02661ec424d8129138a169c2e987c10f6e14e43dd8852826701fc03d878b06c21eb208ec07f00f60d0c369867d0d9e1b144bb84610e7104663da8747104a045c3f7810d8a5a1182085c101106626f4536874d022e13f2080c10100f601f442287570ff2216c24787bd077a150429f879d0dca208a080c2ff0bc203f433c40ff8a22084a07ec01504b103ee67c8d29027e311207cca91040627ea07bcaf904f503d618e84b281e7008c0b840f183ce262a075c53d02e1039e17789c481cb29a417140e3843e2602070c5691141)) (q (ReplayFast.packedGroup 6 0x16942c685e1022e034c3858e4f0126061471d8aae8103005417f80330bc229b451282b3010222f408b80d31192024c4a5807107922a32040c8bb006629b400a858d0bc2045c06980811c9e024c0c28e3b0a761222054c59f0066178408b80d30bd604c4049810080a7014c4638053015229dc01980c1002a045c03888c881830acc15889da8153014c17f85e10182005401985e108de280453789d70212228a029c14700a6030c17f8033000a02cc054849b004204a40fa8c1703d2079430540c385fe1784060c147079202b60b980a980ea00540198c5901a629b404ac9cb14b5014e235807505fe178404a8625000a085c0a38001079213ec06183c100a50256019851f002a0a2c002859f038622fa040c033019e0c5c5364075835e06c472885e1086210e424d841102c201b401082ff05760f24094854f018101b60a584490f0101a60b6806902be05e2034cc7518e2119c60440498bc201b2010c5e10042031a019c049006615244df854d12aa2254002804b816605440fe81f51842166460b4033817200ca024c9bd0066225400a8a19000a26cc059804b137e0124014808100d2049403a8711026e0104094811517c501a62f082ff0ad60f22024c9bd00661b7450c80150bc21b2c32f863300920bfc1e480210b3a039c310404980922252025c005136600540a8807100521b1c325872d1389012603a81428053178422a802900da0e2a01dcbe302ae3402019c005015a012422d8459112a02cc064803b0ec2047c63b8c83190a303c218843508160f0c09e84ff0066040c5f7858700960074636834d00d213d41c786a1176a2a9c63f84110db101a6024803b0ec2225406480b3015a320c21a813d086213fc5f784590206161c268804b8ec217842638549042e10ec61a812f040600f201dc8950092032405984590bc216640d68c5918aa10c421a8069027a13fc0818be30b0e012c3128549042e10ec097803b0079012e07685990bc20c4400e84230a5e041c6298c1718be00041a684090096070404a4069809222542cc80b308b6315462d8c59019211642f0870701b60c440348c5f015231442e789c8815313d4161812b024602a40fb8c3b138a0da4298865518ae2bd417b840918a5036e22d87070b320814034855b18bd032604b8599028d02b602484590a3e025c3b0800502a2147c01c89bf04021c02024c0490192147c23581b10d9202b43e7841313c611740be8038815b032428f809700920bfc2f080db015a05444df89b3079202344d540db8192147c235803906821d8444a8005016605446268c6b137e08a4104854b01b6307a064c049112a001405981b10192025c3b0846b19061f3c36484150316146c03f82c7133503260d7859918b21f3c209841108ba315c09c844902961c22056c91505fe1784038808d12320f244894049912a049402480c9015a1664059838b17dd032644a80490682049405680b30716050406440ad912a01242cc8125015a185c0bd4049824a185c02440cf819e26f208ac5990b86171408740a7814e038e07181148283166417583411d120502031c165024a166417584d317de053c211834106423a24031414f8b320d04358410f812e0cf40944097826e043c04b856b029e157c17b82ba80f3015c03c418b842e1d7c2c0851482fb16047ce851482f305e460640c182fa0302084c137020314ec0c24007802a001c01c80b302d2034c538403982d2270a003c51f02a200e44d289bf036e2264003818b001e1afa01cc51f02a202cc2cd85b30b7600e451a8a3d022e131c3dd8be30a12049a01cc51f02a202cc2cd85b30b760054734800901a629bc53b84c70f76043408489ef000e226452f837100720572069c1170202034a084c58f05620c24084821f0391059e6e281571b7500ae000802b02ba0cec0b3417d8e26056c0be418b816631120c4c4bd1591061617f813b0b8d05160a2805e83070234014413f982e347409f8ce2817700140fe80ba8303055c31c8d0082d705ac0bfc71302ae05f67068d5908ce38220b3c16702aa057c62c416782ce31720bdcbed1a2a0554687417998f6119c64041759c0631640ad8e0a82e702cc002416b82d6384a0b8c491011a11520b7c0b3182d05b66428663181d05ae70b84671ab905a60a9800482cf055c70c41618272017a0afc39702e1056e1ca817082af0e640b84155873605c20a9c52302e105462928170829f0e4c0b8414d874205c20a5c45f1ce9000e23f8002828b12bc001413b8932000a09cc445000504de2d4800280cf126c03340738afa01ca02ec5911ce1005e02e8016825b0d8c0b84119937a28942068568822b2f741128ce080df07ac30986710cd6194c7af82b300dd044e256800281ef10940b840a58c4e05c2050c98f052a28fa04cc29513c901b6359800280bf11dc001405382e210c410c4021804216d417f816904e625bc13d8099089e091c18781470aae017c13f8f6f0b520ca419a80a1014a057c5a889d11eb63b841fd81188043051c2d48021066a02940b8805300da08c430c405386820bfc2db85a90b6a03dc13b884100a6072a010c00f066a0bac010409d9d4a2dba04dc09d061a153407b827b0136108c2de41078a1e161a060ce051c02119c6ab40bb931625540a6896a816f088400240ad815a0aba04ac12d0d41021632889690089) (ReplayFast.packedGroup 6 0x1d602481f5006203540b7406f821a003c3b78f86809f0a6c0fa40478b26001a008c0110862009406b82170001004603a8005002e085c0a38011018e164c015401180023b940248047143a05743cd807d00de14ac27482030022013c04bcde302b6378203ac0171cd2034410b86e1009200143cd84e9006a177403a8439012e11ea06bc0d7000a299c10189e881af03dc07c8004806307d401880611af903560fe80f08143028400240cd81ae378a065c529096d032634c8118818728e454a40c190860b3c443409993ba084a008c011013100ae008802a8143004405040bd80221c0a056c01101a9018600880608157004455240a780221bc2051c011113102760088162812f004418f40918022159a042c0110ba10206008833a80fb00441d7406f80220c2a035c011012101960088a2e80c7004449d405d80223d7202dc0110cc9014e0088a34809b0044191404b8022229a024c0110551011600882ec808700444b8404189d20e0a01fc601097500f600889a480530c3400881bc804b00440db81750022316400280251c3208b444c8de6804b00445cf8593004a0c040638373078213942c1889904f5009601480248067049c09a84df0a1100a60b98c58804b0044030832c800f0044059800718b9008e00881f5008601941548b46804329b40388a6d002a02744de4017836e0046010801705fa00440118599012e00cc2f0838b004a2074014803f085e0102014c023004a166400b854b005200441c58125000a0bac019805b042e029c0f08121011a27a45338169019900960148033004a00f4158839d011a01c4532403d8022008c1c5800505d602040194025806600a400880230716005c0028599012e0bac24a8041004a226c4ff815100c500a600880230716005c0028599012e0bac019886d11d200a447d81e9015601c447680dd009900a60028023002221b4059838b002e04942cc854b17de054c02d88fc802f0044002802305d600cc00b80210052236c47481e510da00540264029800a008c1758033073a048415881e512bd0086008802307160014175803311ea22d44f78721016619cc3188142802f00441c580050066008416086730c62005c45a80b30285005e0088023071604942cc801702b6053468840178022005c1c5803300420b04339865f0e2202343188011071600a40a188ac80531524056402186be005c00280230b3200cc0f081e509e625fc046897a802f001401980e9002e07d4008812500420e2c0a68bdc8043008c0fa8011024a16640198b5719d61cec0998388802f008c0fa8011024a0bac2cc8033002e008400f802919d600f439d80df071100a60118011024a0014175838b0422038a010c011024a0e2c67340178022008c1758033008a01ac1e680ca80230bfc0118599012e00cc2f0801500220f24010890f002e01ac2b48a1a802f004401080230b32025c2f082ff07920bac01980170052226c45f88a11186222403781df118d00a60118599012e00442f0852700420bfc1e4890f00660bac00a81170109005e00880210046166404b85e105fe0f2400288bb130e012c54540118022012445d8017018222fa00bc049002a001401980170cd619cc32f802911121a8c0f280e08053008c175889b116a166404b80330bc214642a5813b00b600a42d1843f11820d7c0c48578802f00cc01182eb0092226c45a8011000a166404b85e1125a222428c854b0276016c46080170d82060a00bc591000a080c21f85a30a9600cc158867700a615e402e82cd0222046c26184c5032e005a024c02305d600cc02486cb0cea01f44f781171c9e276203ec0490d9619d403e80bd14d901f6002803300921b2c33a892d0022008c175807d017a25fc2a5805b042e028a05ec827006501f6002801100fa10c4059808d01ee0dcc635407d800a00cc02486cb0cea17b45374049802202f4024807d14de29b4060c00500461664218812d02a203dc1b98e2680fb01f401940bd80460bac019807d13dd012600880050046166404b82eb0066178402485190a9604ec02d8217017a25dc05140bd94da033c38840a394e2080c0028431016603dc6184049802200cc051804900fa25fa051c033143601f608b81708093001401981e50022151c03e4011802a0bfc00280230b32025c17580330bc2296c4f488ad022e028c05e8711102204ec024853b02b2299440e801112f502f6019802305d627a44568a5b022e1de2056c041015901ae0358032815b008c2cc810e814716b42b8856f0e1a00ca01fc0230b32178401f405b80460bac104405380461664019882b0d2a15e2011c5e10b36014c0118125015a028c02d40ad8046049401d40a98166034a051c0230c2d01d605189e280a70e2c011c2ff002a014c01186e10bc2169c1e48e690a3e01d405481b109361cd4226890f006602f426a893f0dd21a0c21e8144815329bc0198a1b12fe094c539407580ea0d7c01a409d819e2322040c9e9015627fa029c0150102030406180a914360304040805301860054054859f015a1d8428f801505fe00cc2f0802114e625fc0858235013a29ba061c0810182167c02987610a3e005417f80330bc222840618021118622240858235117e027604e83c8818722b445a80150066163427d808d10f612ec29d86df0d8600a2060c8c71462005453b80330566))) (q (q (ReplayFast.packedGroup 5 0x76000811302720302009c5a7010e24fc1aa80130272129a00dc001003216642d38049017a07c430a8073001a006c53084c7094d006e00085990092185400c81f1017a009c2ee85a708f60b3c2808006803300042cc801b0092027400c401b8002166400d884308ae0034062401b8002166416a80c48023177407a400d8002169c16a87190bc5002e0228000800f00042cc80f28003000400585dd0dd6003410985a703b2115c0088025000e158a008c001009e177400586eb0b4e00440068e690426076422b84df056e039418e813900da259437384e509d205fc1ef84c1009203f4014400d8002013c73485a7001a10c4012803309f6008401d400d802200040278e69001a002c2d384df06e229a4172400b8036013c1b9806b013a012400f801d0015006e027801f003600ac00e808880570004734801101fe0b7c2f1401d8002004400d804f003a007c00685a709520b6c0ea4029930e22244bf8043060a255200dc0010bba013c1c1837306be39a428f85a7026a005c0638029027e243c05d400d809e006c0178379001a1bdc24d870e801b00bc00d8375009d001e25884151249000e1348071011a0d62000c017015600440a38001000600ac018800d05ba00d42878006806b0394008400d8022003428e4031814e028c01284fb0062131c294806f0a2d00ae055800100220b9c05380a3004a00ac27d806f0063026c014402b8156000c0538025014600440a382c3000e00d4019803b01f601dc0c085ef0502317c5fa840301de065c08e4007800e0012014c0490061000e7ce8001000616fc180859b0dd601240fa85110111000e0558001002200a401582e705c22914513845b056e032c01a80030c7601541d5402b800214440754029802202ac01481a9034a1682014c0010022051c05580eb0b2614a4286851105320b9c52280350296116c31d805f0b8e0f740234001800201740754001828e0004019804e8043033c2188021004a045c04a400180022f8c2b08c5f1dd200042b08c5f0cf600a408b89c88053158462f8585022e19ea000c02b000a00940ab803501d607440208d87019a08740248029000100ae0028093002210d4040804d0126116404f80010f3600ac1108041012d017600880af00b9013602684d880eb01a40ab808b1c5238bc2338d64800705ac001404f814e00d2023c431014900862188a1900490046002804f0022008437580471175008605180a7004a013c4de801700ea026c27d89fb15160ac4010407583ea00c4206816e809f004400b8005014e01f40278529001e01bc024815c809f013c042807480fb0054218802501ee13ec05c80a914b5) (ReplayFast.packedGroup 4 0x16640004003800216640538001008a001c00680190012005c09d849b0005001e0068065002e0064005801d0b8605dc0c3801b003e14544878581099a001c1fa801504460a4c37980c8800f0dcc003401f801600240328564803b0004005800900ca165c00e85c70af6036200ec01d0002003400c81f50cce031200ec001001a002c16c853b00320054111801d0036032437d849d084d0076005800900ca144c06c401380a6004c30d401b8012167c011400d8002019400b8597008a0024055800d0d1a282c063400d8002011400480ab00c6019400c80a3000e282c0a48083011e0d5c254803700a2075a001c5a30446005444e800300b2003437d4003802a29b43418003040d006600080450012019426380d88027014c03d897e8023014c4bf807b065d003624f80c28013000400482d5001a115c42140098002166400880090706028c0624011815a001a004c0ad00020064271801d00ae004c2d38a5f00220414275801b0bba052c00f800900f21a9c186845d103a016c13b4009800205a40048599088e115c039871d00d201d40478155014237c200fc0010b4e00642718a5f002200740a580570026006c2cc801f08ae210c034807505aa059c05b8dfa803f00042d3801909c613ac00d85dd00f2221c353830d059e207413b805b1085)) (q (ReplayFast.packedGroup 3 0x2fa004c003117e225400388c70162012c0048061001712fc4504009800622540038017118e012c03388a0800700242cf80030016045c2c68015001a2504009400d80160e2c001811700a60054004859f06020034537854b001e286c1a280b4801b001402981e911b2286a004c0030016045c0038a768007001405980071392000c04889c300720024643400b8016001c00289c9007a2684059862f1535002e0058005002a02cc0698143007e005c3168631139619b434b801114b60b040f0808480170014536801501510026000855309ea15442c28a7311860014059811702a613d403f809917dd001e004800a8003) (ReplayFast.packedGroup 2 0x200340038003112a231c0048889000a01840f2800a801300242a58003000e231c2cf8015112a00344618011001e0c0428580b5114100460018007118e003444a838b005a2282006c003009500260038003112a231c45a88bf0162002445682690922))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28671 : (runProg 6 (evenMask 217) (s28671,get4 s28671 0) p28671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h68 h76 h80 h84 h87 h90 h93 h99 h107 h108 h117 h120 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have good : Claims4 f s28671 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4420 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z919,Z5498,Z919,Z919⟩,⟨(R u7 Z1986 7),(R Z6762 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3353,(R Z7742 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4771 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2348,(R Z6875 u68 68),Z2348,Z2348⟩,Z3595⟩,⟨⟨(R u65 Z424 65),(R Z5058 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R Z6131 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2629,(R (R Z7130 u28 28) u99 99),Z2629,Z2629⟩,Z3830⟩,⟨⟨(R u80 Z689 80),Z5287,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1768,Z6488,Z1768,Z1768⟩,⟨(R u121 Z2961 121),(R Z7515 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4540 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,(R (R (R Z5563 u56 56) u93 93) u120 120),Z976,Z976⟩,⟨Z2031,(R Z6804 u68 68),Z2031,Z2031⟩,⟨Z3422,Z7784,Z3422,Z3422⟩⟩,⟨⟨Z295,(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),Z295,Z295⟩,⟨(R Z1207 u56 56),(R Z5874 u68 68),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2411,Z6898,Z2411,Z2411⟩,Z3644⟩,⟨⟨Z465,(R Z5096 u84 84),Z465,Z465⟩,⟨(R (R Z1601 u87 87) u93 93),Z6216,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2670,(R Z7217 u28 28),Z2670,Z2670⟩,Z3882⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1834,(R Z6560 u28 28),Z1834,Z1834⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7583,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4251⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4648,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5646,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2091 57),(R (R Z6822 u68 68) u99 99),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3451⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5976 u68 68),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),(R Z6972 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨(R (R Z567 u16 16) u28 28),(R (R Z5172 u84 84) u112 112),(R (R Z567 u16 16) u28 28),(R (R Z567 u16 16) u28 28)⟩,⟨(R u80 Z1649 80),Z6292,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u62 Z2781 62),(R Z7276 u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u1 Z814 1),(R Z5407 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u117 117),Z6656,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3207 126),Z7621,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4727 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R Z5737 u112 112),Z1107,Z1107⟩,⟨Z2299,(R (R Z6849 u68 68) u99 99),Z2299,Z2299⟩,Z3531⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4946 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1389 u123 123),Z6052,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2590,Z7082,Z2590,Z2590⟩,Z3762⟩,⟨⟨(R Z650 u93 93),Z5221,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1723,Z6416,Z1723,Z1723⟩,⟨(R (R (R Z2873 u87 87) u117 117) u120 120),Z7371,(R (R (R Z2873 u87 87) u117 117) u120 120),(R (R (R Z2873 u87 87) u117 117) u120 120)⟩,(R Z4130 u84 84)⟩,⟨⟨Z864,Z5438,Z864,Z864⟩,⟨Z1961,(R Z6737 u68 68),Z1961,Z1961⟩,⟨(R u126 (R u124 Z3303 124) 126),(R Z7689 u28 28),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩,(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4459 u56 56) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z940,(R Z5513 u93 93),Z940,Z940⟩,⟨(R u7 Z1993 7),(R (R Z6772 u68 68) u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3372,(R (R Z7748 u28 28) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z247,(R (R (R Z4781 u56 56) u76 76) u120 120),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R Z5839 u112 112) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u62 Z2358 62),Z6884,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3609⟩,⟨⟨(R u65 Z431 65),(R (R Z5066 u84 84) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1560,Z6148,Z1560,Z1560⟩,⟨Z2633,Z7143,Z2633,Z2633⟩,Z3861⟩,⟨⟨(R u80 Z693 80),(R Z5299 u117 117),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1788,(R Z6508 u99 99),Z1788,Z1788⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7525 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4564 u106 106) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,(R (R (R Z5578 u56 56) u93 93) u120 120),Z983,Z983⟩,⟨Z2052,(R Z6809 u68 68),Z2052,Z2052⟩,⟨Z3428,(R Z7821 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z4846 u56 56) u76 76) u100 100) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5902,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R Z2427 u43 43),Z6920,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3651⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1606,Z6244,Z1606,Z1606⟩,⟨(R u124 Z2694 124),(R Z7238 u28 28),(R u124 Z2694 124),(R u124 Z2694 124)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z746 71),(R Z5367 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1876,Z6580,Z1876,Z1876⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7590 u28 28) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4676,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1077,Z1077⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z6832 u68 68) u99 99),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3488⟩,⟨⟨(R u71 Z326 71),(R Z4904 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1359,(R (R Z5992 u28 28) u68 68),Z1359,Z1359⟩,⟨(R u121 Z2541 121),(R Z6993 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3713⟩,⟨⟨Z606,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z606,Z606⟩,⟨Z1654,Z6360,Z1654,Z1654⟩,⟨(R u126 Z2815 126),Z7314,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4020 u76 76)⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1927,Z6688,Z1927,Z1927⟩,⟨Z3211,Z7637,Z3211,Z3211⟩,(R Z4324 u100 100)⟩⟩,⟨⟨⟨Z160,(R Z4745 u76 76),Z160,Z160⟩,⟨Z1114,(R (R Z5751 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2313,(R Z6857 u68 68),Z2313,Z2313⟩,Z3550⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4963 u56 56) u120 120),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1393 u123 123),Z6068,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2602,Z7089,Z2602,Z2602⟩,Z3778⟩,⟨⟨Z661,(R (R Z5231 u93 93) u117 117),Z661,Z661⟩,⟨Z1732,Z6440,Z1732,Z1732⟩,⟨(R (R Z2877 u87 87) u117 117),Z7385,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩,(R Z4140 u84 84)⟩,⟨⟨Z879,(R (R Z5461 u56 56) u120 120),Z879,Z879⟩,⟨Z1966,(R (R Z6741 u68 68) u99 99),Z1966,Z1966⟩,⟨Z3320,(R Z7695 u28 28),Z3320,Z3320⟩,(R (R Z4383 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4488 u100 100) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u71 Z2007 71),(R Z6793 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3380,(R (R Z7753 u28 28) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z270,(R (R Z4794 u76 76) u90 90),Z270,Z270⟩,⟨Z1182,(R (R (R Z5844 u56 56) u112 112) u120 120),Z1182,Z1182⟩,⟨(R u62 Z2365 62),Z6889,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3614⟩,⟨⟨Z450,(R (R Z5073 u84 84) u90 90),Z450,Z450⟩,⟨Z1574,Z6180,Z1574,Z1574⟩,⟨Z2646,(R Z7156 u99 99),Z2646,Z2646⟩,Z3874⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1819,Z6516,Z1819,Z1819⟩,⟨(R u57 Z3033 57),Z7559,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4587 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R (R (R Z5585 u56 56) u93 93) u120 120),Z1027,Z1027⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6813 u68 68),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,Z3437⟩,⟨⟨(R u7 Z308 7),(R (R Z4862 u76 76) u106 106),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1239 57),Z5930,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2444 107),Z6929,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3665⟩,⟨⟨Z514,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z514,Z514⟩,⟨(R u80 Z1635 80),(R Z6256 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2735,(R Z7249 u28 28),Z2735,Z2735⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u80 Z798 80),(R (R Z5377 u90 90) u106 106),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1894,Z6600,Z1894,Z1894⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7595 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4698 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,(R (R Z5692 u100 100) u112 112),Z1088,Z1088⟩,⟨(R Z2160 u44 44),(R (R Z6839 u28 28) u68 68),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3503⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4915 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1369,(R Z6008 u68 68),Z1369,Z1369⟩,⟨(R Z2556 u117 117),Z7003,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3738⟩,⟨⟨Z618,(R (R Z5198 u90 90) u106 106),Z618,Z618⟩,⟨(R u1 Z1672 1),Z6380,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,(R Z7333 u28 28),Z2825,Z2825⟩,(R Z4059 u90 90)⟩,⟨⟨(R u65 Z843 65),(R Z5423 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1937,(R Z6714 u68 68),Z1937,Z1937⟩,⟨(R Z3234 u64 64),Z7661,(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4340⟩⟩,⟨⟨⟨Z164,(R (R (R Z4752 u76 76) u84 84) u90 90),Z164,Z164⟩,⟨Z1123,(R (R (R Z5780 u56 56) u106 106) u120 120),Z1123,Z1123⟩,⟨Z2332,(R (R Z6863 u68 68) u99 99),Z2332,Z2332⟩,Z3568⟩,⟨⟨(R u1 Z392 1),(R Z5015 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,Z6092,Z1461,Z1461⟩,⟨(R Z2611 u122 122),Z7101,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3789⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z5244 u56 56) u120 120),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1757,Z6460,Z1757,Z1757⟩,⟨(R u57 Z2944 57),Z7495,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4160 u84 84)⟩,⟨⟨Z909,(R Z5481 u112 112),Z909,Z909⟩,⟨Z1972,(R Z6748 u68 68),Z1972,Z1972⟩,⟨Z3324,(R Z7713 u99 99),Z3324,Z3324⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u87 87),(R Z5541 u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2019 71),(R Z6797 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3386,(R Z7761 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z290,(R (R Z4809 u76 76) u117 117),Z290,Z290⟩,⟨Z1199,(R Z5859 u117 117),Z1199,Z1199⟩,⟨(R u126 Z2384 126),Z6893,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3619⟩,⟨⟨Z459,(R (R Z5082 u84 84) u90 90),Z459,Z459⟩,⟨Z1586,(R Z6196 u28 28),Z1586,Z1586⟩,⟨(R (R Z2663 u99 99) u123 123),Z7182,(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,Z3878⟩,⟨⟨(R u7 Z723 7),(R Z5321 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,(R (R Z6544 u28 28) u99 99),Z1825,Z1825⟩,⟨(R u124 (R u108 Z3117 108) 124),Z7577,(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩,Z4224⟩⟩,⟨⟨⟨Z35,(R (R Z4639 u56 56) u120 120),Z35,Z35⟩,⟨Z1046,Z5631,Z1046,Z1046⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6818 u68 68),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,Z3445⟩,⟨⟨(R u7 Z315 7),(R Z4882 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1277 121),(R Z5956 u68 68),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),Z6953,(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩,Z3677⟩,⟨⟨(R u107 Z535 107),(R Z5167 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u80 Z1642 80),Z6272,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2745,(R Z7255 u28 28),Z2745,Z2745⟩,(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R (R u80 Z808 80) u112 112),(R (R Z5397 u90 90) u112 112),(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨Z1919,(R Z6632 u99 99),Z1919,Z1919⟩,⟨(R u126 Z3199 126),(R Z7613 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4292 u90 90)⟩⟩,⟨⟨⟨Z88,Z4708,Z88,Z88⟩,⟨(R Z1101 u30 30),(R (R (R Z5706 u56 56) u100 100) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R (R Z6843 u28 28) u68 68),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,Z3519⟩,⟨⟨(R u7 Z338 7),Z4931,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1375,(R Z6028 u68 68),Z1375,Z1375⟩,⟨Z2584,Z7026,Z2584,Z2584⟩,Z3754⟩,⟨⟨Z625,(R Z5208 u93 93),Z625,Z625⟩,⟨(R u65 Z1695 65),Z6400,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2848 u56 56),(R (R Z7355 u28 28) u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4121 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1954,(R Z6725 u68 68),Z1954,Z1954⟩,⟨(R Z3259 u123 123),Z7675,(R Z3259 u123 123),(R Z3259 u123 123)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4762 u76 76) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R (R (R Z5820 u56 56) u112 112) u120 120),Z1127,Z1127⟩,⟨Z2344,(R (R Z6868 u68 68) u99 99),Z2344,Z2344⟩,Z3575⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5039 u56 56) u112 112) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1471 u30 30),Z6116,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2620,(R Z7118 u28 28),Z2620,Z2620⟩,Z3821⟩,⟨⟨(R u80 Z682 80),(R Z5264 u117 117),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6471,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u57 Z2948 57),(R Z7502 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4171 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5490 u112 112) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1976,(R (R Z6757 u68 68) u99 99),Z1976,Z1976⟩,⟨Z3337,Z7722,Z3337,Z3337⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5502,Z926,Z926⟩,⟨(R u7 Z1987 7),(R Z6765 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3355,(R Z7743 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4774 u76 76) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5831,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u62 Z2351 62),(R Z6876 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3596⟩,⟨⟨(R u65 Z427 65),(R (R Z5059 u84 84) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1553,(R Z6132 u28 28),Z1553,Z1553⟩,⟨Z2630,(R Z7131 u28 28),Z2630,Z2630⟩,Z3833⟩,⟨⟨(R u80 Z690 80),(R (R Z5289 u56 56) u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1771,Z6492,Z1771,Z1771⟩,⟨(R u121 Z2962 121),Z7516,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4543 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z977,(R Z5565 u93 93),Z977,Z977⟩,⟨Z2035,(R Z6806 u68 68),Z2035,Z2035⟩,⟨Z3424,(R Z7798 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z296,(R (R Z4825 u76 76) u93 93),Z296,Z296⟩,⟨(R Z1208 u56 56),Z5878,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2415,Z6899,Z2415,Z2415⟩,Z3645⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5099 u56 56) u84 84) u120 120),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1603 u87 87) u93 93),Z6224,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨Z2676,Z7221,Z2676,Z2676⟩,Z3885⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5348 u90 90) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1837,(R Z6568 u28 28),Z1837,Z1837⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7586,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2093 57),(R Z6823 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3452⟩,⟨⟨(R u71 Z320 71),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,(R Z5980 u68 68),Z1341,Z1341⟩,⟨(R u57 Z2521 57),Z6976,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3708⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1650,Z6352,Z1650,Z1650⟩,⟨(R u62 Z2789 62),Z7280,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6664,Z1924,Z1924⟩,⟨(R u126 Z3208 126),Z7622,(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4312 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4733 u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R Z5739 u117 117),Z1108,Z1108⟩,⟨Z2304,(R Z6850 u68 68),Z2304,Z2304⟩,Z3545⟩,⟨⟨(R u71 Z363 71),(R Z4947 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1390 u123 123),Z6056,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2596,(R Z7085 u28 28),Z2596,Z2596⟩,Z3763⟩,⟨⟨(R Z651 u93 93),(R Z5222 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1724,(R Z6424 u99 99),Z1724,Z1724⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z7377 u99 99),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R Z4131 u84 84)⟩,⟨⟨Z866,(R Z5439 u117 117),Z866,Z866⟩,⟨Z1962,(R (R Z6738 u28 28) u68 68),Z1962,Z1962⟩,⟨Z3317,(R (R Z7690 u28 28) u99 99),Z3317,Z3317⟩,(R (R Z4374 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4474 u100 100) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,(R Z5516 u93 93),Z942,Z942⟩,⟨(R u7 Z1995 7),(R Z6773 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3373,(R (R Z7749 u28 28) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z267,(R (R Z4784 u76 76) u90 90),Z267,Z267⟩,⟨(R u7 Z1146 7),(R (R (R Z5840 u56 56) u112 112) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u62 Z2360 62),Z6885,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3610⟩,⟨⟨Z436,(R Z5068 u84 84),Z436,Z436⟩,⟨Z1566,Z6152,Z1566,Z1566⟩,⟨Z2635,(R Z7145 u99 99),Z2635,Z2635⟩,Z3866⟩,⟨⟨Z696,(R (R Z5300 u56 56) u120 120),Z696,Z696⟩,⟨(R Z1789 u43 43),Z6509,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7526 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4570 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z986,(R Z5580 u93 93),Z986,Z986⟩,⟨(R Z2053 u56 56),(R Z6810 u68 68),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3430,(R Z7822 u99 99),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4848 u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5906,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2438 107),(R Z6922 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3658⟩,⟨⟨Z493,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),Z493,Z493⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6245,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7242,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z6584,Z1879,Z1879⟩,⟨(R u62 Z3181 62),(R Z7591 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4683 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z6833 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498⟩,⟨⟨(R u71 Z327 71),(R (R Z4905 u84 84) u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1363 u28 28),(R Z5996 u68 68),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2542 121),(R Z6995 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3715⟩,⟨⟨Z609,(R (R Z5189 u84 84) u117 117),Z609,Z609⟩,⟨Z1659,(R Z6364 u28 28),Z1659,Z1659⟩,⟨(R u126 Z2816 126),(R Z7322 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u1 Z828 1),(R Z5418 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1928,Z6704,Z1928,Z1928⟩,⟨Z3229,(R Z7646 u28 28),Z3229,Z3229⟩,Z4328⟩⟩,⟨⟨⟨Z161,(R Z4746 u76 76),Z161,Z161⟩,⟨Z1118,(R (R (R Z5765 u56 56) u106 106) u120 120),Z1118,Z1118⟩,⟨Z2316,(R Z6858 u68 68),Z2316,Z2316⟩,Z3563⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u124 Z1427 124),(R Z6076 u99 99),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2605,Z7093,Z2605,Z2605⟩,Z3780⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z5232 u56 56) u93 93) u120 120),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1734,Z6448,Z1734,Z1734⟩,⟨(R u57 Z2941 57),Z7386,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨Z882,Z5463,Z882,Z882⟩,⟨Z1968,(R Z6742 u68 68),Z1968,Z1968⟩,⟨Z3321,Z7699,Z3321,Z3321⟩,(R (R Z4384 u93 93) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4490 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5537 u93 93),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u71 Z2012 71),(R Z6794 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3382,(R Z7754 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z271,(R (R (R Z4795 u76 76) u90 90) u117 117),Z271,Z271⟩,⟨Z1183,(R (R (R (R Z5847 u56 56) u112 112) u117 117) u120 120),Z1183,Z1183⟩,⟨(R u62 Z2367 62),Z6890,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3615⟩,⟨⟨Z452,(R (R Z5077 u84 84) u90 90),Z452,Z452⟩,⟨Z1577,Z6184,Z1577,Z1577⟩,⟨Z2652,Z7160,Z2652,Z2652⟩,Z3875⟩,⟨⟨(R u7 Z719 7),(R Z5309 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1821,Z6524,Z1821,Z1821⟩,⟨(R u124 (R u108 Z3114 108) 124),(R Z7568 u28 28),(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4623 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1030,Z1030⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6815 u68 68),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3439⟩,⟨⟨(R u7 Z309 7),(R (R Z4863 u76 76) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u57 Z1242 57),Z5934,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2446 107),Z6931,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3666⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1637,Z6260,Z1637,Z1637⟩,⟨Z2738,(R (R Z7250 u28 28) u99 99),Z2738,Z2738⟩,(R (R Z3980 u76 76) u84 84)⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1895,(R Z6604 u99 99),Z1895,Z1895⟩,⟨(R u126 Z3195 126),(R Z7596 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4699 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1089,(R (R (R Z5695 u56 56) u100 100) u120 120),Z1089,Z1089⟩,⟨Z2161,(R (R Z6840 u28 28) u68 68),Z2161,Z2161⟩,Z3505⟩,⟨⟨Z334,(R (R (R Z4918 u56 56) u84 84) u120 120),Z334,Z334⟩,⟨Z1370,(R Z6012 u68 68),Z1370,Z1370⟩,⟨Z2560,(R Z7016 u99 99),Z2560,Z2560⟩,Z3741⟩,⟨⟨Z620,(R (R Z5201 u90 90) u112 112),Z620,Z620⟩,⟨(R u1 Z1674 1),Z6384,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2836,Z7337,Z2836,Z2836⟩,Z4064⟩,⟨⟨(R u65 Z845 65),(R (R Z5424 u93 93) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1943,(R (R Z6721 u28 28) u68 68),Z1943,Z1943⟩,⟨Z3247,(R Z7667 u99 99),Z3247,Z3247⟩,(R Z4344 u112 112)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4756 u76 76) u84 84) u100 100),Z165,Z165⟩,⟨Z1124,(R (R (R (R Z5783 u56 56) u106 106) u117 117) u120 120),Z1124,Z1124⟩,⟨Z2336,(R (R Z6864 u68 68) u99 99),Z2336,Z2336⟩,Z3569⟩,⟨⟨(R u1 Z398 1),(R Z5016 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,Z6100,Z1464,Z1464⟩,⟨(R Z2612 u122 122),Z7105,(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3799⟩,⟨⟨(R u80 Z679 80),Z5246,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1759 u100 100) u106 106),Z6464,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u57 Z2945 57),Z7496,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4166 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5484 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1973,(R Z6751 u68 68),Z1973,Z1973⟩,⟨Z3326,(R Z7716 u99 99),Z3326,Z3326⟩,(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4504 u56 56) u100 100) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),Z971,Z971⟩,⟨(R u71 Z2023 71),(R (R Z6799 u68 68) u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3388,(R Z7776 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z291,(R (R (R Z4810 u56 56) u76 76) u120 120),Z291,Z291⟩,⟨Z1203,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1203,Z1203⟩,⟨(R u126 Z2394 126),(R Z6894 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3620⟩,⟨⟨Z460,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z460,Z460⟩,⟨Z1589,Z6200,Z1589,Z1589⟩,⟨(R (R Z2664 u99 99) u123 123),Z7204,(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,Z3879⟩,⟨⟨(R u7 Z725 7),(R Z5322 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1828,(R Z6548 u28 28),Z1828,Z1828⟩,⟨(R u124 (R (R Z3119 u122 122) u123 123) 124),(R Z7578 u28 28),(R u124 (R (R Z3119 u122 122) u123 123) 124),(R u124 (R (R Z3119 u122 122) u123 123) 124)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4640 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,(R (R (R Z5635 u56 56) u112 112) u120 120),Z1047,Z1047⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z6819 u28 28) u68 68),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3446⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4886 u56 56) u76 76) u112 112) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5960 u68 68),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R Z6961 u28 28),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩,Z3689⟩,⟨⟨(R u107 Z538 107),(R (R Z5168 u84 84) u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1643,Z6276,Z1643,Z1643⟩,⟨Z2772,Z7259,Z2772,Z2772⟩,(R (R Z3996 u76 76) u93 93)⟩,⟨⟨(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R (R Z5399 u90 90) u112 112) u117 117),(R (R u80 (R Z809 u76 76) 80) u112 112),(R (R u80 (R Z809 u76 76) 80) u112 112)⟩,⟨(R Z1920 u117 117),(R Z6636 u99 99),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3201 126),(R Z7616 u99 99),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R (R Z5714 u56 56) u106 106) u120 120),Z1103,Z1103⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z6845 u28 28) u68 68),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3521⟩,⟨⟨(R u7 Z340 7),(R (R Z4934 u56 56) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,Z6032,Z1379,Z1379⟩,⟨Z2585,Z7039,Z2585,Z2585⟩,Z3756⟩,⟨⟨Z632,Z5209,Z632,Z632⟩,⟨(R u65 Z1703 65),Z6404,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2850 u56 56),(R Z7356 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5430 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1955,(R Z6729 u68 68),Z1955,Z1955⟩,⟨(R Z3260 u123 123),Z7676,(R Z3260 u123 123),(R Z3260 u123 123)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R Z5824 u117 117),Z1128,Z1128⟩,⟨Z2345,(R Z6869 u68 68),Z2345,Z2345⟩,Z3589⟩,⟨⟨(R u65 Z418 65),(R (R Z5044 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1472 u30 30),Z6120,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2623,Z7122,Z2623,Z2623⟩,Z3823⟩,⟨⟨Z683,(R (R Z5265 u56 56) u120 120),Z683,Z683⟩,⟨(R Z1763 u106 106),Z6472,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u121 Z2958 121),Z7506,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4172 u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5491 u56 56) u112 112) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,(R Z6758 u68 68),Z1977,Z1977⟩,⟨Z3341,Z7725,Z3341,Z3341⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4448,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z935,(R (R (R Z5503 u56 56) u117 117) u120 120),Z935,Z935⟩,⟨(R u7 Z1990 7),(R Z6766 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3357,(R Z7745 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4778 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u62 Z2354 62),(R Z6881 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3606⟩,⟨⟨(R u65 Z428 65),(R (R Z5063 u84 84) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1554,Z6136,Z1554,Z1554⟩,⟨Z2631,(R Z7132 u28 28),Z2631,Z2631⟩,Z3839⟩,⟨⟨(R u80 Z691 80),(R Z5292 u112 112),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1777,(R Z6496 u28 28),Z1777,Z1777⟩,⟨(R u121 Z2963 121),Z7520,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4559 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),Z980,Z980⟩,⟨Z2041,(R Z6807 u68 68),Z2041,Z2041⟩,⟨Z3425,(R Z7801 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z297,(R (R Z4834 u76 76) u117 117),Z297,Z297⟩,⟨Z1222,Z5890,Z1222,Z1222⟩,⟨Z2417,Z6900,Z2417,Z2417⟩,Z3647⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z5107 u84 84) u93 93),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1604 u87 87),Z6232,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2682,Z7225,Z2682,Z2682⟩,Z3886⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1844 u44 44),Z6572,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7588 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4256 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4663 u56 56) u112 112) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5649 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z6829 u28 28) u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3454⟩,⟨⟨(R u71 Z322 71),(R (R Z4900 u76 76) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1352,(R Z5984 u68 68),Z1352,Z1352⟩,⟨(R u57 Z2522 57),(R Z6982 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3710⟩,⟨⟨Z599,(R Z5182 u84 84),Z599,Z599⟩,⟨(R u80 Z1651 80),Z6356,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u62 Z2790 62),Z7285,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R (R Z4012 u76 76) u106 106)⟩,⟨⟨(R u1 Z823 1),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,Z6672,Z1925,Z1925⟩,⟨(R u126 Z3209 126),Z7625,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4734 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1109,(R (R Z5740 u56 56) u120 120),Z1109,Z1109⟩,⟨Z2308,(R Z6854 u68 68),Z2308,Z2308⟩,Z3546⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1391 u123 123),Z6060,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2598,Z7086,Z2598,Z2598⟩,Z3764⟩,⟨⟨Z652,(R Z5224 u93 93),Z652,Z652⟩,⟨Z1726,Z6428,Z1726,Z1726⟩,⟨(R (R (R Z2875 u87 87) u117 117) u120 120),(R Z7381 u99 99),(R (R (R Z2875 u87 87) u117 117) u120 120),(R (R (R Z2875 u87 87) u117 117) u120 120)⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨Z875,(R (R Z5440 u56 56) u120 120),Z875,Z875⟩,⟨Z1963,(R Z6739 u68 68),Z1963,Z1963⟩,⟨Z3318,(R Z7691 u28 28),Z3318,Z3318⟩,(R (R Z4376 u93 93) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4476 u100 100) u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z943,(R (R Z5517 u93 93) u117 117),Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z6774 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3375,(R (R Z7751 u28 28) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z268,(R (R Z4791 u76 76) u90 90),Z268,Z268⟩,⟨(R u7 Z1148 7),(R Z5842 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2362 62),Z6887,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3611⟩,⟨⟨Z440,(R (R (R Z5070 u56 56) u84 84) u120 120),Z440,Z440⟩,⟨Z1568,Z6168,Z1568,Z1568⟩,⟨Z2640,(R Z7152 u99 99),Z2640,Z2640⟩,Z3868⟩,⟨⟨Z703,Z5302,Z703,Z703⟩,⟨(R Z1790 u43 43),Z6511,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7529 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4576 u106 106) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z989,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z989,Z989⟩,⟨(R Z2054 u56 56),(R (R Z6811 u68 68) u99 99),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3433,(R Z7825 u99 99),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5918,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u107 Z2439 107),Z6923,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3661⟩,⟨⟨Z496,(R (R Z5114 u84 84) u93 93),Z496,Z496⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6248,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2729,Z7246,Z2729,Z2729⟩,Z3931⟩,⟨⟨(R u71 Z751 71),(R (R Z5374 u90 90) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1888,Z6592,Z1888,Z1888⟩,⟨(R u62 Z3182 62),(R Z7592 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4267 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4684 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1082,Z1082⟩,⟨(R Z2157 u44 44),(R Z6834 u68 68),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3500⟩,⟨⟨(R u71 Z329 71),(R (R Z4909 u84 84) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1365 u28 28),(R Z6000 u68 68),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2547 121),(R Z6996 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩,⟨⟨Z612,(R (R (R Z5191 u56 56) u84 84) u120 120),Z612,Z612⟩,⟨(R u1 Z1663 1),Z6368,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2818 126),(R Z7325 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R u1 Z830 1),(R Z5420 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1931,Z6708,Z1931,Z1931⟩,⟨Z3230,(R Z7650 u28 28),Z3230,Z3230⟩,(R Z4330 u106 106)⟩⟩,⟨⟨⟨Z162,(R (R (R Z4748 u56 56) u76 76) u120 120),Z162,Z162⟩,⟨Z1119,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),Z1119,Z1119⟩,⟨Z2319,(R Z6861 u68 68),Z2319,Z2319⟩,Z3564⟩,⟨⟨Z387,(R (R Z5009 u56 56) u120 120),Z387,Z387⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6080,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2607 u122 122),Z7096,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3782⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z5234 u93 93),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1735,Z6452,Z1735,Z1735⟩,⟨(R u57 Z2942 57),Z7490,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨Z887,(R Z5465 u106 106),Z887,Z887⟩,⟨Z1969,(R Z6743 u68 68),Z1969,Z1969⟩,⟨Z3322,Z7706,Z3322,Z3322⟩,(R Z4390 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4494 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),(R (R Z5538 u93 93) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2013 71),(R Z6795 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3384,(R Z7757 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z288,(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),Z288,Z288⟩,⟨Z1193,(R (R (R Z5851 u56 56) u112 112) u120 120),Z1193,Z1193⟩,⟨(R u62 Z2368 62),(R Z6891 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3616⟩,⟨⟨Z453,(R (R (R Z5078 u84 84) u90 90) u106 106),Z453,Z453⟩,⟨Z1578,Z6188,Z1578,Z1578⟩,⟨(R (R Z2660 u99 99) u123 123),Z7165,(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,Z3876⟩,⟨⟨(R u7 Z720 7),(R (R Z5311 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,Z6532,Z1822,Z1822⟩,⟨(R u124 Z3115 124),(R Z7571 u99 99),(R u124 Z3115 124),(R u124 Z3115 124)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4624 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R (R Z5614 u56 56) u106 106) u120 120),Z1032,Z1032⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6816 u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3441⟩,⟨⟨(R u7 Z311 7),(R (R (R (R Z4865 u56 56) u76 76) u106 106) u120 120),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u57 Z1248 57),Z5942,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2451 u112 112),Z6948,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3668⟩,⟨⟨(R Z518 u43 43),(R (R Z5151 u84 84) u106 106),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u80 Z1638 80),Z6264,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2741,(R Z7251 u28 28),Z2741,Z2741⟩,(R Z3984 u76 76)⟩,⟨⟨(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R Z5393 u90 90) u117 117),(R (R u80 (R Z806 u76 76) 80) u112 112),(R (R u80 (R Z806 u76 76) 80) u112 112)⟩,⟨Z1897,Z6620,Z1897,Z1897⟩,⟨(R u126 Z3197 126),Z7599,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4700 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1092,(R (R (R Z5699 u56 56) u100 100) u120 120),Z1092,Z1092⟩,⟨(R Z2162 u44 44),(R (R (R Z6841 u28 28) u68 68) u99 99),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3506⟩,⟨⟨(R u7 Z335 7),(R Z4921 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,(R Z6020 u68 68),Z1372,Z1372⟩,⟨Z2581,Z7022,Z2581,Z2581⟩,Z3752⟩,⟨⟨Z621,(R (R (R Z5205 u56 56) u90 90) u120 120),Z621,Z621⟩,⟨(R u65 Z1692 65),Z6392,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2838,Z7347,Z2838,Z2838⟩,(R Z4083 u106 106)⟩,⟨⟨(R u65 Z847 65),(R Z5426 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1948,(R Z6722 u68 68),Z1948,Z1948⟩,⟨Z3257,(R Z7672 u99 99),Z3257,Z3257⟩,Z4346⟩⟩,⟨⟨⟨Z166,(R (R (R Z4758 u76 76) u84 84) u106 106),Z166,Z166⟩,⟨Z1125,(R (R Z5785 u106 106) u117 117),Z1125,Z1125⟩,⟨Z2339,(R (R Z6866 u68 68) u99 99),Z2339,Z2339⟩,Z3570⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5018 u56 56) u106 106) u120 120),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1469 u30 30),Z6104,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2613,Z7112,Z2613,Z2613⟩,Z3801⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5255 u56 56) u100 100) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z6468 u99 99),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u57 Z2946 57),Z7499,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4168 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5485 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1974,(R (R Z6754 u28 28) u68 68),Z1974,Z1974⟩,⟨Z3328,Z7718,Z3328,Z3328⟩,(R Z4404 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4516 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z5561 u93 93),Z973,Z973⟩,⟨(R Z2024 u99 99),(R Z6800 u68 68),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3390,(R Z7777 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z293,(R (R Z4818 u76 76) u93 93),Z293,Z293⟩,⟨(R Z1205 u56 56),(R (R Z5867 u56 56) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2401,Z6895,Z2401,Z2401⟩,Z3632⟩,⟨⟨Z461,(R (R Z5087 u84 84) u90 90),Z461,Z461⟩,⟨Z1598,(R Z6208 u99 99),Z1598,Z1598⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z7205 u28 28),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3880⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5323 u90 90) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1830,(R Z6549 u28 28),Z1830,Z1830⟩,⟨Z3124,(R Z7581 u99 99),Z3124,Z3124⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4646,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,(R (R Z5640 u56 56) u120 120),Z1049,Z1049⟩,⟨Z2083,(R Z6820 u68 68),Z2083,Z2083⟩,Z3447⟩,⟨⟨(R u7 Z317 7),(R (R Z4888 u76 76) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5964 u68 68),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2507,(R Z6964 u99 99),Z2507,Z2507⟩,Z3691⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u80 Z1644 80),Z6284,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u62 Z2777 62),(R Z7272 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R (R Z4004 u76 76) u100 100)⟩,⟨⟨(R (R u80 (R Z810 u76 76) 80) u112 112),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R (R u80 (R Z810 u76 76) 80) u112 112),(R (R u80 (R Z810 u76 76) 80) u112 112)⟩,⟨(R Z1921 u117 117),(R Z6644 u99 99),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3202 126),(R Z7617 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5729 u56 56) u120 120),Z1105,Z1105⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R Z6846 u28 28) u68 68),(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,Z3522⟩,⟨⟨(R u7 Z341 7),(R Z4937 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1381,Z6040,Z1381,Z1381⟩,⟨Z2586,Z7047,Z2586,Z2586⟩,Z3757⟩,⟨⟨(R Z646 u93 93),Z5216,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),Z6408,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2868,(R Z7357 u28 28),Z2868,Z2868⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),Z5432,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1956,(R Z6734 u68 68),Z1956,Z1956⟩,⟨(R u126 (R u124 Z3291 124) 126),Z7677,(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩,(R (R Z4358 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2346,(R Z6871 u68 68),Z2346,Z2346⟩,Z3591⟩,⟨⟨(R u65 Z421 65),(R (R Z5048 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1541 126),Z6124,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2625,Z7126,Z2625,Z2625⟩,Z3824⟩,⟨⟨Z686,(R Z5271 u106 106),Z686,Z686⟩,⟨(R (R Z1764 u100 100) u106 106),Z6476,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u121 Z2959 121),(R Z7512 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5495 u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R Z6759 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3351,(R Z7735 u28 28),Z3351,Z3351⟩,(R Z4418 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4452,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z938,(R Z5505 u117 117),Z938,Z938⟩,⟨(R u7 Z1992 7),(R (R Z6769 u28 28) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3359,(R Z7746 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4780 u76 76) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5836 u56 56) u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u62 Z2356 62),(R Z6883 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3608⟩,⟨⟨(R u65 Z430 65),(R Z5065 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1557,(R Z6144 u99 99),Z1557,Z1557⟩,⟨Z2632,Z7139,Z2632,Z2632⟩,Z3854⟩,⟨⟨(R u80 Z692 80),(R (R (R Z5295 u56 56) u112 112) u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R Z1787 u43 43),Z6500,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u123 123),(R (R Z7524 u28 28) u99 99),(R (R (R u121 Z2964 121) u122 122) u123 123),(R (R (R u121 Z2964 121) u122 122) u123 123)⟩,(R Z4188 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4560 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z982,(R (R Z5577 u93 93) u117 117),Z982,Z982⟩,⟨Z2048,(R (R Z6808 u28 28) u68 68),Z2048,Z2048⟩,⟨Z3427,Z7810,Z3427,Z3427⟩⟩,⟨⟨Z298,(R (R (R Z4835 u56 56) u76 76) u120 120),Z298,Z298⟩,⟨(R (R Z1229 u84 84) u87 87),Z5898,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R Z2423 u43 43),Z6911,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3649⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5110 u84 84) u93 93),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1605 u87 87) u93 93),Z6240,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R (R Z2691 u56 56) u60 60),Z7232,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,(R Z3895 u76 76)⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R Z6576 u99 99),Z1871,Z1871⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4674,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,(R (R Z5651 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6830 u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3456⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4902 u56 56) u76 76) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1358,(R Z5988 u68 68),Z1358,Z1358⟩,⟨(R u121 Z2535 121),Z6986,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3712⟩,⟨⟨Z602,(R (R (R Z5184 u56 56) u84 84) u120 120),Z602,Z602⟩,⟨(R u80 Z1652 80),Z6359,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u62 Z2792 62),Z7309,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u1 Z825 1),(R (R Z5414 u90 90) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1926,Z6680,Z1926,Z1926⟩,⟨(R u126 (R Z3210 u122 122) 126),(R Z7633 u28 28),(R u126 (R Z3210 u122 122) 126),(R u126 (R Z3210 u122 122) 126)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨Z158,(R Z4736 u76 76),Z158,Z158⟩,⟨Z1112,(R (R Z5744 u56 56) u120 120),Z1112,Z1112⟩,⟨Z2310,(R (R Z6856 u68 68) u99 99),Z2310,Z2310⟩,Z3547⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4956 u106 106),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1392 u123 123),(R Z6064 u28 28),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2599,Z7087,Z2599,Z2599⟩,Z3775⟩,⟨⟨Z657,(R Z5227 u93 93),Z657,Z657⟩,⟨Z1729,Z6432,Z1729,Z1729⟩,⟨(R (R Z2876 u87 87) u120 120),Z7383,(R (R Z2876 u87 87) u120 120),(R (R Z2876 u87 87) u120 120)⟩,(R Z4139 u84 84)⟩,⟨⟨Z877,(R (R (R Z5451 u56 56) u100 100) u120 120),Z877,Z877⟩,⟨Z1965,(R Z6740 u68 68),Z1965,Z1965⟩,⟨Z3319,(R Z7692 u28 28),Z3319,Z3319⟩,(R Z4380 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4486 u100 100) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z958,(R (R Z5524 u93 93) u100 100),Z958,Z958⟩,⟨(R u7 Z1997 7),(R Z6777 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3378,(R (R Z7752 u28 28) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z269,(R (R Z4793 u76 76) u90 90),Z269,Z269⟩,⟨(R u7 Z1149 7),(R (R Z5843 u112 112) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2364 62),Z6888,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3613⟩,⟨⟨Z441,(R Z5072 u84 84),Z441,Z441⟩,⟨Z1569,Z6172,Z1569,Z1569⟩,⟨Z2643,(R Z7153 u99 99),Z2643,Z2643⟩,Z3873⟩,⟨⟨Z705,(R (R Z5304 u56 56) u120 120),Z705,Z705⟩,⟨(R Z1791 u43 43),Z6512,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z3031 57),Z7533,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4579 u56 56) u106 106) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,(R (R Z5583 u93 93) u117 117),Z1023,Z1023⟩,⟨(R Z2055 u56 56),(R Z6812 u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3434,(R Z7830 u99 99),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4860 u76 76) u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5926 u99 99),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2441,Z6926,Z2441,Z2441⟩,Z3663⟩,⟨⟨Z499,(R (R (R Z5124 u56 56) u84 84) u120 120),Z499,Z499⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6252,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2732,(R Z7248 u28 28),Z2732,Z2732⟩,(R Z3975 u76 76)⟩,⟨⟨(R u80 Z787 80),(R (R Z5376 u90 90) u106 106),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1893,Z6596,Z1893,Z1893⟩,⟨(R u62 Z3191 62),(R Z7594 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4268 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4692,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1086,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z1086,Z1086⟩,⟨(R Z2159 u44 44),(R Z6837 u68 68),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3501⟩,⟨⟨(R u71 Z331 71),(R (R Z4911 u84 84) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1368,(R (R Z6004 u68 68) u99 99),Z1368,Z1368⟩,⟨(R u121 Z2548 121),(R Z6999 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩,⟨⟨Z615,(R Z5193 u90 90),Z615,Z615⟩,⟨(R u1 Z1666 1),(R Z6376 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2821 u117 117) u120 120),Z7326,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R (R (R Z4038 u56 56) u76 76) u120 120)⟩,⟨⟨(R u65 Z840 65),(R (R Z5421 u93 93) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1936,(R Z6713 u68 68),Z1936,Z1936⟩,⟨Z3231,Z7654,Z3231,Z3231⟩,(R Z4332 u106 106)⟩⟩,⟨⟨⟨Z163,(R (R Z4751 u76 76) u84 84),Z163,Z163⟩,⟨Z1121,(R (R (R Z5776 u56 56) u106 106) u120 120),Z1121,Z1121⟩,⟨Z2320,(R Z6862 u68 68),Z2320,Z2320⟩,Z3566⟩,⟨⟨(R u1 Z389 1),(R Z5013 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1459,Z6084,Z1459,Z1459⟩,⟨(R Z2608 u122 122),(R Z7097 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3783⟩,⟨⟨(R Z677 u30 30),(R Z5243 u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1744,(R Z6456 u28 28),Z1744,Z1744⟩,⟨(R u57 Z2943 57),(R Z7491 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4152 u84 84) u106 106)⟩,⟨⟨Z897,(R (R (R Z5470 u56 56) u106 106) u120 120),Z897,Z897⟩,⟨Z1971,(R Z6746 u68 68),Z1971,Z1971⟩,⟨Z3323,(R Z7712 u99 99),Z3323,Z3323⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4496 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5539 u56 56) u93 93) u120 120),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u71 Z2018 71),(R (R Z6796 u28 28) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3385,(R Z7760 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z289,(R (R Z4803 u76 76) u106 106),Z289,Z289⟩,⟨Z1194,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1194,Z1194⟩,⟨(R u126 Z2382 126),Z6892,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3618⟩,⟨⟨Z456,(R (R (R Z5081 u84 84) u90 90) u112 112),Z456,Z456⟩,⟨Z1579,Z6192,Z1579,Z1579⟩,⟨(R Z2661 u123 123),(R Z7178 u28 28),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3877⟩,⟨⟨(R u7 Z722 7),(R (R Z5317 u90 90) u106 106),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1824,(R Z6536 u28 28),Z1824,Z1824⟩,⟨(R u124 (R u108 Z3116 108) 124),Z7572,(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4636 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,(R (R Z5629 u56 56) u120 120),Z1044,Z1044⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6817 u68 68),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3443⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1276 121),Z5950,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6949 u28 28),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3670⟩,⟨⟨(R Z519 u43 43),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u80 Z1640 80),(R Z6268 u99 99),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2744,(R Z7252 u28 28),Z2744,Z2744⟩,(R Z3992 u76 76)⟩,⟨⟨(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R (R Z5394 u56 56) u90 90) u120 120),(R (R u80 (R Z807 u76 76) 80) u112 112),(R (R u80 (R Z807 u76 76) 80) u112 112)⟩,⟨Z1899,Z6628,Z1899,Z1899⟩,⟨(R u126 Z3198 126),(R Z7612 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z6842 u28 28) u68 68),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3517⟩,⟨⟨(R u7 Z337 7),(R Z4927 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R Z6024 u68 68),Z1373,Z1373⟩,⟨Z2582,Z7024,Z2582,Z2582⟩,Z3753⟩,⟨⟨Z623,(R Z5207 u90 90),Z623,Z623⟩,⟨(R u65 Z1694 65),Z6395,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2842,(R Z7354 u28 28),Z2842,Z2842⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z5427 u93 93) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1951,(R (R Z6724 u68 68) u99 99),Z1951,Z1951⟩,⟨(R Z3258 u123 123),Z7673,(R Z3258 u123 123),(R Z3258 u123 123)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨Z194,(R (R Z4760 u76 76) u84 84),Z194,Z194⟩,⟨Z1126,(R (R (R Z5787 u56 56) u106 106) u120 120),Z1126,Z1126⟩,⟨Z2342,(R (R Z6867 u68 68) u99 99),Z2342,Z2342⟩,Z3572⟩,⟨⟨(R u1 Z405 1),(R (R Z5033 u56 56) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1470 u30 30),Z6108,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2619,Z7116,Z2619,Z2619⟩,Z3806⟩,⟨⟨(R u80 Z681 80),Z5262,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1761 u100 100),Z6469,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z2947 57),Z7501,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z913 u84 84),Z5487,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1975,(R Z6756 u68 68),Z1975,Z1975⟩,⟨Z3333,Z7721,Z3333,Z3333⟩,(R (R Z4408 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4528 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,(R (R Z5562 u93 93) u117 117),Z974,Z974⟩,⟨Z2030,(R Z6801 u68 68),Z2030,Z2030⟩,⟨Z3413,(R Z7780 u99 99),Z3413,Z3413⟩⟩,⟨⟨Z294,(R (R (R Z4822 u76 76) u93 93) u117 117),Z294,Z294⟩,⟨(R Z1206 u56 56),(R (R (R Z5870 u56 56) u117 117) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2404,Z6896,Z2404,Z2404⟩,Z3642⟩,⟨⟨Z462,(R Z5094 u84 84),Z462,Z462⟩,⟨(R (R Z1600 u87 87) u93 93),Z6212,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2666,Z7209,Z2666,Z2666⟩,Z3881⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1831,(R Z6552 u28 28),Z1831,Z1831⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7582,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4647,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5644 u56 56) u120 120),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u57 Z2089 57),(R Z6821 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3449⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1312 u28 28),(R Z5968 u68 68),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u57 Z2512 57),Z6965,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3696⟩,⟨⟨Z548,(R Z5171 u84 84),Z548,Z548⟩,⟨(R u80 Z1646 80),Z6288,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u62 Z2780 62),(R Z7273 u99 99),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4008 u76 76)⟩,⟨⟨Z811,(R (R (R Z5405 u56 56) u90 90) u120 120),Z811,Z811⟩,⟨(R Z1922 u117 117),(R Z6652 u99 99),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3203 126),Z7620,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4718 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1106,Z1106⟩,⟨Z2295,(R (R Z6847 u28 28) u68 68),Z2295,Z2295⟩,Z3524⟩,⟨⟨(R u7 Z344 7),(R Z4944 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1384,Z6048,Z1384,Z1384⟩,⟨Z2589,Z7062,Z2589,Z2589⟩,Z3759⟩,⟨⟨(R Z649 u93 93),(R (R Z5219 u56 56) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1712,(R Z6412 u28 28),Z1712,Z1712⟩,⟨(R (R Z2872 u117 117) u120 120),Z7364,(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),Z5435,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z6735 u68 68),Z1957,Z1957⟩,⟨(R u126 Z3294 126),(R Z7688 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R (R Z4360 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4768 u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5828 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2347,(R Z6872 u68 68),Z2347,Z2347⟩,Z3593⟩,⟨⟨(R u65 Z422 65),(R (R Z5055 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),Z6128,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2626,(R Z7128 u28 28),Z2626,Z2626⟩,Z3825⟩,⟨⟨Z687,(R (R (R Z5274 u56 56) u106 106) u120 120),Z687,Z687⟩,⟨Z1766,Z6484,Z1766,Z1766⟩,⟨(R u121 Z2960 121),Z7513,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4178 u56 56) u84 84) u120 120)⟩,⟨⟨Z917,(R (R Z5496 u56 56) u120 120),Z917,Z917⟩,⟨(R u7 Z1984 7),(R Z6761 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3352,(R (R Z7741 u28 28) u99 99),Z3352,Z3352⟩,(R Z4419 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28671 ok28671)
