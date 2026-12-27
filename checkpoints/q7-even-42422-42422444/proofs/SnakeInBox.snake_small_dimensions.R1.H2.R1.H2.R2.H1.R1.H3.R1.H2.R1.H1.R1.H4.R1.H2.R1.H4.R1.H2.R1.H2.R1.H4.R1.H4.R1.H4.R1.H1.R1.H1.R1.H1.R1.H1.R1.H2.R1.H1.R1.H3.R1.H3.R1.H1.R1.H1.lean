import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35598 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 693635711844433940) (lf 90117)) (node (lf 8265006124671624773776) (lf 139646433263627) (lf 1071984267011932264) (lf 8265006124671624773776)) (node (lf 113812943986883) (lf 918828887621337132) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315693613) (lf 134701181567012) (lf 7315693613) (lf 7315693613))) (node (node (lf 9740205138888510980100) (lf 3506559) (lf 118757994446870) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 1144026463994478616) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1035947767908483124) (lf 5436465227) (lf 5436465227)) (node (lf 8523800679) (lf 134704671539270) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 1106006) (lf 90170691551268) (lf 1140957193)) (node (lf 12819308723) (lf 9150485866255372320796) (lf 12819308723) (lf 12819308723)) (node (lf 999920078253801626) (lf 981894675970048072) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249018081) (lf 792708306576998408) (lf 17249018081) (lf 17249018081))) (node (node (lf 102814874558611) (lf 1008908580172857402) (lf 909828290939273254) (lf 102814874558611)) (node (lf 140200551866543) (lf 13422461000) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029942616135) (lf 1035951066443448416) (lf 61029942616135) (lf 61029942616135)) (node (lf 3309863) (lf 101165808320524) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597573) (lf 3440993) (lf 828753600833699860) (lf 1597573)) (node (lf 12013854883) (lf 1035913683047514136) (lf 1071965570347958342) (lf 12013854883)) (node (lf 44535120437257) (lf 1116987273641754668) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 1103503965503078436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1663115) (lf 9060384792) (lf 118759605059606) (lf 1663115)) (node (lf 1433647) (lf 126450683117592) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 900822185827434554) (lf 5436448841) (lf 5436448841)) (node (lf 136905775456441) (lf 1103509466953613406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1812127763) (lf 17046757502) (lf 122058140024926) (lf 1812127763)) (node (lf 1107986675349635222) (lf 1035913683048103964) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 69825364451415) (lf 112155958083660) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178761) (lf 8560172030501967134728) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 109960223162440) (lf 972874287944171562) (lf 88521223397525)) (node (lf 106115557105825) (lf 14630469716) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108608413863) (lf 134702523547656) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391797) (lf 8560036924712169029644) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 999900282278887444) (lf 4630585349)) (node (lf 1324083581831888902) (lf 17046683672) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 1044953874296258696) (lf 105559827677236) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 958547) (lf 1103509463463952426) (lf 958547) (lf 958547))) (node (node (lf 6346382602072256233604) (lf 85771235524636) (lf 765699907918315546) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 774704901304713244) (lf 12819226795) (lf 12819226795)) (node (lf 52232641470535) (lf 1144016568390025274) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105589) (lf 7453151213295266594824) (lf 2105589) (lf 2105589))) (node (node (lf 46731190542357) (lf 1116987273641295883) (lf 828753601907441700) (lf 46731190542357)) (node (lf 855787295844221082) (lf 12885426228) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 6711590996) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 6051198665889813790732) (lf 3293455) (lf 3293455))) (node (node (lf 8117288054694580748428) (lf 123154362794068) (lf 7305793455477668479024) (lf 8117288054694580748428)) (node (lf 14161584323) (lf 139652607492186) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755045) (lf 1103512759985618956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440961) (lf 882806691430170636) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221798021) (lf 3506553) (lf 999880487445594132) (lf 13221798021)) (node (lf 12550774955) (lf 981890277923356696) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 1117004865827602484) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 16443179088) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 11543085067) (lf 909828290133966874) (lf 1187979)) (node (lf 105564995960976) (lf 1116978477548339228) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909840411) (lf 1008911876358930496) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544365527102) (lf 738678308946083848) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10256777027746147745798) (lf 6711312395) (lf 882795692287361060) (lf 10256777027746147745798)) (node (lf 69823216705567) (lf 119859250413626) (lf 69823216705567) (lf 69823216705567)) (node (lf 6778806339) (lf 123152013983830) (lf 6778806339) (lf 6778806339)) (node (lf 3277083) (lf 6272568601973985820684) (lf 3277083) (lf 3277083))) (node (node (lf 10671579287) (lf 139647037456470) (lf 108863999836230) (lf 10671579287)) (node (lf 112713432342723) (lf 94563771777068) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040960171) (lf 134704671129620) (lf 16040960171) (lf 16040960171)) (node (lf 3195211) (lf 8560181039900245147660) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 855771900063236116) (lf 155655)) (node (lf 2617548835) (lf 1144050653250650123) (lf 8560181070686570725444) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 94563772039212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 10738376784) (lf 15906480301) (lf 15906480301))) (node (node (lf 900799099506311300) (lf 85763786211339) (lf 6272631657866327261206) (lf 900799099506311300)) (node (lf 130303739125925) (lf 136347495596056) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 1144037459110920244) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 134703731048522) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 15033171979) (lf 91270203179046) (lf 5435957257)) (node (lf 12819308695) (lf 9371864809538799108124) (lf 12819308695) (lf 12819308695)) (node (lf 14832853197) (lf 1117002666804428872) (lf 14832853197) (lf 14832853197)) (node (lf 3162371) (lf 891813890416492552) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 1144016568994218042) (lf 1044936279760633894) (lf 120409073901723)) (node (lf 9371810785588751483038) (lf 13422592072) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61029808136231) (lf 9372063005305799114848) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260715) (lf 87970326118412) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597575) (lf 3309923) (lf 765693305882492948) (lf 1597575)) (node (lf 1351717) (lf 426008) (lf 8781650087062056714310) (lf 1351717)) (node (lf 128106595147973) (lf 900822184887795764) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976881) (lf 1103475378334548006) (lf 7449976881) (lf 7449976881))) (node (node (lf 81000833945388945089052676) (lf 119852807421963) (lf 7305793441184017317910) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 10469408796) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 9371864826031473524794) (lf 1728595) (lf 1728595)) (node (lf 141303956054201) (lf 6051162634893771505672) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 94567328546860) (lf 1044939577892864062) (lf 14161191059)) (node (lf 16644571321) (lf 105564659515436) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862875) (lf 1144026463994544204) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293449) (lf 8560181037701221892104) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 112155823800331) (lf 972886382572257322) (lf 86322065875085)) (node (lf 9445602264933595545776) (lf 16643981396) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 135805726941383) (lf 134699301863432) (lf 135805726941383) (lf 135805726941383)) (node (lf 3522869) (lf 7010528436916257636364) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2483200005) (lf 3441009) (lf 972881983049285652) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 102258474123288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175202411205714526218) (lf 109956800512052) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974899) (lf 1103489672657010736) (lf 974899) (lf 974899))) (node (node (lf 7527046286980775231620) (lf 918820090991050763) (lf 891800697484918810) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 8043555121041219354652) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 9371864829330008408128) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007277) (lf 8559955857719852957704) (lf 2007277) (lf 2007277))) (node (node (lf 83417800140907063963435012) (lf 105562176487476) (lf 8560054952304818077732) (lf 83417800140907063963435012)) (node (lf 12953559227) (lf 704564) (lf 12953559227) (lf 12953559227)) (node (lf 193520556818512) (lf 119853479051348) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211543) (lf 828743704692031500) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615890572) (lf 136347495596043) (lf 891809488611885104) (lf 8117414157133615890572)) (node (lf 15235342531) (lf 139653010145376) (lf 15235342531) (lf 15235342531)) (node (lf 7047258185) (lf 1103472078591655956) (lf 7047258185) (lf 7047258185)) (node (lf 3547567) (lf 1071957875780075532) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3375485) (lf 1044953870738718740) (lf 188423)) (node (lf 1417261) (lf 918844280247222296) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 123151745450036) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859763) (lf 134705745166440) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 1138740) (lf 855768596964950042) (lf 1695889)) (node (lf 3557187619) (lf 8043618171436002656284) (lf 3557187619) (lf 3557187619)) (node (lf 12765696388194831515674) (lf 918844280784126024) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310388959) (lf 891800696276959240) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 13745439023113) (lf 139647037456436) (lf 972886382169604132) (lf 13745439023113)) (node (lf 12953575611) (lf 139650460008506) (lf 12953575611) (lf 12953575611)) (node (lf 15504007331) (lf 136347495727190) (lf 15504007331) (lf 15504007331)) (node (lf 3440925) (lf 7453160222693544607756) (lf 3440925) (lf 3440925))) (node (node (lf 14966579351) (lf 1117012562409111563) (lf 1071965575314260038) (lf 14966579351)) (node (lf 109964384813188) (lf 7527109346167288709164) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040681643) (lf 1044916485665652756) (lf 16040681643) (lf 16040681643)) (node (lf 3391821) (lf 8560199054298754662412) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 286739) (lf 3440987) (lf 118757994430484) (lf 286739)) (node (lf 3422871587) (lf 837755296490422296) (lf 999906875724660804) (lf 3422871587)) (node (lf 1646665) (lf 1144008871808499756) (lf 1646665) (lf 1646665)) (node (lf 8523735119) (lf 1103478676735262756) (lf 8523735119) (lf 8523735119))) (node (node (lf 1138699) (lf 94560952975371) (lf 828753600967917590) (lf 1138699)) (node (lf 103915460010125) (lf 6711590936) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 1117019159478976564) (lf 7449731143) (lf 7449731143)) (node (lf 2023655) (lf 14496522320) (lf 2023655) (lf 2023655))) (node (node (lf 11879456909) (lf 1138788) (lf 118759068270640) (lf 11879456909)) (node (lf 16577405079) (lf 1116978477548601372) (lf 16577405079) (lf 16577405079)) (node (lf 14832738461) (lf 8486484168583169130568) (lf 14832738461) (lf 14832738461)) (node (lf 3252619) (lf 999900281473581064) (lf 3252619) (lf 3252619))) (node (node (lf 8043618172539944263818) (lf 105558753935371) (lf 118758396526630) (lf 8043618172539944263818)) (node (lf 175926223028272) (lf 13690896460) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777123) (lf 9372063008604333998182) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440941) (lf 7453223273088327909388) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335443) (lf 3457381) (lf 972874286467776532) (lf 1335443)) (node (lf 10773348923200854310916) (lf 13690830872) (lf 127557845188688) (lf 10773348923200854310916)) (node (lf 128106595147913) (lf 981886979388424244) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726417) (lf 1103489671985922086) (lf 7315726417) (lf 7315726417))) (node (node (lf 112709673787525) (lf 136348502523928) (lf 891795194960723990) (lf 112709673787525)) (node (lf 4228243495) (lf 112160655638556) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1116994970223018042) (lf 14698569923) (lf 14698569923)) (node (lf 9445854497302812229816) (lf 7453115184498247565320) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12013756563) (lf 918828891312324652) (lf 14496825424) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 11543429164) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 140202699612367) (lf 9150593979034708475980) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244301) (lf 999873890375827464) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 112156897542155) (lf 882806693846089776) (lf 88521223348365)) (node (lf 4765294659) (lf 819286) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 1103463281961631756) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3473723) (lf 8191120057635816423436) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3359091) (lf 972885281584218132) (lf 10000343173)) (node (lf 1035923583015338118) (lf 126450682724376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 1035937872303685684) (lf 13758980291) (lf 13758980291)) (node (lf 811091) (lf 134701986218032) (lf 811091) (lf 811091))) (node (node (lf 90119) (lf 85767678558219) (lf 7453223280784909303834) (lf 90119)) (node (lf 4362477613) (lf 864776894657495068) (lf 4362477613) (lf 4362477613)) (node (lf 136354476007624) (lf 1035933474257272896) (lf 136354476007624) (lf 136354476007624)) (node (lf 1941693) (lf 7305586267904576503816) (lf 1941693) (lf 1941693))) (node (node (lf 10470203538) (lf 112155286732811) (lf 8560081973902582349860) (lf 10470203538)) (node (lf 12953559197) (lf 15435874356) (lf 12953559197) (lf 12953559197)) (node (lf 123709890961569) (lf 126450683117652) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326231) (lf 7453151215494289850380) (lf 3326231) (lf 3326231))) (node (node (lf 6375596059) (lf 119855827861590) (lf 999895880608383024) (lf 6375596059)) (node (lf 46734143692867) (lf 136354877866086) (lf 46734143692867) (lf 46734143692867)) (node (lf 136904835915977) (lf 134702523645972) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342661) (lf 7305793435686459179020) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 3473789) (lf 738678309885607958) (lf 1237127)) (node (lf 26941055082509) (lf 109957874253848) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 139646433132596) (lf 130305886822541) (lf 130305886822541)) (node (lf 958565) (lf 1103509464806129726) (lf 958565) (lf 958565))) (node (node (lf 1302663) (lf 12886007872) (lf 909811792493494298) (lf 1302663)) (node (lf 1466515) (lf 8043645193033766928412) (lf 1466515) (lf 1466515)) (node (lf 121510733439131) (lf 8486421118188385828936) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153061708850118878) (lf 1044923083607834632) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 50031738724379) (lf 918836583665713163) (lf 1071946878650286116) (lf 50031738724379)) (node (lf 12953575599) (lf 12885606464) (lf 12953575599) (lf 12953575599)) (node (lf 57731139018789) (lf 1008926170010091610) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178789) (lf 6272586616372495335436) (lf 3178789) (lf 3178789))) (node (node (lf 123708011454623) (lf 123152013983755) (lf 122058139484240) (lf 123708011454623)) (node (lf 47833655337027) (lf 9150422824656682041388) (lf 47833655337027) (lf 47833655337027)) (node (lf 130857723052202) (lf 134700913049622) (lf 130857723052202) (lf 130857723052202)) (node (lf 3539277) (lf 1044912086343876620) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 828752501322055700) (lf 1106053)) (node (lf 11476967587) (lf 85767544340504) (lf 8560289157077627813956) (lf 11476967587)) (node (lf 57729796874311) (lf 8265123224305089069100) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911023) (lf 1103489671851704356) (lf 16040911023) (lf 16040911023))) (node (node (lf 614411) (lf 102258473893899) (lf 792716003158392854) (lf 614411)) (node (lf 8707655931444491223180) (lf 1144034160575987736) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 8043645209526441345082) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161204) (lf 134705745428584) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 792721505079361672) (lf 16643981319) (lf 107764488863812) (lf 792721505079361672)) (node (lf 16577454247) (lf 981870487385358364) (lf 16577454247) (lf 16577454247)) (node (lf 53332690001999) (lf 9371954905720602493000) (lf 53332690001999) (lf 53332690001999)) (node (lf 3449251) (lf 7453367386077380771848) (lf 3449251) (lf 3449251))) (node (node (lf 156132597514260) (lf 1008911876090232843) (lf 1044953871946678310) (lf 156132597514260)) (node (lf 106115691389089) (lf 13691027532) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777095) (lf 134700912934920) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178801) (lf 828753600296828940) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3424615) (lf 882806691967041556) (lf 1089541)) (node (lf 11074289796) (lf 15033171992) (lf 11074289796) (lf 11074289796)) (node (lf 128107668906121) (lf 900825483422728244) (lf 128107668906121) (lf 128107668906121)) (node (lf 1657385143260479568) (lf 1103509463195516966) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 95118293049477) (lf 10470121500) (lf 118757322784790) (lf 95118293049477)) (node (lf 11879702695) (lf 123155772080156) (lf 11879702695) (lf 11879702695)) (node (lf 1531287650685304900) (lf 981886980059775034) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 1007707) (lf 6493920521460625080328) (lf 1007707) (lf 1007707))) (node (node (lf 29138736029715) (lf 981879282806915083) (lf 122060287508574) (lf 29138736029715)) (node (lf 105015911276699) (lf 126455380754476) (lf 105015911276699) (lf 105015911276699)) (node (lf 1144037465621479582) (lf 9150621000632472748108) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162383) (lf 8560289124092278980616) (lf 3162383) (lf 3162383))) (node (node (lf 121506840682637) (lf 1144026463994478603) (lf 999900284157935664) (lf 121506840682637)) (node (lf 6644359235) (lf 123159932829786) (lf 6644359235) (lf 6644359235)) (node (lf 9076870068535266164902) (lf 909804098797781004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309887) (lf 7453277316283856453644) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 8560181044298291658772) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 102260219002904) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043708269824413548682) (lf 112155958018100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 1103509463866605616) (lf 2023669) (lf 2023669))) (node (node (lf 385055) (lf 1116978477548142603) (lf 765696604417376282) (lf 385055)) (node (lf 864788446912544912) (lf 85767678754844) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354476007624) (lf 8265123235300205346880) (lf 136354476007624) (lf 136354476007624)) (node (lf 69826438225983) (lf 7231817306008113594376) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 9060401204) (lf 118759605174308) (lf 1237015)) (node (lf 35738356244527) (lf 109963645616186) (lf 35738356244527) (lf 35738356244527)) (node (lf 1153045214564941984) (lf 1144050653250650196) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522841) (lf 8559955859918876213260) (lf 3522841) (lf 3522841))) (node (node (lf 10805829787) (lf 9060515926) (lf 909834889216999492) (lf 10805829787)) (node (lf 55531042054213) (lf 864785690750517292) (lf 55531042054213) (lf 55531042054213)) (node (lf 136355080093896) (lf 1103492969312894996) (lf 136355080093896) (lf 136355080093896)) (node (lf 3260743) (lf 8560172032700990390284) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 855771900197453846) (lf 40133852209157)) (node (lf 11068532859376786292748) (lf 112155958018072) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1062970472097464460) (lf 126450683002932) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 118760410144836) (lf 2023543) (lf 2023543))) (node (node (lf 1695903) (lf 13690830859) (lf 999883785980477466) (lf 1695903)) (node (lf 1387172460461703204) (lf 900805693153017884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245001371) (lf 109957874352200) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148553160883421374) (lf 828753600028393480) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85232590957989897410068490) (lf 102263910203450) (lf 792724799251415078) (lf 85232590957989897410068490)) (node (lf 140200686117023) (lf 126456722931776) (lf 140200686117023) (lf 140200686117023)) (node (lf 107598678058756990325784612) (lf 1117012562409193562) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3162407) (lf 693631313797922828) (lf 3162407) (lf 3162407))) (node (node (lf 123708011454609) (lf 1144037459110920203) (lf 127557845844072) (lf 123708011454609)) (node (lf 98530627489893313900199942) (lf 7527172396562072010796) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893029) (lf 765696606900404250) (lf 893029) (lf 893029)) (node (lf 3342673) (lf 828744804740546580) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3490133) (lf 765699907515662356) (lf 155653)) (node (lf 1008911880453079184) (lf 1117019160485757030) (lf 118760007139390) (lf 1008911880453079184)) (node (lf 127007083520195) (lf 918828888695078956) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315497005) (lf 16443179168) (lf 7315497005) (lf 7315497005))) (node (node (lf 9740205143286557491204) (lf 3539327) (lf 999887088273571862) (lf 9740205143286557491204)) (node (lf 130304007577771) (lf 119852807913496) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 1117012562409111604) (lf 5436465223) (lf 5436465223)) (node (lf 8523800663) (lf 118760544362566) (lf 8523800663) (lf 8523800663))) (node (node (lf 3288473613) (lf 704523) (lf 1044925284241702948) (lf 3288473613)) (node (lf 12416606375) (lf 918820091528314908) (lf 12416606375) (lf 12416606375)) (node (lf 990912328639266970) (lf 1008916274136924232) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018049) (lf 972874285662470152) (lf 17249018049) (lf 17249018049))) (node (node (lf 120407060603027) (lf 102261292744715) (lf 101166210482214) (lf 120407060603027)) (node (lf 140200551866527) (lf 13422477384) (lf 140200551866527) (lf 140200551866527)) (node (lf 61029942616103) (lf 1117015860944076896) (lf 61029942616103) (lf 61029942616103)) (node (lf 3326247) (lf 882793497290637324) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1138823) (lf 3490145) (lf 747678907372978196) (lf 1138823)) (node (lf 15235080355) (lf 1116978477548142616) (lf 999917877820375110) (lf 15235080355)) (node (lf 57729259970569) (lf 9150620983040286703660) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712428351662) (lf 1103509463061299236) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155085) (lf 5637341195) (lf 999900282413105174) (lf 1155085)) (node (lf 3288719403) (lf 139646433263640) (lf 3288719403) (lf 3288719403)) (node (lf 6510223437) (lf 918836584202731578) (lf 6510223437) (lf 6510223437)) (node (lf 136905775325369) (lf 1103512766159634536) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10134659219) (lf 17046683659) (lf 127555698163816) (lf 10134659219)) (node (lf 1107989974287171734) (lf 1144000075715608604) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825364451407) (lf 112156897607756) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211529) (lf 891787498379329544) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 109956800512011) (lf 8560081977201117233194) (lf 88521223397517)) (node (lf 106115288670369) (lf 15033172052) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 1103489669972656136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424565) (lf 8781397853597086302220) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1044936278552674324) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 94561490010136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1044953874296242312) (lf 1035933474257109044) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1007735) (lf 134702523875376) (lf 1007735) (lf 1007735))) (node (node (lf 7526974222789667537028) (lf 837755296490422283) (lf 101165808435226) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 7379472334386467536924) (lf 16040452267) (lf 16040452267)) (node (lf 52232641470487) (lf 9372062984415078187066) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105581) (lf 666607517010395144) (lf 2105581) (lf 2105581))) (node (node (lf 29138736029701) (lf 1144008871808172043) (lf 747687703466000420) (lf 29138736029701)) (node (lf 855787295844155546) (lf 13422362676) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 193520556818512) (lf 126450683002964) (lf 193520556818512) (lf 193520556818512)) (node (lf 3326223) (lf 6124985642184786214924) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615939732) (lf 123151745449995) (lf 882802289357127728) (lf 8117414157133615939732)) (node (lf 15235326147) (lf 15033204832) (lf 15235326147) (lf 15235326147)) (node (lf 8121032807) (lf 1103466581033435156) (lf 8121032807) (lf 8121032807)) (node (lf 3473729) (lf 909828289194442764) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7231862348606289805445) (lf 3539321) (lf 1044916484390387732) (lf 7231862348606289805445)) (node (lf 12550791339) (lf 1008911876090232856) (lf 12550791339) (lf 12550791339)) (node (lf 59928820162629) (lf 1144026463994478644) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023635) (lf 14497022069) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 11543863340) (lf 101165405175834) (lf 1187975)) (node (lf 105564995944592) (lf 1144000075715215388) (lf 105564995944592) (lf 105564995944592)) (node (lf 12765696389844703002698) (lf 1035933474257403968) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304358887647) (lf 747685508200841224) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10256777031044682629126) (lf 9328951348) (lf 972885282657959972) (lf 10256777031044682629126)) (node (lf 11732417495893935505438) (lf 123157785346106) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13060754226330580041762) (lf 1035951066443415638) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3326235) (lf 6493929530858903093260) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 139646433148939) (lf 118760544862278) (lf 12819095707)) (node (lf 112713432342661) (lf 981879282806980652) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906463915) (lf 118757188919316) (lf 15906463915) (lf 15906463915)) (node (lf 3244363) (lf 8781541968785162420236) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 882793497827508244) (lf 155659)) (node (lf 2885984291) (lf 1144050654123114616) (lf 909834882237677636) (lf 2885984291)) (node (lf 1035937878814244998) (lf 981879282807242796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1957999) (lf 16443441312) (lf 1957999) (lf 1957999))) (node (node (lf 900799099506311300) (lf 85771235328024) (lf 6493992586751244533782) (lf 900799099506311300)) (node (lf 130303739125901) (lf 139646433132568) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 126450683117620) (lf 6375989323) (lf 6375989323)) (node (lf 2040055) (lf 1103509465611436106) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 819207) (lf 101166479573034) (lf 5436219409)) (node (lf 16577454265) (lf 981870486714220572) (lf 16577454265) (lf 16577454265)) (node (lf 14832853149) (lf 1144024264971305032) (lf 14832853149) (lf 14832853149)) (node (lf 3187075) (lf 909828288926007304) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 1144016568389681163) (lf 1071957877524906022) (lf 120409073868947)) (node (lf 1581121) (lf 126457259802696) (lf 1581121) (lf 1581121)) (node (lf 65427854647335) (lf 1117019159478976612) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309867) (lf 118757994364940) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3375461) (lf 828759098391920660) (lf 1204363)) (node (lf 55528894275619) (lf 12482723864) (lf 118760812445770) (lf 55528894275619)) (node (lf 110514274869385) (lf 918836583665713204) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944145) (lf 1103478676869480486) (lf 7449944145) (lf 7449944145))) (node (node (lf 81000834017446539126980612) (lf 9060515864) (lf 7453367393773962166294) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 102265050841116) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 102260353433658) (lf 5839167571) (lf 5839167571)) (node (lf 136904835801273) (lf 6272523563778688778248) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10403111059) (lf 837764092583575563) (lf 1044942876427747396) (lf 10403111059)) (node (lf 1531963) (lf 109962706092076) (lf 1531963) (lf 1531963)) (node (lf 123710025195679) (lf 112156897624140) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326217) (lf 909801896888844296) (lf 3326217) (lf 3326217))) (node (node (lf 103914386186389) (lf 112155958018059) (lf 909820588586516522) (lf 103914386186389)) (node (lf 9445602264933595545760) (lf 17046683732) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 135805726941351) (lf 74775045734408) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359035) (lf 7305676342096147333132) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 7305793440084505690132) (lf 4630683653)) (node (lf 11745419427) (lf 109955995041816) (lf 11745419427) (lf 11745419427)) (node (lf 12175256455500754599946) (lf 109956934729780) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1007715) (lf 1103490772168654896) (lf 1007715) (lf 1007715))) (node (node (lf 139275) (lf 85767544340491) (lf 909815095994433562) (lf 139275)) (node (lf 8781505959783715651750) (lf 774704904525938716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104422856248672326) (lf 105558888316992) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007261) (lf 720658412878348296) (lf 2007261) (lf 2007261))) (node (node (lf 83418980732527781374738436) (lf 105557411659787) (lf 828759099465662500) (lf 83418980732527781374738436)) (node (lf 12685107373) (lf 14630469684) (lf 12685107373) (lf 12685107373)) (node (lf 23623114832) (lf 1117012562409111636) (lf 23623114832) (lf 23623114832)) (node (lf 3227927) (lf 7010429357724455305228) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 136348770959444) (lf 972886382974910512) (lf 1302559)) (node (lf 14161633475) (lf 15435874404) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738633) (lf 1103473178103300116) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359043) (lf 7305766414088694906892) (lf 3359043) (lf 3359043)))) (node (node (node (lf 319495) (lf 3391869) (lf 720660612841160726) (lf 319495)) (node (lf 26941055131685) (lf 109956800512024) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849541) (lf 6711574580) (lf 121509793849541) (lf 121509793849541)) (node (lf 1728691) (lf 134706147819630) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 12483354682) (lf 882790194729222170) (lf 1302667)) (node (lf 3557187603) (lf 837755299309240348) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825607806998102042) (lf 918844280918343752) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310388927) (lf 87970057682952) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 153933305790484) (lf 139646432870411) (lf 8560181053094384680996) (lf 153933305790484)) (node (lf 106115691405487) (lf 109964048269376) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859779) (lf 139646433263702) (lf 1859779) (lf 1859779)) (node (lf 3473693) (lf 675616915288408076) (lf 3473693) (lf 3473693))) (node (node (lf 14966841503) (lf 1117012563684425818) (lf 111063023091786) (lf 14966841503)) (node (lf 112163408068740) (lf 837764094328520748) (lf 112163408068740) (lf 112163408068740)) (node (lf 15235375275) (lf 1103512760522489876) (lf 15235375275) (lf 15235375275)) (node (lf 3440973) (lf 8781559983183671934988) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 548883) (lf 3473755) (lf 1044923084413141012) (lf 548883)) (node (lf 6644097059) (lf 864776894657298456) (lf 1044942872669454404) (lf 6644097059)) (node (lf 44535120453701) (lf 94564711579692) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503584176538181550126) (lf 792723702625468452) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 106507) (lf 9060122648) (lf 747680006884605974) (lf 106507)) (node (lf 130303739076749) (lf 139646433148952) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 1144040757645852724) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 122053643190352) (lf 2039929) (lf 2039929))) (node (node (lf 10805715081) (lf 15436144742) (lf 1044931881311469616) (lf 10805715081)) (node (lf 12819259559) (lf 1144000075715477532) (lf 12819259559) (lf 12819259559)) (node (lf 1826911) (lf 9150566955237920948296) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 1044936277747367944) (lf 3293443) (lf 3293443))) (node (node (lf 8043618172539877081226) (lf 105558888153099) (lf 1044926379995037734) (lf 8043618172539877081226)) (node (lf 21475369008) (lf 13690912844) (lf 21475369008) (lf 21475369008)) (node (lf 128108608643271) (lf 134701986570288) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457325) (lf 972867688861040652) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597587) (lf 3506533) (lf 8560081965106489327636) (lf 1597587)) (node (lf 94569074278532) (lf 688152) (lf 130856380121168) (lf 94569074278532)) (node (lf 128107668906181) (lf 102261292744756) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315726385) (lf 1103490771497566246) (lf 7315726385) (lf 7315726385))) (node (node (lf 95118293082253) (lf 136347495104523) (lf 8560181045397803286550) (lf 95118293082253)) (node (lf 7449468967) (lf 10469670940) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1144016568389894202) (lf 14698569875) (lf 14698569875)) (node (lf 9187586568371679461560) (lf 630578719991365640) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161240211) (lf 94563637493771) (lf 122056528871504) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 119858310889516) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699612319) (lf 1035940071327170636) (lf 140202699612319) (lf 140202699612319)) (node (lf 3260685) (lf 1044909887320621064) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 112159514984524) (lf 891813893100847152) (lf 103914654638229)) (node (lf 5033730115) (lf 15435874390) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394278) (lf 1103472078054785036) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3506491) (lf 8560054939110678544396) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 8560172037099036901396) (lf 11074084997)) (node (lf 1400875) (lf 136347495333912) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1117002666804314164) (lf 14698520779) (lf 14698520779)) (node (lf 811059) (lf 96765278289968) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 981870486713761803) (lf 828753601236353050) (lf 253963)) (node (lf 11215908654132681342992) (lf 900805692213329948) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034163400) (lf 1144019866924777536) (lf 15034163400) (lf 15034163400)) (node (lf 1810621) (lf 675614716265152520) (lf 1810621) (lf 1810621))) (node (node (lf 10000416900) (lf 9060384820) (lf 882806693040783396) (lf 10000416900)) (node (lf 12684992669) (lf 16643981364) (lf 12684992669) (lf 12684992669)) (node (lf 141302345441441) (lf 136347495727188) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408153) (lf 666609716033650700) (lf 3408153) (lf 3408153))) (node (node (lf 4228112407) (lf 119852807929867) (lf 1044931877553176624) (lf 4228112407)) (node (lf 55530505150531) (lf 139653412798566) (lf 55530505150531) (lf 55530505150531)) (node (lf 136355080093896) (lf 101165002874900) (lf 136355080093896) (lf 136355080093896)) (node (lf 3162439) (lf 7453367388276404027404) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 3506557) (lf 747685509140365334) (lf 1368199)) (node (lf 59926672416781) (lf 1117002666804314136) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062970472097464516) (lf 119852807929908) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958549) (lf 1103490773510832196) (lf 958549) (lf 958549))) (node (node (lf 1433735) (lf 12885426187) (lf 972888580521803802) (lf 1433735)) (node (lf 12550824099) (lf 864776897073512476) (lf 12550824099) (lf 12550824099)) (node (lf 121510733373595) (lf 9150503904843137646664) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708850118846) (lf 6272631650169745866760) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 50031738740763) (lf 918836587893719098) (lf 8560289139485441769508) (lf 50031738740763)) (node (lf 12953575583) (lf 119859653066816) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 8486511200076538052698) (lf 59930162274341) (lf 59930162274341)) (node (lf 3195173) (lf 828747003226963980) (lf 3195173) (lf 3195173))) (node (node (lf 106113677893777) (lf 1117015860944044043) (lf 127555697705040) (lf 106113677893777)) (node (lf 56630151028807) (lf 8043645201829859950636) (lf 56630151028807) (lf 56630151028807)) (node (lf 129757540335786) (lf 87970997559318) (lf 129757540335786) (lf 129757540335786)) (node (lf 3178833) (lf 1071933684510752780) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1138821) (lf 3342687) (lf 738671708118220820) (lf 1138821)) (node (lf 12013838499) (lf 85767678558232) (lf 118760544010310) (lf 12013838499)) (node (lf 44535120453641) (lf 981879283478380588) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718415) (lf 1103490771363348516) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155211) (lf 105557411430411) (lf 855785094336987158) (lf 1155211)) (node (lf 8707709976289488486540) (lf 123152013983768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 864793389747929146) (lf 14966972615) (lf 14966972615)) (node (lf 206716307144808) (lf 127557845344360) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1204243) (lf 16644104312) (lf 108864000491590) (lf 1204243)) (node (lf 855785096216887446) (lf 8486484144393913319452) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 69825498701911) (lf 1035937872303915080) (lf 69825498701911) (lf 69825498701911)) (node (lf 3482023) (lf 882780299124572168) (lf 3482023) (lf 3482023))) (node (node (lf 156132597514252) (lf 105559827677195) (lf 8560289140584953397286) (lf 156132597514252)) (node (lf 106115691323553) (lf 126457528238156) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407277777063) (lf 1103472077786349576) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244337) (lf 7305658327697637818380) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3457383) (lf 891813891221798932) (lf 872488965)) (node (lf 94569074278532) (lf 819224) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044953874296258756) (lf 918839882200645684) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1657385143260479536) (lf 1103512761730449446) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 112710479093893) (lf 774704900767711243) (lf 1044917583902015510) (lf 112710479093893)) (node (lf 12819243183) (lf 10469802012) (lf 12819243183) (lf 12819243183)) (node (lf 1531287650685304852) (lf 9150566947541339553850) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 1007675) (lf 828743704423596040) (lf 1007675) (lf 1007675))) (node (node (lf 29139004465171) (lf 1008900880973791243) (lf 127557845647464) (lf 29139004465171)) (node (lf 105015911211163) (lf 136350985551916) (lf 105015911211163) (lf 105015911211163)) (node (lf 9371954918371161129118) (lf 9372062994310682837068) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211535) (lf 5534689831825006821388) (lf 3211535) (lf 3211535))) (node (node (lf 103914386137229) (lf 9060401236) (lf 1044936280431722544) (lf 103914386137229)) (node (lf 97322144410151951708749891) (lf 14630551642) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9076870067985174806694) (lf 134699570298892) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 792710505600253964) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 909808493958610964) (lf 13221601413)) (node (lf 11745468587) (lf 102261292744728) (lf 11745468587) (lf 11745468587)) (node (lf 1679437) (lf 981896874993221684) (lf 1679437) (lf 1679437)) (node (lf 2007267) (lf 1103512762401538096) (lf 2007267) (lf 2007267))) (node (node (lf 647199) (lf 1144000076319801372) (lf 7453277323980437848090) (lf 647199)) (node (lf 105564995961004) (lf 981870486713958428) (lf 105564995961004) (lf 105564995961004)) (node (lf 136354476007624) (lf 981890278594658368) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544902529118) (lf 7453178234893030866952) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 47830836387863) (lf 5771788299) (lf 1044936279626416164) (lf 47830836387863)) (node (lf 69823350956091) (lf 112162668904506) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564909216) (lf 119853479051350) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162395) (lf 8781316788803793485836) (lf 3162395) (lf 3162395))) (node (node (lf 10805829783) (lf 6711590923) (lf 107764488208452) (lf 10805829783)) (node (lf 55531042086981) (lf 900814488306352172) (lf 55531042086981) (lf 55531042086981)) (node (lf 16644907208) (lf 81371712847892) (lf 16644907208) (lf 16644907208)) (node (lf 3293511) (lf 7453376395475658784780) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40133852274697) (lf 3408255) (lf 882793497961725974) (lf 40133852274697)) (node (lf 11068532857727317475340) (lf 1008918473160097816) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854107422429315212) (lf 139646433148980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523817079) (lf 1103509465208782916) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 1106004) (lf 1044919782925271066) (lf 1695919)) (node (lf 1387172460461703188) (lf 8043681221830785957916) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120410684874907) (lf 1035937872303784008) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067257) (lf 6494019600652427411464) (lf 17249067257) (lf 17249067257))) (node (node (lf 87421711769747) (lf 102263641784378) (lf 855785095410728998) (lf 87421711769747)) (node (lf 12819325103) (lf 136352327729216) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 1144034160576069722) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211559) (lf 8191048000041778364428) (lf 3211559) (lf 3211559))) (node (node (lf 864779649745649808) (lf 136347495727115) (lf 130856380727406) (lf 864779649745649808)) (node (lf 98531217785703672605851654) (lf 900814489111822380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893005) (lf 765696607303057434) (lf 893005) (lf 893005)) (node (lf 3375445) (lf 675621313334919188) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286725) (lf 3539285) (lf 792721505279934484) (lf 286725)) (node (lf 1008911880453062800) (lf 1117019160754192486) (lf 891820483728162884) (lf 1008911880453062800)) (node (lf 127007486189767) (lf 9150503889449974857772) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941709) (lf 12349341819) (lf 1941709) (lf 1941709))) (node (node (lf 9740205143287027277830) (lf 1105931) (lf 1044923084547358742) (lf 9740205143287027277830)) (node (lf 103915460059301) (lf 6711574552) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 1144034160575987764) (lf 6376005711) (lf 6376005711)) (node (lf 7986798679) (lf 1103509465343000646) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 1138774) (lf 101166211137574) (lf 5435957261)) (node (lf 12416606359) (lf 8043699236229295472668) (lf 12416606359) (lf 12416606359)) (node (lf 999919527894007962) (lf 109957874368584) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 17248821441) (lf 855785093397463048) (lf 17248821441) (lf 17248821441))) (node (node (lf 120409073885339) (lf 1116994971229945914) (lf 118759605190694) (lf 120409073885339)) (node (lf 17114325167) (lf 119860189937736) (lf 17114325167) (lf 17114325167)) (node (lf 57731273252903) (lf 1144037459110953056) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195179) (lf 891800696545394700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204359) (lf 3514795) (lf 6494019607249497178132) (lf 1204359)) (node (lf 12013887651) (lf 1144000075715018776) (lf 1044953874094161990) (lf 12013887651)) (node (lf 57729796874249) (lf 9372062976718496792620) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976937) (lf 1044925281758674980) (lf 7449976937) (lf 7449976937))) (node (node (lf 42334217805837) (lf 9328820248) (lf 1044936278686892054) (lf 42334217805837)) (node (lf 3288719399) (lf 1144040757645852696) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 8043699252721969889338) (lf 6510223433) (lf 6510223433)) (node (lf 141303956185305) (lf 5460866824533992112136) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403094675) (lf 17046790270) (lf 130854233047150) (lf 10403094675)) (node (lf 1107989973884518550) (lf 11543150636) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 105785658228184424664121374) (lf 1035940071327039564) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227913) (lf 972886380290555912) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638235) (lf 109960223178824) (lf 118759605223466) (lf 103914654638235)) (node (lf 141300197695649) (lf 819284) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407143526567) (lf 1103490769484300296) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473717) (lf 6494019602851450667020) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 1071957876316946452) (lf 2483134469)) (node (lf 1324114368157466630) (lf 94563637493784) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1663051) (lf 1144019866924613684) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 101166881923120) (lf 974947) (lf 974947))) (node (node (lf 7527046280383705464964) (lf 864776894657298443) (lf 855771900465889306) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 7527046286976412385308) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 7527172407557188288576) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105565) (lf 972858892499451912) (lf 2105565) (lf 2105565))) (node (node (lf 46732801155093) (lf 102263641554996) (lf 828755800930730020) (lf 46732801155093)) (node (lf 846779546229620890) (lf 13690830900) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 23623114846) (lf 136347495612500) (lf 23623114846) (lf 23623114846)) (node (lf 3227925) (lf 6272559594774731063308) (lf 3227925) (lf 3227925))) (node (node (lf 8117414157133615939724) (lf 6711574539) (lf 972885283463266352) (lf 8117414157133615939724)) (node (lf 13624729795) (lf 126458870415456) (lf 13624729795) (lf 13624729795)) (node (lf 7047274569) (lf 134700913033236) (lf 7047274569) (lf 7047274569)) (node (lf 3506497) (lf 101164465651724) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1105927) (lf 3187075) (lf 1071938082557263892) (lf 1105927)) (node (lf 12550758563) (lf 105559827677208) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 5772050484) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 16443441336) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 1105972) (lf 999900282681540634) (lf 1302673)) (node (lf 1466419) (lf 7527109337371195686940) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002650) (lf 1144019866924908608) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358887615) (lf 101165808287752) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671546515) (lf 136348502523956) (lf 8560172045895129923620) (lf 10671546515)) (node (lf 11732696719620923932718) (lf 12483067962) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 1892579) (lf 1117015860944044118) (lf 1892579) (lf 1892579)) (node (lf 3375389) (lf 7010438364923710062604) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 1008926169741606923) (lf 999907981276201030) (lf 14966579355)) (node (lf 112163609419970) (lf 94564711301164) (lf 112163609419970) (lf 112163609419970)) (node (lf 16040878283) (lf 1103503964429336596) (lf 16040878283) (lf 16040878283)) (node (lf 3342667) (lf 972888579582279692) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3359067) (lf 891800697082265620) (lf 286731)) (node (lf 6644080675) (lf 10469212184) (lf 8560199085085080240196) (lf 6644080675)) (node (lf 1035941177416278150) (lf 94564711563308) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8523735143) (lf 134705744969832) (lf 8523735143) (lf 8523735143))) (node (node (lf 109960357789828) (lf 1105944) (lf 828752501456273430) (lf 109960357789828)) (node (lf 97318390243469) (lf 119852807929880) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 136347495727156) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 1103512764146368586) (lf 17114783975) (lf 17114783975))) (node (node (lf 9731940489) (lf 1106020) (lf 101166882226224) (lf 9731940489)) (node (lf 12416508055) (lf 85768618541084) (lf 12416508055) (lf 12416508055)) (node (lf 15101305037) (lf 8265123239698251857992) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 101164197216264) (lf 3195139) (lf 3195139))) (node (node (lf 6862900449933387776138) (lf 918839882200645643) (lf 882796791798988838) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 136352864600136) (lf 175926223028272) (lf 175926223028272)) (node (lf 108203214782563847118798918) (lf 1144040757645852772) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375405) (lf 6272631652368769122316) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335435) (lf 3391845) (lf 7305703368091958116372) (lf 1335435)) (node (lf 55528894341157) (lf 12885426200) (lf 1044946171204337738) (lf 55528894341157)) (node (lf 128107668906183) (lf 102260219002932) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449944113) (lf 134702523793446) (lf 7449944113) (lf 7449944113))) (node (node (lf 86321394720901) (lf 6711083019) (lf 882787995705966614) (lf 86321394720901)) (node (lf 4228243499) (lf 105563585773596) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 981886979388637242) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360920) (lf 6493884492663606050824) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013723795) (lf 864785690750451723) (lf 118760544665670) (lf 12013723795)) (node (lf 34638576050203) (lf 112161729380396) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 981896875664425036) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178765) (lf 8560199052099731406856) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186381) (lf 981896874993221643) (lf 118758664962090) (lf 103914386186381)) (node (lf 9445602264933595480224) (lf 14630469718) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131407143297191) (lf 1103509461182251016) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391803) (lf 7453250294686092181516) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 7453367392674450538516) (lf 4630814725)) (node (lf 15503515811) (lf 119852807651352) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 981894675969933364) (lf 13893214411) (lf 13893214411)) (node (lf 1007699) (lf 1103492971191943216) (lf 1007699) (lf 1007699))) (node (node (lf 253969) (lf 85771235786780) (lf 87971265642522) (lf 253969)) (node (lf 1450033) (lf 9150359765465805717532) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 981890277923520576) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007229) (lf 828744803935240200) (lf 2007229) (lf 2007229))) (node (node (lf 85771907383428) (lf 109960223064116) (lf 792723699739787300) (lf 85771907383428)) (node (lf 12685107357) (lf 15033172020) (lf 12685107357) (lf 12685107357)) (node (lf 123710025212121) (lf 123152013983828) (lf 123710025212121) (lf 123710025212121)) (node (lf 3277079) (lf 7231790286609372577804) (lf 3277079) (lf 3277079))) (node (node (lf 2080595991) (lf 139647037456468) (lf 8560181059691454447664) (lf 2080595991)) (node (lf 15235375299) (lf 16643981412) (lf 15235375299) (lf 15235375299)) (node (lf 8121032777) (lf 1103478675661520916) (lf 8121032777) (lf 8121032777)) (node (lf 3178821) (lf 7453340366678639755276) (lf 3178821) (lf 3178821)))) (node (node (node (lf 581639) (lf 3416479) (lf 828747003898052630) (lf 581639)) (node (lf 26941055131661) (lf 981894675969933336) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871749) (lf 126450682986548) (lf 130305886871749) (lf 130305886871749)) (node (lf 1108019663920054450) (lf 134702925742142) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433739) (lf 12482723851) (lf 8560172040397571784730) (lf 1433739)) (node (lf 1532083) (lf 9150422815860589019164) (lf 1532083) (lf 1532083)) (node (lf 122610379350227) (lf 8043699260418551283784) (lf 122610379350227) (lf 122610379350227)) (node (lf 140204310257855) (lf 118757994332168) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 153933305774088) (lf 864793392096739386) (lf 118758262308900) (lf 153933305774088)) (node (lf 106115691405471) (lf 112163071557696) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859747) (lf 1144040757645852758) (lf 1859747) (lf 1859747)) (node (lf 3490077) (lf 8191029985643268849676) (lf 3490077) (lf 3490077))) (node (node (lf 106113677910173) (lf 1144034161180262490) (lf 118760813297738) (lf 106113677910173)) (node (lf 112163609419908) (lf 8043618180232095678508) (lf 112163609419908) (lf 112163609419908)) (node (lf 130857723248842) (lf 1071938083429924884) (lf 130857723248842) (lf 130857723248842)) (node (lf 3457357) (lf 118756651696140) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548899) (lf 3490139) (lf 6272631656766815633428) (lf 548899)) (node (lf 3422904355) (lf 900805692213133336) (lf 1044953873959944260) (lf 3422904355)) (node (lf 57729259987013) (lf 1116987273641639980) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114718439) (lf 134702523777060) (lf 17114718439) (lf 17114718439))) (node (node (lf 221195) (lf 9328558104) (lf 6494019608349008805910) (lf 221195)) (node (lf 6936768500368374268044) (lf 1008926169741606936) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 1144050653250650164) (lf 13893198023) (lf 13893198023)) (node (lf 1693419988264583272) (lf 134705744511056) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456905) (lf 15435874315) (lf 1071953479075741744) (lf 11879456905)) (node (lf 12819259543) (lf 85768618557468) (lf 12819259543) (lf 12819259543)) (node (lf 53332690034775) (lf 9371927884122838220872) (lf 53332690034775) (lf 53332690034775)) (node (lf 3318163) (lf 972881982243979272) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 981890277923356683) (lf 1071947978161913894) (lf 1286173)) (node (lf 106115691421873) (lf 119860458373196) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608643239) (lf 1103458883646619656) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506477) (lf 8560027917512914272268) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1597603) (lf 3539301) (lf 8781442893991406600212) (lf 1597603)) (node (lf 11544076450) (lf 704536) (lf 1044957166320730192) (lf 11544076450)) (node (lf 119310502109321) (lf 1035930175722176564) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315529777) (lf 1103492970520854566) (lf 7315529777) (lf 7315529777))) (node (node (lf 112710479126669) (lf 139647037456408) (lf 909809593470238742) (lf 112710479126669)) (node (lf 7449600047) (lf 10469687324) (lf 7449600047) (lf 7449600047)) (node (lf 119860928987282) (lf 102261292974138) (lf 119860928987282) (lf 119860928987282)) (node (lf 9445854496202495295672) (lf 5534689829625983565832) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 7748434236364146507923) (lf 94567328809004) (lf 127554087092304) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 123156845821996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621479630) (lf 1117004865827799116) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3293453) (lf 999917873659625480) (lf 3293453) (lf 3293453))) (node (node (lf 121506840682645) (lf 1117004865827602443) (lf 101166881570864) (lf 121506840682645)) (node (lf 6644342851) (lf 16643981398) (lf 6644342851) (lf 6644342851)) (node (lf 8781695141208057757862) (lf 1103478675124649996) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3522875) (lf 8781415867995595816972) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 891794095449096212) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 139646432870424) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698537163) (lf 1144024264971190324) (lf 14698537163) (lf 14698537163)) (node (lf 679987) (lf 134704671359024) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 1008892084880637963) (lf 7453232287984164061210) (lf 385035)) (node (lf 106114751783085) (lf 918820090991247388) (lf 106114751783085) (lf 106114751783085)) (node (lf 16644833497) (lf 981890277923536960) (lf 16644833497) (lf 16644833497)) (node (lf 1153055660864929980) (lf 720660611901636616) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 85771907383428) (lf 5637570571) (lf 891813892295540772) (lf 85771907383428)) (node (lf 864795044787617948) (lf 17046683700) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1153045214564942040) (lf 139646433263700) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3424537) (lf 972858892767887372) (lf 3424537) (lf 3424537))) (node (node (lf 6375596055) (lf 123154362794070) (lf 1044953872617766960) (lf 6375596055)) (node (lf 46734412161093) (lf 139654620758136) (lf 46734412161093) (lf 46734412161093)) (node (lf 16644907238) (lf 1103486372243030036) (lf 16644907238) (lf 16644907238)) (node (lf 3211591) (lf 882782498147827724) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 3539325) (lf 792721505414152214) (lf 1630343)) (node (lf 59926403915789) (lf 1144024264971190296) (lf 59926403915789) (lf 59926403915789)) (node (lf 990904631520952460) (lf 123151745466420) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958517) (lf 134703328395332) (lf 958517) (lf 958517))) (node (node (lf 1695879) (lf 12886040640) (lf 8560199061995336056858) (lf 1695879)) (node (lf 12550824083) (lf 7527172387765978988572) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 981894675970031688) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708849987774) (lf 6493992579054663139336) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 85231410240267290920763402) (lf 102263641767994) (lf 828755801064947750) (lf 85231410240267290920763402)) (node (lf 17114341567) (lf 123158187999296) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304280644) (lf 9150593986731289870426) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227941) (lf 7010456379322219577356) (lf 3227941) (lf 3227941))) (node (node (lf 123705863938193) (lf 1117015862219309152) (lf 130854232637520) (lf 123705863938193)) (node (lf 56630687899719) (lf 8265006130714777223212) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857051963562) (lf 1103478675795738646) (lf 130857051963562) (lf 130857051963562)) (node (lf 3211601) (lf 8781695091172493295628) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 972867689397911572) (lf 1204357)) (node (lf 15235063971) (lf 981870486713761816) (lf 999907975236288582) (lf 15235063971)) (node (lf 57729259986953) (lf 9150566939844758159404) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718383) (lf 134701180911652) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269899) (lf 109960223064088) (lf 891813891356016662) (lf 1269899)) (node (lf 8707709974640019669132) (lf 1035951066443415576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 8486367067296275890234) (lf 16040714439) (lf 16040714439)) (node (lf 141303956300009) (lf 134706148081774) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1543675923) (lf 16643981323) (lf 12349341776) (lf 1543675923)) (node (lf 1107989974287270054) (lf 9150566931048665137180) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332690001951) (lf 1117002666804543560) (lf 53332690001951) (lf 53332690001951)) (node (lf 3514795) (lf 972885280778911752) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 1116998268757737483) (lf 828759099868315690) (lf 1279038238836817932)) (node (lf 141300197744817) (lf 136353133035596) (lf 141300197744817) (lf 141300197744817)) (node (lf 135805324288199) (lf 1103473177297993736) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309873) (lf 7453232280287582666764) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409359877) (lf 3309929) (lf 101165002522644) (lf 1409359877)) (node (lf 11544076420) (lf 15435874328) (lf 11544076420) (lf 11544076420)) (node (lf 972888033719779464) (lf 105558753935412) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1657385142991847472) (lf 1103478677137915946) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 112711552835717) (lf 774704907143184412) (lf 1071939182068891670) (lf 112711552835717)) (node (lf 16040468655) (lf 126454307012636) (lf 16040468655) (lf 16040468655)) (node (lf 12544308434414017740820) (lf 9371927876426256826426) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1007725) (lf 7231790284410349322248) (lf 1007725) (lf 1007725))) (node (node (lf 46732801122323) (lf 1008900883859898412) (lf 1044957170078908510) (lf 46732801122323)) (node (lf 102816351084699) (lf 139649520484396) (lf 102816351084699) (lf 102816351084699)) (node (lf 1144037465621381278) (lf 119852807929940) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244303) (lf 5682263784414951669772) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 5772050443) (lf 1071957878195994672) (lf 121506572181645)) (node (lf 13356277955) (lf 126458467762266) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 999876090942701580) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 972874285930905612) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 972888580119150612) (lf 11074183301)) (node (lf 102815948431523) (lf 918839882200645656) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388921925) (lf 112156897542196) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007251) (lf 134703329247300) (lf 2007251) (lf 2007251))) (node (node (lf 647215) (lf 1144000075715018763) (lf 792718202181648410) (lf 647215)) (node (lf 97318457409680) (lf 85768618278940) (lf 97318457409680) (lf 97318457409680)) (node (lf 1794139) (lf 8486484164185122619456) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 693629114774667272) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10256524826167014998022) (lf 119852807651339) (lf 1071957877390688292) (lf 10256524826167014998022)) (node (lf 69823350956079) (lf 12482936890) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214430691488) (lf 1035947767908483158) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3195163) (lf 720658413146783756) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 136348502523990) (lf 118760410644548) (lf 12819112095)) (node (lf 97926090784102505085681668) (lf 918828887084269612) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040960227) (lf 134700107169812) (lf 16040960227) (lf 16040960227)) (node (lf 3342663) (lf 891789697402585100) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9739988966106397196292) (lf 3441023) (lf 891800697216483350) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 112156897542168) (lf 97318390292645) (lf 97318390292645)) (node (lf 1062970472097415308) (lf 1008926169741606964) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147495) (lf 1103512763743715396) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 688139) (lf 1071941381092147226) (lf 7600842271574581133446)) (node (lf 11363716796102272647188) (lf 900805694092541980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999920078253867210) (lf 1117002666804412488) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249067233) (lf 972870987127537672) (lf 17249067233) (lf 17249067233))) (node (node (lf 102815008792731) (lf 102260353220619) (lf 882806693175001126) (lf 102815008792731)) (node (lf 12819325087) (lf 139650862661696) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076773038304034852) (lf 9371981937213971415130) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227943) (lf 8781343810401557757964) (lf 3227943) (lf 3227943))) (node (node (lf 1008894837821505680) (lf 136348770959460) (lf 1044957171689521246) (lf 1008894837821505680)) (node (lf 98531217821735768226848774) (lf 900814489246040108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892973) (lf 909811794976522266) (lf 892973) (lf 892973)) (node (lf 3391829) (lf 720660612706942996) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548869) (lf 3359063) (lf 101165808386068) (lf 548869)) (node (lf 1335331) (lf 1144050653854679160) (lf 972886384317087812) (lf 1335331)) (node (lf 927851487757353094) (lf 9371864818334892130348) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941677) (lf 111061412782154) (lf 1941677) (lf 1941677))) (node (node (lf 79174032212100) (lf 9060122635) (lf 1071944682311630870) (lf 79174032212100)) (node (lf 95119232770189) (lf 126450682986520) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 123152013983796) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 1103512763877933126) (lf 17114800375) (lf 17114800375))) (node (node (lf 3288473609) (lf 15033491552) (lf 891803996422455334) (lf 3288473609)) (node (lf 12819308711) (lf 918820092602056732) (lf 12819308711) (lf 12819308711)) (node (lf 15101305051) (lf 1035937872303800392) (lf 15101305051) (lf 15101305051)) (node (lf 1157564758855778496) (lf 882806691161735176) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 120407194820755) (lf 1116994970222805003) (lf 999900283486847014) (lf 120407194820755)) (node (lf 17114325151) (lf 123158724870216) (lf 17114325151) (lf 17114325151)) (node (lf 56631493189671) (lf 9371981940512506298464) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244331) (lf 909815095054909452) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335431) (lf 3539297) (lf 828755799856988180) (lf 1335431)) (node (lf 15235113123) (lf 11543085080) (lf 8560289158177139441734) (lf 15235113123)) (node (lf 119310502125765) (lf 864793387331960884) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449976913) (lf 1103512761596231716) (lf 7449976913) (lf 7449976913))) (node (node (lf 80999653353768227677749252) (lf 9060401176) (lf 972881983183503382) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 94568469331996) (lf 4228259887) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 918836585276473402) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303956185273) (lf 720652915320127496) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 94561490010123) (lf 104464342712382) (lf 12013707411)) (node (lf 16711688377) (lf 102266124582956) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195727) (lf 1117004865827668044) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260681) (lf 8191246156226359771144) (lf 3260681) (lf 3260681))) (node (node (lf 121506840682651) (lf 109957874253835) (lf 972885283060613162) (lf 121506840682651)) (node (lf 141300197630113) (lf 15435874388) (lf 141300197630113) (lf 141300197630113)) (node (lf 127008828350631) (lf 1103492968507588616) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506485) (lf 828755799320117260) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 855765298430066708) (lf 4630618117)) (node (lf 1324114368627269638) (lf 94564711235608) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 99739700883462732043010058) (lf 918844280247222324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 1103486374122078256) (lf 974931) (lf 974931))) (node (node (lf 7527046286980976582794) (lf 900805696709787676) (lf 882793498230161434) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 774704903452196892) (lf 16040452263) (lf 16040452263)) (node (lf 65427317907527) (lf 918839883811356736) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105533) (lf 8191020976244990836744) (lf 2105533) (lf 2105533))) (node (node (lf 46732801187861) (lf 102258474123275) (lf 972870989006585892) (lf 46732801187861)) (node (lf 855786745484361882) (lf 688180) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556818512) (lf 1008926169741606996) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162391) (lf 6493920523659648335884) (lf 3162391) (lf 3162391))) (node (node (lf 8117414155484147122316) (lf 136348502523988) (lf 8560172052492199690288) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 136354475212896) (lf 14161600707) (lf 14161600707)) (node (lf 8121032805) (lf 87970863341588) (lf 8121032805) (lf 8121032805)) (node (lf 3522881) (lf 118759604977676) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3219847) (lf 999917874464931860) (lf 73735)) (node (lf 6862972516324592599178) (lf 1035933474257109016) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386380) (lf 119852807913524) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859795) (lf 14497022075) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 425995) (lf 1044936278955327514) (lf 1433745)) (node (lf 3959857203) (lf 837755298235498524) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844702937114) (lf 9372062987713613070400) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358756543) (lf 882793497022201864) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 86871553228934) (lf 136347495333899) (lf 891802891542118436) (lf 86871553228934)) (node (lf 11732696719070832476190) (lf 136351925076026) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15504007363) (lf 1144037459110920278) (lf 15504007363) (lf 15504007363)) (node (lf 3391773) (lf 7231799293808627335180) (lf 3391773) (lf 3391773))) (node (node (lf 12819095703) (lf 119853479051275) (lf 1044943977549987910) (lf 12819095703)) (node (lf 918844288368394372) (lf 1144008871808237612) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040878251) (lf 1103509461987557396) (lf 16040878251) (lf 16040878251)) (node (lf 3375437) (lf 8191264172823892541452) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548875) (lf 3391835) (lf 87970862989332) (lf 548875)) (node (lf 2886000675) (lf 774704900767711256) (lf 118760409792580) (lf 2886000675)) (node (lf 1035941177349128326) (lf 1116987273641623596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449927727) (lf 1103473179177041956) (lf 7449927727) (lf 7449927727))) (node (node (lf 109960827576454) (lf 1138712) (lf 738672807629848598) (lf 109960827576454)) (node (lf 130304007577741) (lf 123151745466392) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 139646433263668) (lf 6375989319) (lf 6375989319)) (node (lf 2089207) (lf 16443441232) (lf 2089207) (lf 2089207))) (node (node (lf 10805715085) (lf 819211) (lf 96767761317936) (lf 10805715085)) (node (lf 16577405095) (lf 1035913683047972892) (lf 16577405095) (lf 16577405095)) (node (lf 15101304989) (lf 981894676641169480) (lf 15101304989) (lf 15101304989)) (node (lf 3227907) (lf 118759604944904) (lf 3227907) (lf 3227907))) (node (node (lf 8043492070650799079562) (lf 105562176651328) (lf 8560172046994641551398) (lf 8043492070650799079562)) (node (lf 21475369022) (lf 139651399532616) (lf 21475369022) (lf 21475369022)) (node (lf 108203214782563847118798886) (lf 1144050653250650212) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391789) (lf 828752500785184780) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3424613) (lf 792714903646765076) (lf 1597579)) (node (lf 10773132750418740527108) (lf 13422362648) (lf 122060286967888) (lf 10773132750418740527108)) (node (lf 119310502125705) (lf 102260353220660) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449747505) (lf 101166210834470) (lf 7449747505) (lf 7449747505))) (node (node (lf 95117487743109) (lf 126452897726488) (lf 8560172038198548529174) (lf 95117487743109)) (node (lf 7449468971) (lf 109961632350236) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 102261292957754) (lf 6107619411) (lf 6107619411)) (node (lf 9445854497302812360888) (lf 7231754255613330292744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14161207443) (lf 918828887084204043) (lf 1044943975939375174) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 11543412780) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 140202833862815) (lf 1008918473428697164) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195149) (lf 118756383260680) (lf 3195149) (lf 3195149))) (node (node (lf 121506572230797) (lf 1008918473160097803) (lf 999917875941326890) (lf 121506572230797)) (node (lf 9445602263833815416992) (lf 15033172054) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135805189808295) (lf 1103512759717183496) (lf 135805189808295) (lf 135805189808295)) (node (lf 3440955) (lf 972870987395973132) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3539313) (lf 882786896194338836) (lf 9463472261)) (node (lf 15503581351) (lf 6711312408) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 109957874253876) (lf 120410282221763) (lf 120410282221763)) (node (lf 1007667) (lf 96764875636784) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 85770967367708) (lf 118757994479642) (lf 385041)) (node (lf 4362477615) (lf 837755296490618908) (lf 4362477615) (lf 4362477615)) (node (lf 136904298930377) (lf 105559827841088) (lf 136904298930377) (lf 136904298930377)) (node (lf 1941725) (lf 7231799291609604079624) (lf 1941725) (lf 1941725))) (node (node (lf 85771907383428) (lf 109955995041803) (lf 972874287541518372) (lf 85771907383428)) (node (lf 12953559213) (lf 819252) (lf 12953559213) (lf 12953559213)) (node (lf 123710025179297) (lf 1117015860944044116) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 7305577262904345001996) (lf 3293463) (lf 3293463))) (node (node (lf 4228112411) (lf 139646433132555) (lf 118759067615280) (lf 4228112411)) (node (lf 1613893) (lf 17046683748) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 792714906532446228) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227973) (lf 8191210129628363997196) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 3441021) (lf 7453178242589612261398) (lf 1122439)) (node (lf 24741897609229) (lf 1008916274136809496) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 136347495596084) (lf 112713566560397) (lf 112713566560397)) (node (lf 991349) (lf 118760007491646) (lf 991349) (lf 991349))) (node (node (lf 1695883) (lf 12483387450) (lf 7453376403172240179226) (lf 1695883)) (node (lf 1466531) (lf 864776895999770652) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 918844281857867848) (lf 122610379350171) (lf 122610379350171)) (node (lf 140203773386943) (lf 999887087334047752) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1269787) (lf 864793387331960843) (lf 1044925280483409956) (lf 1269787)) (node (lf 140200686117051) (lf 12885590080) (lf 140200686117051) (lf 140200686117051)) (node (lf 55531981545509) (lf 1144050653250650198) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522845) (lf 8781325796003048243212) (lf 3522845) (lf 3522845))) (node (node (lf 123705863954589) (lf 1144034160575987723) (lf 14497022032) (lf 123705863954589)) (node (lf 1630279) (lf 837764095402262572) (lf 1630279) (lf 1630279)) (node (lf 130857723248810) (lf 87970997510166) (lf 130857723248810) (lf 130857723248810)) (node (lf 3490125) (lf 999876089399083020) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 6493992585651732906004) (lf 77978150488493595035746308)) (node (lf 11208532131) (lf 918820090991050776) (lf 1071975471724216388) (lf 11208532131)) (node (lf 40136939708425) (lf 1144008871808516140) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 1103486373316771876) (lf 16040911055) (lf 16040911055))) (node (node (lf 352267) (lf 102263641554968) (lf 828759098526138390) (lf 352267)) (node (lf 8707709976289488486564) (lf 119853479051288) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 7527136375461634375738) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 134706147213392) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879587985) (lf 15436177510) (lf 104465953980478) (lf 11879587985)) (node (lf 12819161239) (lf 1035913683047989276) (lf 12819161239) (lf 12819161239)) (node (lf 69825498701915) (lf 9150593976835685220424) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 7305793433487435923464) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 981890281211904064) (lf 999917875672891430) (lf 15944730714125)) (node (lf 106115691389105) (lf 123158993305676) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726957799) (lf 1103463281693196296) (lf 135805726957799) (lf 135805726957799)) (node (lf 3522861) (lf 6272640659568023879692) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3359079) (lf 855785094202769428) (lf 7158066364012550996100)) (node (lf 94569074278532) (lf 14630469656) (lf 8781695136252470034526) (lf 94569074278532)) (node (lf 128106595131529) (lf 1144016568389681204) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047094321) (lf 134701315129382) (lf 7047094321) (lf 7047094321))) (node (node (lf 112711552868493) (lf 10469212171) (lf 972888580253368342) (lf 112711552868493)) (node (lf 11879702699) (lf 119857237147676) (lf 11879702699) (lf 11879702699)) (node (lf 46734814781461) (lf 1144016568389910586) (lf 46734814781461) (lf 46734814781461)) (node (lf 1040507) (lf 720657313366704136) (lf 1040507) (lf 1040507))) (node (node (lf 1220629) (lf 94567328825388) (lf 130852622024784) (lf 1220629)) (node (lf 105016045559979) (lf 11543543852) (lf 105016045559979) (lf 105016045559979)) (node (lf 1008928926708908190) (lf 1144026463994675276) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326221) (lf 1044953869933412360) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 1117004867103031372) (lf 118759605272624) (lf 103914654638221)) (node (lf 5033746499) (lf 17046683734) (lf 5033746499) (lf 5033746499)) (node (lf 9076843046387410583718) (lf 1103490769752735756) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244351) (lf 828759097855049740) (lf 3244351) (lf 3244351)))) (node (node (node (lf 10000375941) (lf 3375481) (lf 972886381095862292) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 900822184887795736) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698504387) (lf 112155823800372) (lf 14698504387) (lf 14698504387)) (node (lf 111830139851395718072385586) (lf 118759067967536) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647179) (lf 85768618082315) (lf 7453250302382673575962) (lf 647179)) (node (lf 106114751766673) (lf 85767544537116) (lf 106114751766673) (lf 106114751766673)) (node (lf 16644776136) (lf 105559827857472) (lf 16644776136) (lf 16644776136)) (node (lf 2089087) (lf 828747002958528520) (lf 2089087) (lf 2089087))) (node (node (lf 10470203524) (lf 9328820276) (lf 101166076264484) (lf 10470203524)) (node (lf 1564735) (lf 105565599039546) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 1117019159478976596) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490073) (lf 8191020978444014092300) (lf 3490073) (lf 3490073))) (node (node (lf 6375858207) (lf 123151745466379) (lf 891820490707484740) (lf 6375858207)) (node (lf 55530505183301) (lf 837764092583641132) (lf 55530505183301) (lf 55530505183301)) (node (lf 15638249672) (lf 1103490770289606676) (lf 15638249672) (lf 15638249672)) (node (lf 3227975) (lf 8191237151226128269324) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 3359103) (lf 101165808402454) (lf 1122313)) (node (lf 11068532859376786292772) (lf 112155823800344) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1062962225558880396) (lf 6711590964) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2040053) (lf 134704671522884) (lf 2040053) (lf 2040053))) (node (node (lf 1433759) (lf 13422878792) (lf 8781559990880253329434) (lf 1433759)) (node (lf 29140480991253) (lf 900805693018800156) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 1008916274136907848) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708313116862) (lf 828752500516749320) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85232590831888008332066826) (lf 102260219002891) (lf 828759099599880230) (lf 85232590831888008332066826)) (node (lf 140200686117039) (lf 12885721152) (lf 140200686117039) (lf 140200686117039)) (node (lf 107598678076773038304280612) (lf 1035947767908565082) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 7453178237092054122508) (lf 3309861) (lf 3309861))) (node (node (lf 123708011454621) (lf 1144037459715145824) (lf 122060287705182) (lf 123708011454621)) (node (lf 56630687883331) (lf 864785693166534700) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941613) (lf 134700241387542) (lf 1941613) (lf 1941613)) (node (lf 3244369) (lf 720658413683654676) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 6494001592850987663380) (lf 1335429)) (node (lf 11476983971) (lf 85768618082328) (lf 1044943972181082182) (lf 11476983971)) (node (lf 57729796874309) (lf 1008900881242652716) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203773452495) (lf 134704671260708) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1400971) (lf 112155286503435) (lf 101165136740374) (lf 1400971)) (node (lf 8707709976289488437388) (lf 1144037459110920216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 900822185693216826) (lf 16040845519) (lf 16040845519)) (node (lf 136905775456473) (lf 130856380227694) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812111379) (lf 16644137080) (lf 14497022112) (lf 1812111379)) (node (lf 1107989974287270038) (lf 1008892085149630492) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 69825498701855) (lf 9150620998433449492552) (lf 69825498701855) (lf 69825498701855)) (node (lf 3383707) (lf 8191237149027105013768) (lf 3383707) (lf 3383707))) (node (node (lf 156132597465100) (lf 1144019866924613643) (lf 792726998274670634) (lf 156132597465100)) (node (lf 106115557171361) (lf 704596) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805324288167) (lf 1103478674856214536) (lf 135805324288167) (lf 135805324288167)) (node (lf 3375413) (lf 747674509326467084) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 118759605043220) (lf 2483101701)) (node (lf 1368103) (lf 16643981336) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 981890277923356724) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1657384043480219696) (lf 909820591472197674) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 112711552966797) (lf 85765396856843) (lf 999917874599149590) (lf 112711552966797)) (node (lf 11745452199) (lf 136349911810076) (lf 11745452199) (lf 11745452199)) (node (lf 1531287650685190164) (lf 1116994970223149114) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 208915397509228) (lf 7305577260705321746440) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 29139004497941) (lf 94564711235595) (lf 1071984265401319528) (lf 29139004497941)) (node (lf 855787295844221098) (lf 12482723892) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1144036915530023070) (lf 123151745466452) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260687) (lf 720657313635139596) (lf 3260687) (lf 3260687))) (node (node (lf 6936696433977169445004) (lf 119852807913483) (lf 855780691592855600) (lf 6936696433977169445004)) (node (lf 13624713411) (lf 136354072559706) (lf 13624713411) (lf 13624713411)) (node (lf 7047274597) (lf 1103509461450686476) (lf 7047274597) (lf 7047274597)) (node (lf 3408193) (lf 8560081960708442816524) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221666949) (lf 3473785) (lf 118757188567060) (lf 13221666949)) (node (lf 11611234467) (lf 105558753935384) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 1035940071326974004) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007219) (lf 134703463465030) (lf 2007219) (lf 2007219))) (node (node (lf 81605370723245044590002182) (lf 11543830572) (lf 891813891624452122) (lf 81605370723245044590002182)) (node (lf 864788446912544912) (lf 1035913683047710748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232909905995) (lf 9150566950839874437184) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544902398014) (lf 8559982879317617229832) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 84023517438318590189256710) (lf 123154362794036) (lf 7305793448880598712356) (lf 84023517438318590189256710)) (node (lf 69823350956063) (lf 12482953274) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913040483) (lf 1117012562409111638) (lf 6913040483) (lf 6913040483)) (node (lf 3244315) (lf 6051207673089068548108) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 136347495612427) (lf 909835988728627270) (lf 14966595743)) (node (lf 97926681079912863791333380) (lf 94563637559340) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960203) (lf 81372115501076) (lf 16040960203) (lf 16040960203)) (node (lf 3162443) (lf 8191246158425383026700) (lf 3162443) (lf 3162443)))) (node (node (node (lf 79791760533807327459983364) (lf 3473791) (lf 87970997207062) (lf 79791760533807327459983364)) (node (lf 103915728511147) (lf 1035940071326973976) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 119853479051316) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 134703462613062) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1138772) (lf 101166076919844) (lf 1187857)) (node (lf 1387172460461588500) (lf 8486403079600620503068) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 999920078253867162) (lf 1144024264971288648) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249067201) (lf 828759097586614280) (lf 17249067201) (lf 17249067201))) (node (node (lf 120407194837147) (lf 981886979388424203) (lf 891813892429758502) (lf 120407194837147)) (node (lf 17114325179) (lf 112163608428616) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 9372063002007264231514) (lf 1892455) (lf 1892455)) (node (lf 3260711) (lf 765699906978791436) (lf 3260711) (lf 3260711))) (node (node (lf 1008911880453079196) (lf 139647037456484) (lf 1071978769453793374) (lf 1008911880453079196)) (node (lf 98531217821735768159698950) (lf 900814490185564204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315693645) (lf 909811795379175450) (lf 7315693645) (lf 7315693645)) (node (lf 3424597) (lf 7453178241490100633620) (lf 3424597) (lf 3424597)))))))
set_option maxRecDepth 524288 in
private def p35598 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xadc07e473980ce037c39c88650e420204002823ca74f045c0fe532781be4c9c0af53a580e60ae407e53a38842129a9a0c1cf012a4d029d0c0e901f60b729cfc03b01554c9699280dea73b03a4170539b8902019c1db841b07f51c46083848f0b0a1c4239ec0df0e7a1c9404047438e86037a9ccc0e5272f03dc16e53958e4a1fda388c41d00ce1c429c9c73901bd4e461968366847b08f4121538f83d20c92429c86d10a6195a9c6c067007e01f2995c7250f354c560338041084601fa3c0c067265620643c082410022001498a532b80ce1ca43a7932aa64b4c94123538b81ee0b829c4c74b0ebd4e1e15d831c8f1720643c5538580e2059c0f3831ca707048c9c0c07103d2059a9bfc39906514df60a0813f18591f3e42a87cea6f7086414d47dd8f761f729bcc12302a51de63bc80dea6ef01641438233843208ca39dc73b01bd4dd61d18328a6e74d4c1c95371872e0c929b7c0670202029c03f936d8e4a1cc212ac32d04a94dae257851509c94da628a8d84a6cf078c9b2c2bb07114d7e07b935ea69b19bc9a65363824a07229b0c35b0719210643d87ad90da1eb23c4c8410f114d7e07282e0a6a304449a8535d822e0b829adc7f90f761cda9acc05d02a51cd63c588190e694d5e088828d05b14d5608b82b905c14d4e42d87c0a6a30a3416e46978d2e4d3e35f885910da21aa994c0e501e24ca234cc66f095a1a629a6c67b0d2d4d2e43d880f90da203a42dc85d10b51d063a080de8ffb21b43fe53498cea0b9c17d534783ee0eb236fc6830a361b7a9a2c2e705f14d0e2e0924ca607043c981487790f221dc97640878226021a9a0c12126791c5e08687168c23025c308931784ae1e1606f93170f094a9e02992a68493083c2c48248a67f21543be472590aa1c920aec06902b94cf603480df264e058a3d5c8790f554cee33a82f925d61a5a397c8670e5d494632b86bf24a2214299cc71f0dbd4cde922882aa61f15dc32b930f10554cd63bd933390ce1e12992d3250ef94cb60fb83aea64301ac99647798e72219439647178136013c06047158fba037c38b87428e171de43c0870b0e2a1c843ed93208faf1cf406f471181be1ce439e870b0e221c843eb9321a6420202998c0df07f61cf4997c8550fad4cb61078242a65701f4001815ca6530144043474b90aa1d2a993c74b264b215439e53238e7e4a4c0ae479d8e2a1e72990c00707f54c0e04d81b126051d1e4328746a63f01f4982c0df260a1c8298ec8410ec11dfe3bf80dea6234c443bc531b839a057298cc8650ef11d76433875c8fa721943e9531790ce1cea986c39b07111dfe9868740832302740c8474d8e9a21043bf531582ba01f4989c74726232194390530f90f22142986c24126171c543c053098576044416e423d8f02037c38a8740846b08d400f823c832702740c95307841e09020c9c12b03251e6616980df0f324c164328738a607015c060408d80de0232980c073058a085c128484b8c761c6e38d884aa5ff19ec36e92fda48e1a5297dc075077a102a97cc6dd0e3f21dc38f886990d21afa97bc11505b94bd604e8192a5e7126c2aa52d3a5a61eaa95fc221044619b238ec3510a224afa34cc4bb10061a6438e8860a5e302d423e52ef82e20662976c67b0f454bae42c87a190da1e82974c2cd07194b9e33984ab09754b9607d853ca5ab1afc2a392d510d54b8e34586770e060c9c35852e190461c743e2838ea5bf4b5c2a252dda50e00da96dc5450ce612ac41087ff09754b662a192d78ffa4b56436881e8f471adc36f47198f460e3c38c87c0a5a721e43cf52d185f64a2635f92890f454b3e3378698a59b1da43ffc85d0ffd203640688790ec94b2e34386f28eaf1c743ab423780ba08da964c815104a1eca963c7fb258b21e4406480790f2201a961c769258321743d152bf83e602d40e252598cb6496295ec3510da94aee1608266a5731814284845308e5211635b86db0c7221dc43c8844a56f150c95ac85b10ba2082959c6fb0d5d4ac633984ab09714abe00e803307cd0a1610c828504cd4ab624d9278a5570dbc1a052a980de045404352a780de10e404652a58d8a1b4c28681ff03fa07741d452a3824e053229cc3c50a714a862df85c71a714a7e79784191e494a761a58344a53703940748536a5331bfc94bc34f0da94a5607480f903f9101e03a8406a52721043a652918b261674336528f81de03d401b528d8bf219c42be928b8d7e20bc944c85d10dd4a1e10d821d0cd94a1603a8495080d4a0e3438534a50301d43568689081d49fe24f80fca4fb04a425a527b8a1a11e293cc1df0a6d49de34486b2a4eb00cc0aa5273822649c603780868113044c0378435011149be091814e840b143423e41ff840a03940ff46b5899e1ad2936c6770d0e1ac2935c06f022a022a934c11705bd499e08b926587460b82931c6870d1a174a930c2bd0c4514e6050849508b114d629c80f90a69497e35f838d10d621b43df525d8c12197492dc51106a61b5292cc35124af144436a525589c6494e35f880d24a321e4434524f843e099a926c66f0d2e15dc42c882d90da20b213bc27724971afc3c9884d10e1492609481330385491e42b924590f221da921c66f0cfe1a62920c133031d48fe2fe82d10c7d48f635c8515095e138a91dc2d10bfa09da34ac66f0d2948e625084a51a61) (ReplayFast.packedGroup 6 0x156e27b92408aaf156c3628556a8bb0aec16e545b824a07640d0818ca8b3041402384650155515e0c68191026613f2a2ac0530872022aa29c7210101514602b8152a89f076c1cd8202a89b00fc04047938ada1e4a85bc4dd0a6d16a62d185a90cd9417682e8169216d4e2e34786f087934e2c0fd4311860a0c441e3c3c9078e19b23c2c097055a0cb43c2544ba622090aa24c3a707421b529f8c1dd27e1511e15d811707360b62a22c4ad09c5510e0ed8166a88308249f1938ca87f10bc045543d88521022a1dc07103ce03f2a1cc03b0842119403f9437a6da02a2a1ac6050be550ce08a9280a8630e241a69428a78301c49e0542f87360aec9ae542d855e1f5aa15c32d039e05d2a14c2ed0689509e1b680fca4ff07ac93f54258c46508e2b285f2a8430ec41fc541f80c20f9aa0ec1670066101aa0dc3c307d1503e24f940ea833126c207527f859249faa0bc49b081950560f38872a8270ef4a08c49b080d503e37793f6a81b00c40a9432f85ce0cbaa05c4650151502621a808ca80f3f6c2c28fe8a80b00d411c54038b32103a149c74d04850a4614982910da950061de8406a7fb1f7c3a187210fba4ff29ffc6ab09ad4ff604093fb800e0fe29fcc4c902c54fde1648622a7eb06540aa46e78dce1b529f9c3bd081d4fc60d881faa7df15fc20753ed865605d29f5d28704754fa6040931127554f9e3928080a7cb12741de8408a7c71c849f0d31904814f7e0299270a7bb4c2c12053db87620fea14cc607052d0a5614c86d105294ebe2fc88248dcb0b243728388a75b181436a53a38062055298dc74726354e7e1de83e8a727181c14d536f8d7e4d063e3838e87870f0c1e0866ca6730164149847101894c960e887dea4db1bec93652ff8e3e1b6a952c1132503014493848799046150a43ac7ef10a121ce0918166864709a411b431b863619941914871804249d23bcc0930ef108f6035823c90df01ac992486d8d6e4ce2388c2a50e2121ae24493ae8e1701b4385436780d60d9a12ac09704a9219e08493a290cb02649d6485d85624d02124c06d04912156049936e909b19dc940483b8a224a9241cc093273d20de35b92fe8d6b19dc35a408180ce020203ec06700f9020e033808280ff019c03f408580ce0212275c6b909d5139e35c84e689c71ae427145798ce215e22bdc6710af505d604a8174848301ac12040ab812602aa12bc09704ad05de04a817682f302540bc43fb80da0fea053c093014d112604c844887f301b41fc43ff80da0ffa1fec06d07f909160358244848701ac121424780d6091a0b1c06902c5057e034815e82c301a40b044478132111a054c09301510bf633a82fc85f719d417d42ff8cea0bfa25fc673097d12f633984bc897719cc25d42f98cea0be212cc09704b1112e04c844a8db71adc36d432f8d760cba274c6b909d1139635c84e4866b1aec19a43338d760cca198c6bb06611a6e337869a897319cc25c46dd8d6e1b72370c6b70dc115f6338857c8aeb19c42ba45778ce215da417c85d1071202e42e880a8eab21743aa482990ba20ba412c86d10511fa643687e88f1f21b43c7476790da1d9a387c8550e1d1dd642a87748e8b21543a247df90ca4e4a384c8650e111f2643287de8f8f1f243e347b58f921ed23d4c7c90f511e5e3e487968edf1f243b747598f921d62411c8251045205641288149007209440147ef904a1fba3b6c8250ed920c6426883a8fdb21343f6481b909a20c232bc8790cad0eee43c83ba903321e441b47bb8f76206a3fcc7bb0ff11f463dd87d08ac720642b148439032210a41ec81910791dde40c87768e1b219c386477390ce1dca35fc8750d7d214643986be905321ac35f47cb90e21afa389c86f0d7d195e42886568ac720a42b143bb8f960eea00bc713002d1c3e38780168e1b1c3400b47098e12005a9ecc32d039e0ab41b153ab80d64eaa98dc12100d24c6a9a2c67526894dae35c936a8dbf1adc36f52bb813e4aea959c67725654ab62a792aca4ef19dc93b52a380ba4a8a142c09f0509116605084588193026c06440c581360312128c07304a1099e04f8266a49f027c92746ad8cee1ab2204c0750811023e037808e8187026c06140c181360302063c09b018d059e0388166811701bc04546af8cee1aba359c6770d651ac633b86b0a4830274920418f813a063a0c6c09d0319102e03a840a881b01d42065285878a4a12935c05324d5022602a8088a7af1bf436a4ec19d82065c75847938ad600da0e0c84d0f2506fe0e086d3037d4f563048472a7a7013c08692708ec302543b053d18362015c0ab53cf83be153c0fe53cd8a9e07fa207c075081d1d860bc876104b14c1e2a787b983be14f23c4d2950a791d863c487608efb20643dc43678562073c196930706ce1df442a87b6a797074c3c047e58f761f92954c05325514f26396875b90ca1d6a9e3c093020609c402280a6a78b0a7408882e0a78700cc1f553c183b603f29dfc21704714ef607280e90a7d1e163c282588e7f01bc029808a81bf1cfc06f53bb80a649ca3bcc7790155021e0388167003a021a9dcc0fd0056059a9dbc2bd05c14c8e03380df00ce4c8a9dacb29164e0d6c59e44df89be49429d9c09726794ec63e98720a75f019c04c87152735213e42787c90f8e0e4a9d6c3b708954eae15593068fc3219c3f053a9813e)) (q (ReplayFast.packedGroup 6 0x583e1a58340abfb07840b353c9820a07440cb84e128164f24afe560d8a160722b05c2092c130acc12153e7894e4f9c3fb55e7809e579aa04c0552811581e24e8408ac0b15942fa56038c2e15942d8560188de57fe1df8458abfb047c0cb8176abf71a3c37955f989ee4bd2afbc0c1018a495e1a69256abeb13840bc55f3839a04840b155f180d207543a055ef821e068c06043cd879a19b2af6c0e301c20efc02f8036abd7017c1f555e983a6058aaf3c10d01155796a54869aabc71ffc3e0550986a60714a33812525e92a161a49508943f578c5428a1f028a2c32542c13f028e2a12af1ca4f15ba050463553b980e24ee2af0c07304a200b407e55df90b220b42ba480d901a066aaeec3490da9576e34686f0abb319f434a55d78b8e4d3294bc705252d5756028808caba71a2c2eb86ac85fb194c17e55d18c8e1924acb55cf8a1e1562ac7c68f06ea563a3d2c5c70f4a206c2bb86450ca61a5497582fc8f4b1e9442f82fd0c921a529a3c6d10d864d1aae6c1dd2a55572e32884b70af55726229847aab8f1fbc41954dda58220a4a6e82faab8b0d4c30480bf05354f0e00e93c2a847028404f9422ab870b3431d52898cea4a22424c829109156f633a95bcab831a24adfc7030d5d56f638992c105f1512ea258080ab67028404d802f003656caaddc14125cd56e61ab86f2ab6f09c47d352518abe19c49284f67ab6e3dac22e8f66ab6f117c23090acab6b0aac3ef55b387d211d2ad8d52d0a8956be050809b0c0a11e2ad6c803097156ae04d802b003602740a981c6ab5308b49a255a78a2211e2466c5071199569642c87a12691568e17d95a18f52218c967559f8136027cac08294ab3b15dcacdc81b0f4923061a8809b013a2302accc5c7122153a6a7486bea5134a249a2495790b21e849a248cd8142027429485009183143c0fb81c4914b051417d9593112b12b425d488b9116230444a8147114923060a0813f12ad222e44588c1028a2332acbc4bb2b2b0becac9c7a91009564604d802b003602740a981beab1f1bfc37a558d8b2219b2ac5c7cb0e3618e2ac4c34f0136006c04f802d2b0f08e414e484b90961f2aac2c7cb103615d2ac1c0ed01c20b82a38c48928e1560600d802d047126ce2fd85f91365158e35d8824802f158c00b557f8bf62142abec2e725a155ee28b84e4aaf300ec03f936d107155de07680e105b955d638d87caaae712b4a5cd4b90e2555c6a7084b8aadf1b4c1d7556d8cde1a5442c956b905a209432585769f17065c7c55569857e087c1285315a62a4c4c0ae55678572557aab2cba517220f5c5c042758cea1e84412827505fd558e11282270cd95586407881f0a89557e10b8250a87b0ef4a1e42d9822e0e8c16c555d8562075c3eb555b80ae044414080c4aab3078c19d818caaaf1a0436e5555822e554e0ee80fcaaa3045caa7c1df01f9553681e84212071552e24e840caa930adc16e5547856e09f4aa2c21904cd550e2fc94fe90ef21dc42b5541895a1392a9fc061283554f622f845d1e9954ee168925eaa7318eca9bc71b10bd4d2e9a584e4aa6b043c7a9546d8906106ca3683fcaa6700ec22f80a8aa6307340908174aa5f4db4053552d90462142a95c09f058203f2a94c6050bdd549e08e81211e79549609892f4aa470ef402d847107d554863868722a64f01a4993551f80c200daa8ec6fd0de1546e089808aaa33159c348866caa2f0b5c1a78609016e0a6aa8ac2a3041609ac12b5513892216041fd54eb892a53aaa88c33b2575543e14782e38222031216dc2e301ce0b6aa86d2c10f81542e1d581b50da954261b482ed067d541e28880bf039154165a995038b8e2d3aa80c7fb248a1b6aa7fc55f0aed53f640c882aa61f157c98754fb8a3653e636f94f78a8a53d6411888082af1c0c36a415182ae00740a854f38bf221a2a78c35b0d7e1ed419954ef84c23dc2a76c49f0c4553ae1e28408a9d31dbc0ce54e78c0e1b521f6c6750f950f961f2802107d953963e5871b0c7d538e02d846f077e0f9aa70c80310a1537e28b8544a9bb194c2ba54db8ffa20b42ba8651097153661ed846889d7148427554d786b60ccaa6ac093012e5292a69c5fb290d53463d792c12691533e130929ca99b52fc25d54cb83ee0eaaa64c3570681527e284949ea98b142ca6254c7903e150aa62c18509fd530e31586daa983145c27354bf9006218496754bd812a0264a4084ad29772044a5cc7ff097552de32a8334a96b19ec96754b385820e22a58c4a3295f17ec23354ad89720f3c23e54ab86961b52a54d353071d529e0fa81ef01f952961688278a94707043d854a1828e0672a4fc45309f952761ab838ea9371eac3b2549984c217baa4bc81509d152563b4876f10b6524e35f8643259d524643482e70f560cd2a47c261067d52363f68812a9170b9c19a54878132024ca435489a69e4b3aa43c4a308cd1bb63768340a90b0254049819aa9074dac408885b259d520625684e8a8ff01ac3ed932f26161f5c0068242a8fb026c08780fc8e3b144438e835101fa026c0e2547b8a12140aa3cc3bd084e101aa3bc05b018551d602e82388fab1cbc3ea5473821204040838fbaa8e30edc20e946f87f651b69d88080a8d701040838423010151a62b285eca8cf143c0e454659fd616247ed5463809e030aa30c1e102560632a2fc60908f5) (q (ReplayFast.packedGroup 6 0x2aec1168aa8ad07098414b56818cc2196c33392bf2cff0ae4128566380b60302b30c1fd252e07eab28c1152c315826047808d01d2577e01084069da717fc2ba4ecf8cfa157caef86949d8f1624b044eb58a2207224ecc7c908911dd639887750461084e2088ed3042659440388ecf082e106c8564213842627647698eb5082e106c20e8ec72cc6484a75acec7042627647698eb52cc159f60d180c29d6b01bc3558eb4acf71a4c26b5679895a12e2b3ac7fd103e152ab37c6db248e4b3ab0ac2092c2959663bd8240aa5b54b42a5433789f2063a142c3370509427625a866c842742741098169111958f63909319048d47961c9854b225f208c3e2509d80de3b4c7638f1d08263cba766c6630cd60c924ecc213111a01bc769807113b23b3420d963c93b3084c446816913b1421e0ea84c902bd3b4e109807100ea59bc84e8ed302d2006401391e10212421c390938d04724552843d66f1da6084c0388075213a05a408e90872cea59642a791e503aa44bab3bc3570635596603a966f2cb24782b3ac07523c659be763966ea797041c9e5566f9da601d4b388ed300ea598cb37567385a20e4ab38d6710842108c90f5671a40a1094904566fa40e108490d566d836e1b52843c2131da604dc843888cacd717e435f56698a1211e2b2cc4a5120d595e392807ca79307dc1944ed380de01d4792806f00ea3c2420884d70d56594476951d780964f22769c07500de3ad478b8f23083e3ca275ad46f1e42104c79949d99d8e01d403789d88427475c763807500de084c4eccf091e0e104c7864213a3ae01d403782132c7e3afa109c2132cb23b1c8eb841100e201bcb1f8ebd1d6a10542648ec913b2176a767c07100de3b3c2098ed2a8df1064a3749d980de1aac79089bb07b227628ebd1d70842595c03a963f20a9599e13880aaa3af595c7639659082201d4902842500ea475c9ff9208acaf106c20b82131d8e01c4b2b90acaccb1f8422456638d56598620884d68b1b18342c6565f869a063ab2ec7a905fd596e75d903b083640f2993c69525d60bea001c107054a1f7c9938721000601f2b2cd63f00ea596482b841b20bd59660378ec4acaf1324480564d883610749185647841e08f2b22c601045a0bfcacd857ca6430824120477985564c821f9c2a5041209c43bc80ab07e61cc499f8242ac731a1c35656378c2a1bca759cf2b08c23acab15c18505da0d02b0fc68f2c3d084eb1f8212ab4356849a455a58c920bea41dd21b084a4892109c21300ea415441d8ec788225942109c4110426105c20d802900320fa4827421380de3b1c20882130a921364762421380de569475b42118426084432b561d8b0e1a5432b8856ab4b153c762546f882a3c6a959c55f0ae916e63d082fe8b6b16e433085b4a193105c8ed4f85a192065c7c2512f8e8e0572843c07500e241f40b4900ca10719ec36d504b88a617b2793c609017e11f2777c8591dc71e8417c4ed5ab4a1a6a4eaceb71d4e065c76a49c181e2038c10196448d3f59547844549911a59342a486ab0d3e03c407180250032080c0a996448e331c649a445498a9222344e08ee302d2593403a806f09a610fc1e7890711f612ac96f84bc93833b8c446854902d2270403a806f134a275421f89bb079e151496b84be8e170054002946e8a9315247718109138203c434f80e3040603d403a807300e2420c842907d20e614f424185850e16091c15982b1210e1bbc83c4ee381e21a7c071820301ea01bc77796470a7a01bc77880751dd201cc771858500e2412c48949c181e21a7c2a480f500ea01cc0388f272c8e14f44e0904b8b6e16e433486ef0649270607880e3040601d4480891307ea270403a806f1de2106477449c1884a44ba4afc687256523ae1a6962a8d3f1a7c446483b80ea20ec20d8421209520ee03a806f1d7e104c75e469f804a00640a980712c9a489c355869f00e60c84334831b06d25874381867701ea03c407184d30a7a17444af89c103fa58e4012801902a627041cd80f501e6188c071802911d617dc36a883b0a1611642f649c180e2590cb1b495f804a00640a989c112be051482048eb91d6254c4b486730d6e56c2475c8eb0cea1aecad85655883610848eb56538faa02a2b28c02900320fa2adfc5f92b61489e34583272b7d3c9e03a806f2ca2489c2128f26aca3106c20c8f38ac9f106c8f2564da5c6593c07880e3040601d403890812c9a44b2b27c54925c603c407182032c9e03c4071820300de3bb2b27c075083644b2b26c07500de240447b84c5088210f42e885bd079e243448985f90abe15d441995ad11f5592eaa1959b05f1591e07a80f12c8d59260378f34ac8f1a1c29e564580e2590c0378ee4ac87401cb20c16920ed1d36121874d02c558fe012801902a558f60b4909eac770c9c101563981e2038c101835103f958de0378f10ac6b3c448518169208158ce8f2858923fd58c643c87a2ac5f183436d487990f22202b16c7c71105541e1a99506ac57142c0c281c28a932234480890711f6152440f87fd2c362392b14c0f301c60b82b13c3490759589628586d4ac470514b0d9621ab264d22b0fc07300e20dfc1768324ac3b01cc03883750635586e0a292e6ab0f1b34ac356198872023a393c7270fb2106c1fc800700fd585e2f485eb0b615856152823cac271c2c121561185da) (ReplayFast.packedGroup 6 0x44c047555d80d65572a36c10928d94e46156939090d7042443555558c0e5a0aa27c117289d550e0229666a8df1074a3754d58a1a56caa51c1d12be9525628495c8a8170414a05548785765552275c4af09d54fc608793f0a8730414a1c4255855a0952157c48910c90926157824890ab00ec42a47f18a161fc29c5c4812d1d4b2e0f29688866f079419b4f278a223c9a955c2bd24cd493e28695aea1b704acafe4e3f8b7e550a41cc101107137fe1a492aa8d6b1c0435a4dfb8dfe5a9a6dcc1e52bf1270e2ca9680850b0b0414249a78df658e24d1c1e50ab5250e37d92ca92770afc92748ad8b12584a43ac65109d11fc60c285008fd7025404b948a8f4b127c3c6c2c301f9139e24d947888cf128c2a1433591ce5aac2fb80990126025c30384670d720cd449c89e7137e08b41ed827b0fd611a219ac8e7066a119c4a186bb0d6e181c3c696ab08b61b4436180990126025c27c84e71c7e36e43d280c7292a043c088833b07591fae3cb87f089cf5aac2fb8185134e5254a43893a88cf239c19a85130cea17dc04a809908ce494c273446791ce19d42fb88750c0e239c19a878d0a265aac33a86cf0d8617dc04c8093290e11a4233893b09421e940fb855d115a268c4e28933137e2724b5885290b8e4bf44e747a58bee1b0c36788e72d560cd43c68093013211a4a43893b08ce1284303845b02a21e942ae81f9018e270c50f83db119604fc45147a5915a268c46589c51266228c4e4822d027e1e923c6d6ab0cea17dc04c80930fd6181c3c686bf0f961e5c3f694d508d2436cb5e478d8bee5aac3f5878d0c0e37fc49d809901261adc35c938b08d237ec50083db139d37ee2948dfb2d594e2e3f887ed0f2e5b24a6a96b89bff521c3f8876f0f2e5214a6a88ba8f1b181c3f596ab0cea17dc04c80930f1a5354b5e8dff0f961fb423490db87b624ca6ffc5f70d721aec4a18939030a5afa3c6c5132d5619d42fb80950132024c3c687950f2e070496287ef0d7e5b1c273948708d21adc49d8943134e279c6fdc3db137d269e29481851315250e04a8099012e37fc2f18dfa8fd7144cb5586750bee025404c860727161e343ca81c1258a1fbc2739487132a24ec294899f0d6e1f2a19ac8e7134e1fac4a185f7012a025c86d896f0c0e0b9c9c594a30669436ea4a860721b552563f887ed0f2e5b1286dd6ab0d9e1b0c2fb80990126521c234893b0aaa22b44bb89332d8e0704a6a47ebad5619d436786c30bee025404c809321b61fac23484670942155445689a311962724a4a819a8fd7181c33a86c30bee026404b87eb0fe21fb442d879727161f2cb6494d52d6e1bc42ef85e11c7d4e2e0498097125a46aea5f899aa1b7181cb5586c30bee024c04b893b0946521c3f587f10fda216c3cb96c923565b0c37849438da21b3c4a1818509fe140433585e30689250eb5586750bee026404996cb1276181c86d90f70f965abc33a85f712861f2a87bc6b70d7227ba4a1c93b0d9e1b0c2aa96ab094217dc04c809303821fb423489a3115a19d44a186b70e26216c87b48ad87b622b287bc9c52bae272286dc6cf0d86025404c8093012e156486d85df0bc23eb40d190d6a1b71b3c361938b0ab207d430386d10126025c37886f70cca0e0416f90db068a5b347da862f1f49436e04a80990676178c87b862f21b54e2e36191ab27155b3636786c303461562b65d6ab0d8617dc25194870fd61fc43f6885b0f2e181cb6596cd0de246ae2f08099012e177c8d556cd8bee024c04b86072d875adc13c827b05a208b44cd49a791ce5aac2fb89a71276521c3f887ed0f2e5b0ab65c5f72d9319d43e586b712855b1630396c4ad8f19d435d87caad8b19d42fb87cb0d765afab61c6750da21b0c2fb87cb0d6e1aec30396bf12860dbc37b86f50bc25b06332833e9287024c04b8943297e2802b5fc093012e260ca5f892aad770b341d649a791ce1b3c36189a70aa952fe116827a9387026404980971e8a178c7a849a7ad5617dc4e196bb115b026404988ad134e12841ea84670fd61ffc95889da915b133c4fd88ad13b619fca5f961aad7b181c49f56bbad5619d42fb809901260f6c23487eb0fda1ffc25c864d0f95270e36786c30bee025404980970c0e24cc4e2822d04f61e543b6855903ee066c465493bad5617dc04c8093012e181c49d89f1045a09ec3ca87ef08d20f6c4e156b98a5224e2b5bc6790d1a1a1c48a89410b861a52b5ac85b0d295ace0fb95cead5b5ab44f849a3899e269c1ed89a2ad6302640498097249609e431787cb2d5f1fb423356abad5618144d856ad8a52279ab55d6ad0c0e5aaab56c5f7012e024c116827b0f224b043cb867505f2193c35f56ab8c0a24bab54c36f0de55a9e1ba95faad4b00c400e8238ad4717e42ba56a18cd216dab4fc1072c255a763358320ac271c2cb0950cf8dfa1bd27c5cf8b219d5a562e496948b9b17242e285cd1b154a7e20d9670907720ec94f569b822a0b82b4cc83b1e6d59366278cf9028e2bf241dd64d10755a5e5c496958b9a2f32b49c3db07b22dfa68fc5bf0b92171c68f4d1b9a3a170c68d407d807601f2afcc1332bf15a4610482b10481518e0869462a5fb19ec97e86daad1f0ecc22e8446aa5f1664b03407d820254bc03e568d826613ec97a568b82265862b44c49709f214eab43c6050ad611442f65685954e)))) (q (q (ReplayFast.packedGroup 6 0x5bec2be5807838651440e25689828a5a22bd1c34d2f45491e96792470db9601638d87c2a90719fca4158038c16144cb6058018d1a1bcabffc60b06ae250aafcc66f2bf15ff61688b72a98f531c271484b85a2212abfdd2c509c933a62528ce8aff3146cb1757f786ae5c2abfac2d118155fce02d81c6afe30f54ab857ef860e0cfabe7d7cf0a055fb6168863aafd700c401a84b4ab2b0514aca57e9966a0b445ba57e781d214f2370c82510f61b82bf2c85f1062163abf1c14511295f8628986f4afbf144cbd952b7a56e4b3a929d2532a815226a4987a905f2193c3249488aaf712b4abd57dd895655c2bedc2131139008e04e80232f915f66179833ea7970ac40b493caafaf059c18d57d58946129462357d3a6d61454a6357d1892e1264b6057cf892e14f2639cc73190a145463d4c738a36145c63957cd869a5eec1a097cb83ba070a9a7c66f269d5f261a08343013e0bcabe3c09d013e0d0abe2c49f24f10bce17982f5006d5f0e10181c4af834e841d652d18cea4b42bdfc36f07555ef6252923eaf77070c0e3810f0405524e4319492af730b0c37957b7867e5ed62f3866caf671bfc1b786f4af6319ecad157af8a3621e484157ad83e60eb2bd5c60d10895dce1b482ed2ee55ea6a9c934caf4f18342e18638af4b127420356dd82de13a23c8d6dd0f215e8e0c297a185da0dfc1a0523ba476094cbcfc2ed06fe0cfabcec5c72f3708b4bbdd77b2ad95d5e35c9756af332094bcbc7bf07255e56305863aaf27146c2a2579184e20bfab9ec6fb2e515b0637d973c8def0d2437b86ff2d813b8e9a6924d10b2194c771578f902a5e362ff8850af1719d43b4876f25821afcbc4c64f05f55c4628b9710af0f08b459a42fda5820bf2bc2c6910ad219b2bc1c22d1675359629085171ac95e063379488aeff08b459946978cde1a5abbec669067d5dee3248eeeab3b567417f577985da0dec19f52eda5da53260b794c8aeef19dc17697758d1619b2bb9c16706495dc633a8824aedf08b45d2576da56e4d32bb5c2ed068d5da616683929a8b12bc6a255ad8c022092419d5ad10655d9e369850f031e0d12bb2c4ad0956357abb1c22d16514bc628892f0a58f0f6c96357618ce62092b8cd7190d295d7e0a284baaebb0514b4c57538f525d4abadc5ff07b655c2bacc3d909715d5e2569570aeab0f6ca6d4d618a423582ba9c64905f15d460a296f28183043c0604a5582822952ba7c6590cb616c2b60c36f2d815cb6b968832ae9b146c36d56ed89565bb240cc81910ad4d0e2af867d26854ba61ab92e8ab37566c17f574b85da5d263488320ae8f13ec336574581ee07eaab8c6732ae15cfe339973f10a15d0e0a28a14ae83543417f573f9006586aacad5952c355cf634386f0ab8f11a4ae3857a879b0f2c1e6565dacba1afab9dc22d05fd5ce632e86d4ae6f0d24176836906815cd625484baae67051cb795731859a0a5aaecc5c12bb15bceae896f287231dbc3e3834b253a0cfc0b7835703360e4405182cd05355cbe1ed814710a25cac17d88030caa12f2b96c803097d5cae3d387a910061afc32684bcae530dfc34786f4abfb57f425e57278cea522296dc51b25b55c96a7084beae47146cad85721887601542205341a682220aa14c18f28515b06b6086f4ae3f0bb41be833eae3b19ec3408d8aae374a2c2bb52cda59a4b9ab8cc859101e48f2b8bc6890b755a66b4c92ceae2b1b6c3138542ae271adca9654dd827e5372b88c51b1ab55c3e1a7815687e7040c1f9570d894a152ab85c6fb2ccd5c26160970783c60e22897d12f0725531e40794c6a91705bca4556eb8bf25baab82c0330042054aa56d4ad0d355c0e01892f4ae0319dc38086d4a6e74dcc96756ff828a1a62a56c51110b21ff4a5652d3a5a60cbaabec6bb0cea55f2b7ec4bd2df7200c41952eba6924bac9a656f98d1a16eab7bc31f2deb0784095818eade74b3cb78c8590f421ff4b1c56ef8caa12eab76d59309753bbe777869a8def0dbc37b56eb8b8e4d3ab74c8590d355696412871310b24b04ad28694adcf157c2df85f92b095b96b4184baadc7538425e562f8d0258bab70c6890b615b7e822862f20795b7696082feadb718d431490649a7b145c28d8d3c944b051c0a28a24ad3316e442c483b90765a62963c4ad29024b1c25c4d638a42358a509c147028a284ab6cd271087d5afe25596beadaf4b1440e56d5804208e2b69c6590da95b460ec83aca99b12aca6656cf85ae0a7a37bc6ff0ded055e33b8156ad9b03dc10152b5a56a1a6ab65d48b25a64d1243bc877259d53e628d835b29f15b260a392e6ad8b16ec2d985d1080d59d60a3967525cd5b0e2678554ad7f051ca66c67f29995af6030847cad730f8c23e55e3abc64b9a6f2c65305f537566f28dd50db237aab5bc66f0ce631baaabc60d2aad5ac60ec80fcad5f161497e56ad8b86183497e56ab8d6e209442c934c929b084c4a656a7856e0b82b47c8590d295a2625f9683ab260bfa4d0c21313411bde2f486f6ad0316ec2ea56678d0e1bd2100c1d90401592e42086dcac7312ecafec65505f5524635d9490a9d319cc0a394e8abf31adc33d9488a69f4d3c34d55f58a364bf2aebc67f291157262df964aa7cf04249f355098a1e5422ad9c06107d51e160e787849d9f170476755878d92561a2c6c6810b191c9e0848726ab5f) (ReplayFast.packedGroup 6 0x24044c084c3120e146c36d88e50cde19e492188590f421ff446d89890d760b9c9a28853139a4ac42b789fe91b71b6c483924310b21ff428d89d10a26239433194c511b663ac97389ccb1d7051c4e6498191ca241c36d868f1302146cc7498e7a48621643fe961b1399260636d88e50d1e27844e88513120e19e433192cf10b21e84c7498e7298a26049a481451375639e07880e300e2009400c98e7119d639625584caad5f1624b5746db920e1b6c4b289590a921a1c28d89688db71a3c36d4a03920e639407a80f10a7a271c01280191162054c26a814520cd1b6e483868b140e639407a80f10a7a271c4ee807500e663ac8cb92230db621ec3fe961b11611b6e33c86db0b121a4450158eb8d1613524f6c4172425274648389ed0a36145c4e858e9916a146c45358e7829a07f409f8ff6b1cb281c28d89dca5174a2c7695537aa6e1a52778c1691de1638e03980710cd219841905521aa420202a47c34b291d6386a4c82612ef952663039498b1bf0f3c21f58dd8b5a61e2b61c50d2d851c9e2418726a723073c9c8550d8dfe5432a2fc0bf28bd611e2869846b0bb142cc2e56b38e0a5acaaaac34b2aa9550e0819542a92b1814a4a53f187324fc2b33c6fb2ccd61a62859868997b1adc65e55bf8246510a1f9c06d07e5542e33895be88ef0d44a85447588ee1b3c23a57978842010403f579180a64b7213ad7910d7a09cc13a9796af23209438987bf25825e441c955ad8ce256b2b92c6732e4955ae338956ab1b70b5c16a80fcaf7f1bf428397beb1b317dc38958d780be4abc0a756678d0e1bc41649666b1ab4abcc4558d380a2022ac68c68d0c421bcac67c147269163362978558a5df4bbc961d2c32691568e173813f2b45632e1d498c9857a55421bcc37906ee03f29a3c6fd06ee1bcc15e9346af7f14a42ac550d86925efa850d50d313140fe81f8f0f02d24282b67c0b32d9d631e02a808cb18b17bc49d85baad57027404d96aab18702740508502b0eb027404d80e101d661d2c60c6630cca04d2c5fc0b508f162f63af874b2be5008e1a6809d013e03ac07694310045043608680c4b1771d7439145ab8b5619b2c5cc35103ee519ac5bc1eb071162d634885b6b16752cc0ee81e3038962c607396ccb15f076497a58ad839207140929358b15700dc0c097c8b153146c96a5643ac863b92c53c1e5037d62965a38b4307aa2d1265ec6b90d7632f2be1c1dd3122080aadbc09d013e0d128cec6c7039145168ce95b722895c0eb818266ad57038407597c2a3430284b55514783d60d027ded14723423ef4137914ea28f451c13582711f5d451e7c9826d228d628e1ad8330b0d3060cc3458a18a7a1402c4fc2b7057a17baa05c047281562760f192f4ad570efc01b53858cde5aaa776d011210205a477643cb879611626bad385064135966b28d5f0a3635d2b5bc6752d6d626e1628250b1330d6c1c7504982fe13fa54aca952091625e348988f0cd962561909893825e19b2c48c0e701ca0e22c47c2ef311d61b603980f330d9623e1788036b11b084c47b5879858e0942923c67b248d59be33d966e800701ac0014d3fb0f25eea69ecd3d1a7d21061ad87a310820cca4fbc1e7071127b64fb89ed0a2a2782b25c51325f9524605f95a6a14f19ac18e4f1586b6592c1994d478cea524254aca95214d34fe69f85211a8d2a560b48f148f231e4454a8521151d2a6654c8a938a2a2a4ac45c05f02a56226345987cb10f143cb805885824e04a433658838bf65cfac40c14525b561fe07480f9040561f6178831cb0f707741c4587983be070aa2fc51128bd61de28584fcb0eb080c0df49819302146c4bd587392ae4d32c38c6ab23b51e161078784b0df0d6caab4e4f9c9e5392c36c07101e20e2418d586b81660712a84d4a701fa02cca8454af894252bac34c4b309fd619e1ad8b3e99db12942518ceca84f0984542436b86d6509ac32c6070a1e4a5ac31c35301660b5c14d4029803200a4037807507d610f2c30c2bd0de55676116959cb0bf126c220572188825c849384ee3845a3b8ac2ec1850a05616e138807cb0b346dc8f7862f23f5308e611822d192151060b49440b0af15542ae852d294d314e2e48c52b0ab19fc34b5853895a12ac66a584587b66112c28c22d165d613eb1686dcb09b1f843fa584b8d121c0426798498ba21ab29a5c6830a4212bc9a586dab08f1c04267855c87070d341c1817d068161161ec8cf29a8b12b46a257b987025ee419f583fb07e490ac21c66f2bad61060c28340a5db12b429092ecb06b19c43009834a5db216442b880f248a4bb4272583f90c2208c2a248778cf621dac1ec6912ee560ee0c29736b0734d6c25358378ce2522441297570ae25ba2c1ac22d291160ce289860b0df160c633896eaab27564c25e57fbaff61e7ac17d7ad01f960b61f785b0b0571a0c257852126961e8ac14c6fb2cce603c29b582781763ad2c12c8291c7d608e1168b3cb04305bc0e1581f894654b2b77c1450e264b443ff96eeb03b0514b2e581b904a60663df9672951b4dac28a95608f23145c28d8a8c84f708b43c8827a909f213c31f58178eb2209a424c8490c7d5e564128357108e5e544a1581582260722c09c2c3128560461c7950daa1a0beac07c6fb1286127cb33540d803e5032c06c4970a6d602e625822d17f960261e3840e8afb)) (q (ReplayFast.packedGroup 6 0x644e27c9278b22304240838e50b21f4e942d94161823a0582122c2090489643624b849f0bd95016030940507d15e1ebc38bc2b2170a3411a59098ca60be2bb7d76f165d641e33b85dab05f636cc1759058bf25deabcdc6012f35640e73d8061273d640610498ff854a090ac7ec7d30f9911be23783eab1f7157cac258f9822e0a7ac7bc1092f2d63d610c88b4b1e701549cf4ae19622051457058f18b7e355ac61c11103912a66365865d01de630c29b47918f222a6454f58ef8d220c92c76c60731d715942f758cbab1e5a7c6fd580f86de603cb85894306921bfcc6558e9867a268cbdb58cbb1965432c73c5650c2a17bac6fc38702cd079e18e832103ce62540b358c986de0ea2adcc38d0c1656e2c38d871241d5a3ea6d968eb17719b418985bab07f097494e57f78c2a16c2ad4d2c12b515f8630a8dfaae8f1ae438956ed822607f2b4fc49f319159b630a96c08fe3114c3f85649893e125ca34514783ca451a768c06700d201b4768563b8d9e1b440e24027806a00b4013801f069a5f62b0fc21728e93b8e33d86011dc5420e28b9082821b141c287818e809f013c086561dae8e0d12a9bc60704c20d0c19f866902620cdc2f94561aa6e3e021e9c271002a001c3bd872f0ee6550c11885f90ac20f4cac248458b7e18343408844a14f198c85348ad892222b2aebc3a3276d55b60808080a18f1bfc1bc86f49f07431c0cb8f82aac700840455537832e430aa62d3f9179a16fc5e854c3979a5e0c5a9547faa6e18fa9fcc5c70b862f2a3bac04504e21dd4aa1535784a20c3c95f53378076029a995d28728e94c360908176a4470d440e25197aac6099a89cc1e30676515a896c4dd217d441e831841b20b142fe24b95fea103558c95d507da6560b4a83ac6930bb541ce1db848907f541c601d807e97ff17f42fc8bfe9ebb07940c64f35812e02547b84799812e0a8c13587988fa31f4439b4ee980a608e2765c3530c0e621a6f9c11303b6080a6f7c7010ab9300ebdd81db0385281e02881529407044c10149ff892a0f1420749e1a8fe0fec00780150479274615e939d24c127362498612931f114ca3d49898a0e14a427f498580c208ea4c0c68b0d5d25ee2fc8c0292eb171c4b6c5f912d319c4ab686450c865c6a4a9c49708b1055e302815692931a442b285b290ff20c443f494588ae13f2490d557266e38fa483c10b090a1e6245ac0612341228640f887b2986150a44bc701099e1ab2449c8252b621efc28997f7071d221e152969e8f7b0d341a0865f0e7b181492b471183fa07ec28694488db707640c64657837259b228ec1dd261906a60d4818e8a33019c39e44c7813e026c14a88e289871684a1e44c182ee62ec03f43f7822615721dcc565081d0d6624483b707f1089e13382270bd90bde0958336842307549fc41438db61efa032c065120104e6b76934881eb0d5cbf040f3820e0202032c0650a2603d42a4890701e660fc4b240f3ac3e03cc09c8985248621643fe961b12e904e6b0f80f32c46271c455814511f503ce44988b11142225a032c0f52b1e241c26180f5116a223449080e301e2080c1ac80652c3e25b4b11898e80cb22d407180f10406223403a806f004a00644bd88b501c603c4101807500e241f426084c700de3b2c6f98907098603d4446892106b225a433a821300ca14641c787c10f7a1d54108816b028604e407980810e424c64120824501aa0fdca9040f38cea01c46f9821100de3b2c03a907d01e6019406780cb020e040412090751eba1dec9ab870d20e20ee417b86568a3303d41ab970b09a90d6628c851d042601d4039807100de221c4a4961f128a1aec4b489811bde41dc83e8ecb12a6131c260838f07260d5c1ac8711020e5c2c192961312ca0b94b0e498180ea01bc012801912f71324774816902a640324b4c07500e601c483984c9220d254e4a6807500de1efc3e087fd10b6490c4b286ab12a6637c9584921ab1e03c4071807100de009400c820302a63bb2467c07500e24204264912c915719fcad048a18d7619d492188590f421ff49a288a12bae4ac42b988aa916b03d426180f101c622d48fb913904060e941cc86f4916b152426a42938f9e0f7a0afc565293103d607a815f0d2613520afc901120e057c4b289690a3615220afca03120e152428d892081eb03d4078853d120e58fc0af807100de40fcc7491f682bf58fc07a80f10a7a241c03a807300e222d435b897b0cde19eca5a8857248a057c28d86df2c92488c8cb90bf20ce0ac426296af023a074c0b4815d04220a4a0afc97b116a52d442c87fd0cf658fc07a80f10a7a038c038806f12b2057c4e889bb114e3bb40a281fd2b4212ec0ca84a9119d057e109807500e601c40379223232e42fc79a90672cde21dcb57849107fa04740e981690fb24a4c0af497b916a58fc07a80f10a7a01c4037897b13ba229c77680f101c658ea4bdc90700e2146c2a49649217e419c0b488b0916b58fc4b489e101e2038c038806f116a3bb4101832731ce281a46dd62d31311bb63328663030a53141a686ec919f233ca62897a915f0d341a046db8f5a0cc2261c0f501e21a3c29e84c3120e1b6c46d86910d2601d4039807100de009400c815309aa465c85f8f352446419c0b496af115d236ec1f89e08def05c49b544c38d1e130a2b7c6f709f90cc617383308987) (q (ReplayFast.packedGroup 6 0x3d2c08484c910b965bea3c8f4cb2db27fc7a8596b820e658679f92651d4964d60ee8f3e8443647411055d7b26a3d6aa93c5a104a1088611099611eb5088679d80f7044263747a799591d4a3cfc7a481d903be077479e95271eae3d2ccb582108443085c10f8f450442039479f81d903ba3cf41a38f4b1e920cb4aeb8f451e823d1c14a826b164d65ae3a4875126661f74cb58207042e087c7a08f4504aa09a413582d91e8d65ae12898dd0afe166c7a78f59091e1074cb1596981f20394cb3c42f2bbe022acb2c1df1e7d658679f99611e91658e26483fca7234e447a2596181ee499c1ffd92f1e8d003e0078f4507fe15fcab4427d84fa0b72cafc1090a3165762d6939eb2b762847a55959a4ca3cfacabc41b324d655608b93c0876712041d98448b2a717a47a259358c563d4a932d9351eb249947a9401183a601a43a687d7267a4cfc00882428e9b002c006874c862f0c5c79d5893825a624a18bc3171e9565463158f58a6234c44040594fa81e3d6aca6cf5113fe3d3aca5c3091e9165262bf8622b28f01bc08a80fcb28b025c15687d6aa5f120c2408485090e3d3c7a88f571eb654bc4ff551f8786547aca1c6371eb165060958166b27f3cecc9ed0db1e7964b62098f4d00aa104404653dd84120a9424c8f511e7e120cc9193dd076e64b41fd85851eb10d66c918f47021600fc040872126320d647a19605854a4c821acd9231e8e042c01f80810e421f4c23f993b1eb6127c24c8f571ea202641ac84c91e76436c18b8f3d1e96073cb02593b8c5e3d1ac9cc1132a6a3a94c91803f324d64de1cb8f48a7bb4f743ed5935ad163d52c99c3a31e9164c63178f5ab25f18bc7a9592d86b264b479d808783b6021ac96c4c91eaa3d5c21c854f09a54996932992b8c6e3d1ac93c109010149967a49927057a044c93259278c563d6ac91c41b08263a947aa80891e9964761868f48b1430c1c7a457f780d61d0c11e87e5002a112ab23c0972c8d5d8e08582b32ceb106c45655f389063d4aac6cf530afe0a94a2587390906121c2428f4f1eb63d5ca978f3ea8970004006944aaa5f01d42cc8f59029a5a7c7a386371ea50cc6a688330a71357cc9c495308b2f165cac64f63885254ba7afc353016607226d9cdb31e3a106c9074db38826105c79745618ac2401a56fcbab06b62d72563ce1d1c3211946d94ac186962b7a545ca8b04de09ac7b14a8b9ebe09b48454a45944a2a2a521c47d00c614440a84a0f941e290c56381451581290e09f814117bd283e5228a0f028e290a824c50b209159c62888472aa7b54f4827505bace2416c2308f52ace3119422e8f50ac0b0a9c28c55138762544a6d3cda308de369aaccc49d31ba16b401a840eaaf313547325567820255e2237c05b077e11baa70c67706523742a5dca291466051c506539f893a103a9bcd5692ace0a726d0c6770652368294ec05b273d44be1df83e8961f004c1fc4adfa53a078c19f4a2194422c3c0a28ade94ab07942778190944b289452a8ae2926b12b4a5d84e28a7714ec49a80fca06f04c40c64f8b96825d8c5bb4f218bfe2092502d12f0a8927f620d84131e4127d620f921a93d70454047498587d200d44c249cb803e00d41f449b780be4de20a6d599029924f6251854a926f028404f809d06860d1c369866b0a05247e0a392d0877321443b6819882ab3e2c808414d829a05544fe85bf140a185481b414d923e05540a680ef01d614f4077802f077227d4505893713d6145c4fe89cb014200bc00d809f286a26dc1f584a307b6484249bc0a1013e027449a85050d9e199c2f9493581de03ac050809d314105560a680ef005e055420749298d8a1b1cb5548bd884a108c82741558b7a489c0aa48b9a5ce19cca70423b896a5dda0aad03702aa053448f80ef01d60384050809b0056006c04e85bd047651e4101815308ea06fca9d8929127a24dc49a8b2d117a128cb3a4155923e03ac07082030136027400d802b02a606fc13480ed01c2055211dc68901de03b4050809f134e1ab4361942482ab0b7c134802b003600b40aa888b0476648c45c95b784de09b480b491f829a03bc017891f080e612c207559f869256daa9dc6072845496e304925aa1434b2427450378142027cb024f858cca19a42d849258bfa54ea482c169206d23fe17390a091df16f420e9670829b053448f48e385c2567a45cc09f20050536c9380eb01c2026c015801b0b7a23d447f8905060223a444786752fee3e14477834d323a3bcc45c814d03f62494471813f0d6e09d479f4f85b24e23fc07680eb06563e12bfbc0ed01d656dc7c2c3890b7a2444bfb85bf122d241634580ed01d6257c35783890d8e3e1247fc09d013e5dac47788e9111e2414b1188feb25350942f859278b7a489ac92c4af09c93e1617695b69de7027c04e82ed25393ab67c2900c9d533bccc928ea904d63ab2c92c26d04de3bd2b50c6652d41648e04d809f1e8a3d041358f46b24314f42838502b23f038400d9270b23b027c04e837f2ed5646e04f809d1df70d241a14ef39d563bcc1388efaafef1a342b297f69ebb00cc258947b1eba13f2c8cc34b05020aec1a281e301f960be1a9982eaf9300dc0c597c881870a7408880c2b09f0d6cc279898b22f36b4c8b8e94a7ef12649fb5915b22a31bac81c41b0842640c742591788363a12c8ac3db18c1) (ReplayFast.packedGroup 6 0x754264806901ba16bc99e9945001d1d364e68f4f10ba3d6c2c4848d1e76075426480dd023616bc3a6933ca72300447a58f49072e4d7242ec48d1e7607544e68f4f0992037408d85af267a1df604b80991e8a17a47a843f9939a3d3caf9809527223d0c2468f3b039a0fe47a3996b0efa15fc06e886e87f350ac7ad80250056088415e85af27de50ac7ad848d1e76073404a89cd1e9e01a406e847f0932127c3a18f511eae3d4c3ee83b70992528c1fc477d939a3d3caf98f470efa3d2ccb5942b1eb6123479d81cd012a27347a780dd02364cf42648785a81e3d5a3bed96b28563d6c9c88f43091a3cec0e68095139a3d3c03480dd04424f6439d885d0efa1f842648f451eae3d543c285e91ea20edc22584dd0a6e153c79f542b939a3d3c24893911e8616242468f3b039a025406e85af10dd4e460189391285665acb3f8f46a8574f64a1582bf058a3d143be8f4aa8574e44cae53d9939a57cc7a75391b14216bc9c88f590b3627347a78f5b092212340b798c11e76073404a80dd02364cf42648f571eaa4f647a382f1063e1aac26b843332d14f669c88f590b364f36c978f5a8efb27347a7848d1e7602540e6811b01ba4cf47aa84c91eae01a43a0877d0e761d74a1593d9032a0e2c9e68f3ea7233d2c4e68f4f2be612344e6816f0b7a653c2d785a50afe3cec0e680951e9e01a406e811b00660074012802b044236c43a0874301be1df43ee929304223d5c24f8f5308320fec1db8f5127221b5ccbd853eb29f63047c285b10cce04d2ca6c0e9080d652e317994ea7ff0cec7a249cd8066273424e8f531eb63d549ff840b085a65429ffc9cd1ea63d5424e8f5b080a3d2431593fe939b00cc4e684068987130c7ac592db23a0202c90c0f3323b001412049cd9eaa10b479f8f531eb254bc4e6992aafef512c43749cd891a3cec03480dd00665fdc15c82bb056e3d0c7a58f4503a6025c4e685af0fad5fde012802b04424fbe07e8ec7822e3cfa4e6d33f27de1de2246c48d139a3d6c1638f431d8e5ed616193ab1e893b1e24689cd1eb60b1c7a1812b1e7a0b247a582c31e8a0cb410780dd2f692736246992f1e8e0adc15c8f451e8627343bd8ec70afe1de2763c9cd0ef61234c978f4705723d0c15b8f45041e5fdc7638f4eafef123407d8033081d27360958f3d091a64bc7a382bb1e960adc7a2832d05723d0c10780dd13992196bb18f5290873d442bf89fe891b1234ca58f4a8f0b11fc24e849f09323d3c7ab88431ea11236c8e8f4300d604ac79e809501ba073c24685af0f0a11fc24e849f09321d0c7a78f571ea21f94421c4e110c91e1624685af02563cf40e7991d1e860254097812d01ba08846d887850afe16a47a799211e8a210c2f48f571ea2123c27097f6b2430374107832d0ef25ed63bd89cda6660962421c5e70bd21854336992132591e1624685af02563cf4c8e8f43025e04b401988430f0a5ed47a84785806612344e6939f1e9e16bc0958f3d012a03740e7991d1e8601ac096812f10861d0c3f283b700d608846d8844b09ba64b433685e70f0964b6374853e939b12342d7812b1e7a025406e81cf323a3d0c0358033025a04bc42187430fca3d5cc968f5109c2112c1db89ccb25b3cf4bdac06b0bd21e163c28f449087210c7ab848f139b4e7c7a748439b624e7c7a7884309123d42421c6230bca1ba4336448d891a16bea758f52891b3d6c2d7812b1e7a025406e81cf323a3d0c035848d0e861f943a0884300665ed47ab89cd0b12160c7a78f5913fe102c7a884291ea613849c58f4c939b1b6406e89ccaf6b123401994191e9e64747a1858902563cf404a80dd039e21ba246c491091a65322d7c691025e04b46d885650cd914762d385af0cd90376bda8f5b325a3d3c28e80dd023608846d882f1330215fc2cd86150c2e16ac7ac812f09663cec29f8f5704221d443ee996308323d4acc0c51d054265760188250af6b0ad4bda8f4ab25b1474cad851d00660ad4cae8f5aaf6b628428e54a3883664b475245ab8b4a16aa28ecf43054a3d1c015851d05623d2c01294871e7d14767a182a51e8e0ac47a582a12f6a528c28e8f3ea9470acc7ad84991ea212747a783b7093e3d5c1558f4505623d2c06e811b06560cec79e84e129461d8c3f2844aaf6b0acc30d8f5a8dd71bacbda597f8de219842f6597d83ae0c247a5593f83aa0744c9f597b8966625acbcc035273e102ccbc8f5a862f07540eb8316b2f36544cbbc42d1ea965d615e80fd05c2127cac75971890e0ad43eb596f9e9664f60e98f3b039e64f2cb6c22102cd65a679f822124ca045c21e854f3266080acb2c59913fd64d62bf99351e860ae417085d5064e3d22c9ac5891eb61ce67a492ab1e7d10269858778844310241108f5332e23d3c07c842132de3d52110cf5304421214cb28f5688133a94cb88f4f32d23d52110cf3f1ea653ac20482211e86072c93281d903ba3a9479e8f4b012a0ac439c54eb82126582204c57f32e23d3c2048ea529d610bc7aa54ebb2e23d3c07c840c881315fccb88f4f039603e4c9a996d081253ac1de8f511e9a02640208518b26b08847a182b1326a3d2acb6c57f1eaa65c47a781cb084e3d340208519013265b2cb8d9711e76076c79f53918bd24e429ffd3ff1eb165ce2099420b2e33cfc7a9848304423d0c93281d903be07747528f3d1eae))))) (q (q (q (ReplayFast.packedGroup 6 0x3f41618f5b07fe15fca25841125090ffe0b98f4f01323d4424a82491e8650f448a85831eb10d660b98f4f06b2101c7a981731e9e08f424e993087fb3d4c06d81731e9e08f41248f43054a6564752996b00ce025cb2387d70afe1c9412c8f4d077a0d64b03993086b36564752823d04923d0c20883fe84b30104210992681b73d5406d8f57090a3d4a06dc1731e9e139c7a68f5332b23a9406d81731e9e08f41248f43090210847a883fd13fd0046007822102b600420b9cf5307de08f41248f43054a6564752996b04425d8c1ac841b09063d6cb09857f02e63d1404f82c301fa01c479d8259110a0dde03387d70a324cfcc8e425983a611fc7a5417384923d0ccac8ea5047a0a94241996b0836584c2bf97631eb60fbc1ac820f06ee3d2c164840908fe3ceca1d809d01423cf47a883b707fe1e1c3f1825902e6112a23fc1d50f0910261248f43041e025c24199591d4a08f4152996b00ce1dfa1bbc2491e86083c04b848332b23a9411e82a532d6019cc9e877e849308f412482c727990c5e99785ae84933d4c11e82cd049264ac7ac4249847a092413ec59b326109261248f4f047a0b34110993b04a20c5caf042498b42123211ecf470e723d641248f53047a3d0c15c85a1081108f67a994eb1e8e092403a886504423d241bb93a904fa11fc24d8495093a3d047ab8f511eb6082404c960b05664c2c3ed823c86ef3d247a994eb1e8e092403a88650e723d64cac8ea500ce08847a2809705561de499f930b0b260ddc07e847f09361d047ab87dbb2fa57c479d437781420ddc48b45939e8a025ca7599591d4a019c15e82bb1eb63d2ccb7997086ef164c2cc85f484fb09f47a342499ec63d3c43282211ea609247a883771e8a027c9d493a51e8649940388f3b32b23a943ed886b056227323edc1d313990dde7a7886532b23a947a982491ea24e6c3ed930b06ee1de47a1437784a609247b187391eb208844e183770be909267a78f530906656475294eb1ec6019c11080a1274a3d0c4f092651e8a0b849db82bb1eb63d2ccb78248a4cb0884b1493a893c33d8c11080a1274a3d0c7a7886513c23d6cca9848332b23a94a7580671e920e5c7a5996f328a4cfc3bc4249b28a4cfc1244f6381f60b84c998f3e93c30acccac8ea529d659d24ecc9d90e412736c9b8f4a90cb1ce47ac8865139a65dc7a749cd8e7264d47ac48658e7215fc2eb8f588eef082401f992704621ddc394485d848a1f6601f93108efb1f7439599268e9f4afc12847398e72575a3a6c05524e109f615b827c8e87008404645af8906104c9ed43599e9e3d0c2d78f4106b264c22d7c2a500da53ac23f80e90c5e3d6c24c849f1ea23d5c04c94a3327e27843a087df0b0a4c2c3908f591eaa64b4a2a8ea486b30b349ee8ea506b23cfa18bcf5b09323d4424f8f57013201b4a75847f042e087c7a08f4505460c5c3a0878b2a291026204849d1eb66544246d9792a4d102676382212bc10ffe1528725267e64821fed96b2b190fe67ac85991eb50dde163859b2bc10afe1de8f62855f182416e4201801e65b206ec607053d00460b38f3a801f27347a795f31ea63cfc4e68f4f055e3d0cc91802b004a00447ad800f1eae5a7c7a392651d4a221c2bf848d1e76037403482010b5e1df49fe81d3281e3d2a008cf3f00220afc7a38201091a3cec1578f430b5e03744e68f4f0b124e4215fc9cd1e9e0abc7a18f3f24ca2194752401184020abc7a189cd1e9e123479d80dd06ee0afc7ad858900223d2c15d83fe86ef08041578f43139a3d3c2468f3b02360334cb58f47057a0adc0b18f5b1e8a1d3c2c48408857f08042468f3b01ba046c16482c31e963d140e993b2840316bc4e68f4f091a3cec7aa82af1e86003c7ab83f91e7a009401582bf03a63cfc7a592650a9e4f647528f5b04023d4cbb18f472aa20e6cc3f42018a9e039c07d930724f20ddc0c18200857f1d0c7a5800f1eae0afc1fe8f5b0efa127c37799490e991d0e4e68f4f091a3cec7aa82af1e8601a406e83fd1eb61df43eb8725267e1d342c283f51eb25a44c9687431e811d3606e82af10de3d0a3a1d2a71d490ff615f82af1e8627347a780dd0b1221bc4e68f4f055e3d0c2c4860b001e3d5c1fc8f3d004a00ac1108097013224547a28f51092e13e407e93bd0bd65be215fc2af1e86003c7ab83f91e7a27347a7822101f60afc04b80991e8a3d4416184f91eb614fc2f585892df2245215fc2af1e86123479d806901ba1f5c99f82bf2f6a3d6a15fc9cd1e9e03742c48246855f3cfc1fe82bf1e8a025c06e82b91e8e65ac2468f3b00d20b147a581d30e861f9407d800f1eae0fe479e89cd1e9e3d542a7933d24f23d4426e82ae87fb1d347a989cd1e9e123479d811b32b23a9420d995d0afe0ff43ec92932bd2656a3a6cf53001e3d5c1fc8f3d139a3d3c2468f3b01ba00c47aa874d02b665647528f3f0a9e4cf47a8885d10d51d36cb0848d1e763d4c2d780dd02361d3499181d332b54f6624f86ef260d4cf624b99128e9b27347a7841b001e3d5c1fc8f3d0066088404c80011ea201fc24b84f908b21cac29b845b0ff21504253400f8e9a3d0c007848d1e7607544e68f4f09920fe479e81330262037408d8db10b5e4cf404b80991e8a3d442f583190cd921762bf8250801f3d2c4e68f4f0236123479d82110ea21f743a5874d1e86) (ReplayFast.packedGroup 6 0x1e8e341835b26c258b43d153e38a1a4f5a9f0d5390d291396256889509ca04dcc1048438ce6210a314c62907194f7630494aaa7b717f438953d9828253329e6d3533131130e261921a843b0874a3a53b3828e06621e9c22d2b9104ee104806b04e20114049877b07a61cbc3b9870d278e550c11782eb0bf604ec96853a38c0e24ea9c8c68f063a637c190538d8ce219cc67c487f8abe58bc43f858ca67b17cc2f693238586188a0d9c1b3073e07fa98bc097262d3d8e02f83e895173d8c5458f60a63f045c1015313ab3638fa93fc31f06420b143a752658ce652e2825d04b0de9494e1b7904b2f65493637f834931911f4602383dd0fa202a28cec6750f961afc40d87a92339468e300822d105a1e848ced9090aed452633a981c92af255ca5a50ab8cea5bba38ac06d0e2942561ad86de9487290c22c4aef827e05145774711822e1c42844c68d0a5a187c378504b8dfe0eac1d4969f0de5412678d845f1e312a1e7b390aa94a329445438b989f7f017cb8283e89ec7028c545908904e242527adc1050076594c9cd4f59814609b48a24f57878e101a7aac01f27453d4e07397449ea3313c62383db18912a1eab28a5107aa2e22528d6932ac928865108a870282051c5284a87950e04fc63640c7821e031a7a7c05b28353d3638295dc9e97071402b81c29e931c4c32585749e8f181cb874f45824a063a7a1c12503b2063a7a0c5452dae138a5c5c5172ac213922e6cd651b1117162e685bf0b8a2e222e6cb8b0b922f2a100c5cd04013cfe29590489e7b18148254f3b806a099c16196868e2b544c24887149e4b0cec6dc4ed380a60232763c60704c20d2c14e4ea5894618e26d8c5fb270935ce33a925e9abb5cdc5428369025655a41924d1f87b63b4a68dc64b24992786362847c939b182414a829f0da617a423c49178bf65fc2442d65f067d219633f8bac90870504a5c47e58fca2c2c09f8c668fcb05040a28ada8fb7028424b954e844308847df8f9504d63eca3c3d09f207a05a478647859aba146c6b9478183ca60323bfc1e525e91ce617695248e67198c335831e8dcf61e42f745938e0a0d44a6544c39b661084792448d8d1611fe86d831e8897051cb1084be888f181cc7682970c16570a204c4ab07b612e21ffc1eb0a790ff630382610be50fe6229943487eb1ae4339925287331824a4843598cd2198418e430fa1b65daa144c48503ae1f7a142c2c92aa509f60a89642835304940d4424986a20eb211ec051287d001e242810508be13840bb8763263a1f943998447000e02a2110c221234609bc8a8422184e209b48a442118d8a4672100cd1f1a3505ce31184990be5036e0428000801f026c1a6800e810b0444140954880231324830400f817662aa002c44d00071814a3440019e7e036c08b8f4700020a9c7a582a531423d0a000c0db1d8e00047a980db32b254bc08c400180063d0cc5080008007000c7a0820927c6000c7a099591d4a00fc06d80e91eaa3cfca9a825932ae05cc7a6400381b6038ccac8ea5001e000c79f9535010a1c8412c8f4d000a1e0c99f930b0fba004404b80991e8a63d47a84011b2b23a9406d82011e763cfca9a82591e9a3d5407f80670fae57c40088f5709ce3d3c20d93fb32ad001606d99591d4a3cfca9a80850e4209647a680610482656475282591e9a036c07180e1001e081c002803732ae0ef47a740858002656475282011e763d2479f839901b603fc033800f1b624c6404287df039a075412093ab1e7a3d5c1038f452ab25444142833b034e0a243739890810b003412040038002000c79f83991e91000e11e8f470002080479d80db01ce656475282210422000c0e681d51e7a3d5c79f9535010a1c8498c82491e9e5d8c7ad86ef07124eac9ff424981b6080479d8f3f2a6a07547ab80010c6e18bc1fc994a810b036c1008f3b1e7e54d40ea8f5701fe65647529797010a3d34c918f4f09ce3d52001c23d1e8e080479d80db01fe03a4cac8ea500ce1f7c3eb931f00061c8499f8005010a090c20883f50afe10347a7421184023cec06d80ff32b23a94069878082e751e47a740019e96036c0b98f43049209f47a6830f001e025c7a2821f01323d4406d80e3116a3d0404a8f3d001600041008f3b01d2656411e81191eaa0d64390874728f23d3c1088f5706ef153c99e4359b2b23a9406d80ff01d20204c9c835882bb0574989938c84fb036c13e8ec71e8d09f612480971e8a036c13e830faa6a3cfa13ec27d0fa6650c10f80db01ce55a4a93830e84fb6564752872128d63d6413e95688493080479d81d301b603fccac8ea500ce1f7c3908f53049209647a6430f9e9e15fc2d7424984023cec0e999591d4a019c06d80ff0fbe1c8407480e301c2003c6d8823d02323d24181830f04923d0401f99390a320d667a784250985092610b951e847b3b1c06d417384023cec7a581d301b603fc07499591d4a3d5479f9535022e3d1c0b98f4d28f23d3c20d8377000200349f180f282e7010412c84210a321c8400693e081b7036c7a981731e9e01d411e82011e76074c0e681d51e963cf47ab809d24fe64c206dcf5301b605cc7a7823d04923d0c15299591d4a65ac1ac8f4d0082108428c944b0132210a1acc3fd1e8a027c06d81731e9e01d411e82491e860a94cac8ea532d6019c11083bd06b21f5c04c8f51092a)) (q (ReplayFast.packedGroup 6 0x2234ba888fa91bf1c141a8932c8e4f0514ad040e388ba138a03ad2930e4d01c630385ee80df1ae434b4065899e4b8a012d6fb2d4500664d08213134a00a4071807500e201bc012801902a62534032963f207e05140fb93cf138d233e28d8a04914f0d34b154549a6321c8407940f189ba1162039c4ab097900a610988f700ca277401484cf123500a603982130052244c4ee891b0ba223da039c073122600a6014807500de1104c46402993ba246cc4685bd114e03c407186770d4e24342af88f111be00a492d81fb308e1524467890091e301d403788f10f7e20b421e83cf2d4500a6014988c9b671a2c44b48f1ace623c24eec8a70d260ca2039c07500e627062b298b493770d4c05f8609053d259637e980092b317fca2a48b18bfe157c94548a792b236cc47888b1114e490c43187c7071e01cc038967692b336cc478807500e201bc01280191376054c81f96431382153c4ac896513ba05144e3cff9207613248204959aea201c40398958937723c40398071138e52a44dd495992b252a618d924306ae52a24e3cdb3138d58fe038806f2c865f6a6d9c07300e236ccc71977730da49b4bf297db042623dc03880731b66638cbbb986d24da58fc26789c0afcb133c032515da2aa45042c4915cadcf157cbf245758abe16fc2ba546183e661aa94fc05f2fe5494e17694cea43f19c4b734f33a8c204ac0f09772867b19b419e919693fb0d241b797c724a527b64fe8f3313da487a794c5ed0be60b0c8cb49fda53e27f479456e3a2961aac8a75513aa260bec32786552dc55fb622f8838af6b3ad428886d108f95eb6bc38b4cad633e240cb900e98fb1b1c0e14c75813a5ac2639cc7318ea31f2b4bd7ad0b8e5a5abd6d69517193e3e1358f8e88570ef4215994c93eb10544fa5797a42a48942099230af23448c31b910caf0b11940238413076216bcc7e83de868f13e41a34f77812602647bb577b89ea125c1e543478e720d1c97a535b8902117c253935b01554cc604b809301323eb2248c3b100da12449984ccd895e3332bb3d7670a6d42d637e98d09ecf12cc2588036950f3d9c5438f6908ca42d2bb5c60904095d9e29f86fd0de55d8e31691b4aeab2cec1688b7aa40346ec3179200ae9b15740ef8554ae8b1bf42aa50c587fa1264a4c507980b208e2661c0b71d8d0aae35b86bb1985095e2ff8d46841f083c1558256a0d7181c2b6825f0bdd3c1678281cd03a64312782d06b039e41e2482c9051e094c961a582612725221633a81472cb90d1e44283468fab55643ea94588f4b027c3d25037812a4c92644c1e3067240da443c41b110d31d6644852118e935866b08d84ae5b145c28a8d0aae570dbcb7cc349067d5bbe9c08324adb7608c5aa55b7ab6e00026c8cd910b7e363ab6bc6f32d3e1bd2b67c1bf2c1a064a9dfc061277d5b1604b82a30fad3eae04b80931f555b0e1ed972d1a3d4d069a09556ad3b199433485b2acc711e4b318472980b301469a86031841301630085ff18095a4e1a98abead1f17ec434567f8d1e14a4867567d88a6000ab3ac61d0bdd597e7ab85ba828705bc0a156538d721aec61856478ce217e42b152c9a5925302b18c4a30c7d569633795a4ac531854a34473f82261cfa69bc35b1a6d588640f87bf071e03d42a2414382860e3ab09c49908b14df604d8294a6a70b241c452f38da61b1c9794d37871e4d4c9a64b138bf617e469b4a4584a255a415c8294944b28945228b13027e31c2570d6db205e189c81a4a838bf217ec6534a5982e2051c52c4a4d82e25fec9a44a498e660b146d947e58fca2a0c0a38a4c94234df45088a48951310440404a53821e07ea511d621112921b64368ae1028204fc637486d9512288c0a38a528c930d6c35b886910da1eac32498a2ac171aec9a74c538b8e314a89bc5c72ef5421609f88430caa4b42778d0131de2421288ad115221e18b489b51158c6e18ac88a55f38cd249faaf0c6730cea2d1aaeec5f917314f361ec844a96132c24b998d28a5874f34a5a4a59a5864eca508ca5915ce05145084a59828e04fc52c55d78bf229f2ae3c5eb0cd90ab615882ad22e9570e6aa973316450c4e33486650b660c4c37955c1895e1484265559b9aca35faac6c5fd2fd955ce2ff975490ff16fc43f4d5d85e235727aec6832e9927f620c89fc889f113c7ae5537869654daab6c3512f5921162fc8844aacb0d44b67556188ba0ecaaacc48332e5554e24d9306a0e304048384a9981d62a62aa7c03b2ad9008e0178022aa731c04b6150898dfa42227a1c1a11e853cd60498f34832707840c9553580de5e42a97c34d3155549e1789894a91319d4a44551f8d7260daa49c66f2925544e339972aaa2317fcae354eb8d125b12a5fc601297d09ee300827aa99b141cbb340238036008aa65c2ef2f0902c605896b8a973340468a851b1a19528e94284788f1b17b42f9849d0f1952463378675190551d6087967c8f0313e43c052dd80ba4b7299bc26d266d0e760f1952a872b0e541ce86d49b67198cb4e44c39b66130c903469f8d3e4782a2ac3db2d1d4ad695a8544a897157c20485bf2df6347aa1ec51b2c6150ee0a0901089ef19ac33197b309ee37faa15c60d2b15412e37f904aa7ff145cb1853f388864fcc22053fd8ba257023c4c1df0f113a962fd8ea4a7f70c9cc0753ef8ce655ca9b0c3750491) (q (ReplayFast.packedGroup 6 0x199c335965e929b078cbe54381929a0e04628836f32360c9c8634a7394965d0a4a6c94d170115be2b7868f2e6e563c6ae852f031d28562fc9084929b31441c0894d15f208046858a151a1229cc58085f915f712ac4214af986de0d2437f873d0c0a197c32c96f907065ecc379801903e602d49788fbf1d6925364a684db19da28565ed8d06929b31441c0856f129a34142ed969709ae054450a8a4b20d128565808ad315f22bec50a867f2dfd341637f873d0bb65a5c627c4d71d31253662783810bb65a5c68283e509ae054490a906907b625347a84d058a1e07dc37f84d70ab9313e62883810ade34746278d051a1e19fcb7f8a708adf14a42b747a58a1e344a00cc0190f4931d600c8c749ecf00647b351a180324b7289cc0192dad1e3600c878ca18f0064c07439d80320e72825c01920951f6e00c87da801f006400748b5803222d2824c01932e90a1600c8284a0830064c8c503f803260ba7fcc019312d3abe00c97c88a77006429d4e9f8032632a74dc019218d39be00c97d89a230064c6d437980320de2686c0192d3d33c600c952e99d700648d0436b80320daa629c019311d312e00c950885e700641794c47803257325ffc01927512ff600c955097f30064a954b7f8032521a57ec01928f92bd600c94a68e3b006438e40fd803203f201bc019006d1e5e3008d1087032e045b5879718a61bec628938d070217e45c382012b62144cb944381870231449c6820115fa313cb268af50ed21c4c9d98bff02de0d2cbd04af58ffe4b9c6824a57ad06586a3cbc38118a61bec33b8c51271a1e5c52b850d27ba08042fc885110061db457a8a2f040205040cf92e7189609d45fe4af58402285457c973f15a5295e3cb85f9271a0804389882914ae33ac1ed8af50ca212acc05857a9497051c0a08a4a94af31444e3c34b1cdd1e5e37d867718a2313c3cb85f70bf62ffca55850d19dd1e5e1008a712e7e34121c0cc530cee314437d873d171217e41a6938d04020e0442886bf10061e5c4e38c4717f208b491d49c784020f6c90f8cf10c2a271a1c0cc530cee314437d8e9b0e7a2e242fc86070702295c2e28b7f07b633dcbab8d0c9d37314c628834d310e0dfcbcf85e1128533ae1008ceb188e5cfc5344e9187b629a2741c793293139e62fd981e99db0f94679831719da345a737c2612f3d314e9c68c531a153446116888498a734442fc8c529bff14a4a4f4c53971a19fc100972718a61a5a688c2011a21344e00c86fd30ad3446b758d089a173474683cc4f2ea229c22ddd2850b7533c667884091a0d1c6609f871898a32e046288b589a03128c2fd92d499ff515c2804cfd8c124a6267dc38d04a60b34ae24cf98c125c3a67bc3db0bf2536c40f884708ce600c7524ced8946483a661c353017e517c0e384452db932862b298c498ab0d44288815698a32d0c5c19623145d30e6302962897f7182405f829c97b74e3410096ea95ff55ccb744af5840255c2561c61b2d8129d633e89a18bf21a5a48dd219241a138487648fb84c25df41fe48c7918e0cec4c748c78c0a114c1fc85f10aca503a309d49f0fe2199c41f42018d6e08043278cff18aa342caca8a7489b31f1ca4944d1893e14f21c0c34d2c49080630989a10a52144c10088fb0d7a231c48d89432a6e18541c08c4919f233dc5fd8cfb0a8a16fc116956b103d0e06100891b12861854305861311f6231ca9b89a10a6614c434386fb0702136426845d3908e5632268c64f0c9a2b0c2e984d115fd2b0e61c8c4f17b631442df89a4918f2684bd188fa907f142422983f922721402309c2012e7a23ea268c01911f6193c4638af915a62bf426880fd2b92512c561822919862bd22e9c1472b2d13463278ad315fa3284ae4431799fa611468e420199da13444d086b7040215fc34685650c2a3cf474f83e51cf23a44243891b0de639bc36182b528d2184c942883f062e3a0a100c2010ba63a6a4a2c0191ece251401b4cf58a0e14a4333866109fa17944fe4ced93421bf4294972911f53286569822d15f9327e336879380321e4a626c5292e8930a6316838c94db0b445954a578c2a057a4fec5292a39277628493ac938f0dfc4a143818702187437949a5ace66014ac649a18d72193c6808cf514da5654626491b86fe23ea26cc01911f6190c35e86b90dfe0d241b7991b12361364294852f0a5a2694689868f0de6182c30a861d1a2203f42e193e103f25aea26cc6b909b226946898d0d1236144c47d86431342199433086e91bfe1e042f692b70c0a33b24d0c6b909b22694689891b11f60dbc1a486ff0c861af4379860b0c2a127c68885c327c20b3493c83ac89b3246c47d853113420c9c26c49a180320dbcc8d89fd249a5434332955104c65caa26cc8fb06de268437f84d91d36174c9319636934b006447d836f32364fea4d0c8fb06de268437f868d2c6d268610085bd09a6269a4a6c14715e9246e47d86ff2e5115bebd986630a0e15ba489c5292b1d243630a95da91f71aec47d8c28920302d4ad348fb8d76193c52b8ca12b2a327a47bd2e10a9523c6c5781c891cb1ae492a489d83b206840fd415d820e057239ac33b03210956022826f0416029c39a82548fab13243ea488d822e5a9a109d89302cd00a68248eae8033223401483270032223497180288033084c44697e500322272446c91b11ca) (ReplayFast.packedGroup 6 0x1e146be85151ad935be3c28d869acb48dc2e6cd650b9a566c28a8d6ea09b42bc20990b2920b241484d4f2d89c23cb279bd05b2a7a413278ec03307d1345e25284a1172d33ce78e8cf3083e108479b4cf39e5e108c9184a6f99e6128c68b4a6994d2128c53757fba1b60c6abf9c4a5094229eabf3d7e71df15fc6caf851902023f128f4d7f10b0616148f457f1a2fe16048c557e7a2fe106c8c1572d82e617ba161c2c304cd52e690a926102e615ac94752158bde17c405087929e3b485490784251e3945568aa841b22ad4e5e8a08f9904de45d22cec59d1ead43269c28baa9e0f101c2614d19a72e07f2681cd0329725cb468c49ed807a00ec00048ef91de27b234fc69f1e0e432478657e5a82e552cb6056558c125982783d65508263c1abedc09b014211d2b27d64f23e149d602f92751ec55f66c0b816cad8716fc2af96c29033206434a57cbae9a294abe4c37f2cfd5f1e34789fcaf8b17fc9c2523f894648fabd7c6951e93216442d882d1e915e8eb3c977d826e330abb5c09f01360a72bb4c3cf1e4d5d0e1e7976aae7b27fc21e4ccbb0a6332ab95c0bf295929f653e88a1152d5c9e3378712ae23541cb7dc9bb111a2feab7cc8a119715bde50f900695df3c4c85281692085297e04795e72baa6052509ca1315de297a569c663219d29ce7938ceb0731292e5258a7315a557067a98afc8a57141c2955461869e5182adcc6832b814cde08093369a37190c68d4eaf88223aba4c4c66513111cd60f187348aeb17e42ba48fb869623ea227c509089d554637e95509eef02547bb41b5836a0542a90c33b31d109d633a8274891b0c9c2464f498ce23d22944c6b726dd485e0339520a083026c82043f3808a0fca68dc6bd1a353d661668f589eb7117c7ad400783a2001a757c425320524de49b8eae915b0acc45651c58d764a22737d7c71cdd2be63318af89e2f483c8e2862f242d26263358f17131156361e195ea94ef0f641eb8a7680c702ec0314ccd90c61f1c42f871b05a256e4ac64ccb999a332ab75c1f70a1e62e4092922299870f3c66156e9869a0722171c6c30d8e0a5a146c28d05c55b7659782d116dd5b5e9d890728fab448488e8f812232446c3ea907697a75c445e9547b8882110c20183eaa28f0624a3d85010cd6451aa3dc1890a05358ec5385368f0b1e1428b8d628a5707c4295546f87b63322841c60b21053c5e2948f169e474ef42ac4f179912433a477c8ef28de3c5c20f8f228dbb19ec36e41879ece061ca3d56bb924a2c9239cd0db0e720c92b53d39f28321bc2b4fc0b708f15a0e68881f9069e0eb2b3bc12f063d59be02c805d0391597eaaf83248e3f1c7c7ae52bd8a1e1c1495e538d8d864e32b26c129311558feae4843eac6f048c192562b89aa4fcaa24d4490ab114ae2958558ac1b107420c8ec28dcf55a437355cd8d7632caae4c9ff08e94d4e0f19352ab4314546c3559385724d5aaa8c68f070e14bc37a5537828e4992a97d4db2cc517062e08bce9ac31ccc3a74bd39ac235c22e0c5c117a5089e11385f0aa57622c5038442aa3b0d44b06550d8a362ec2a84d77f1695536e07297e6a9531a4418e831f049e05949dc54a789fa1b2c3364b099612318aa49c38501f9521eaf5843ea9070dec1be80fca8fb0ef4bd2545d852e41e414d4f4f88e63d3c23c538d8d9e157200bc5c7002d4bb6ac7849f1bf5314617683692dee5cda626c6bb2b5930a62578a4c9217141c62640179762005c55d8693174a5afca8240178d26005ca6248a18bf65d1a00bc0170d2605345d8867f11422f3c8448c5115ea5efc51d8bbb174a5bfca8248a1976219fc4508ba50d2628eca8288abadfe1c9c5dd983b16c922865d88b77174a22849218c2916ca0d5c176834d114e4bb45dd48a186b630a2429c52708aa13f200bc0171785189686d83248c430934c5a461f893e40fa26cc357114d0ed6310861f01f9083628d92e70ffa228209ec2d109b20e4a024c51b0cde189200bd38d0d2654145d88b6505ce1aec487890b0b86490c45588590f424d145d28049248621643fe867f0cde12ac09e92b110a60ed41068016a71b4e34a2e836928fa5cdaa2ed38d16ee520ca2e8bcea9070d341bf97a128fb229c0b78bbb29062ec2a2ec2ed185252d41ab8859114e22bc4078bbb02de2ec4b889924985352d443187c71852491aa2ac6b930854fee15382888c4b22843128824a78b1adc97c53b38162314a312c6310c4a5eba1b9c37301f94ea628d966ea71b2e9434995052e662aea996c34b31c144be1cc8f2700c244ba970c4ad2b264d2296ec50d0ab9340ea5c85170a42340a94cc353017e14440e252938e0a07dc124528b8bf24e12661c511198549e630b861901f916ee2dd9468a4c75bd419252558ce2561291dc36f06921a3cac78dfb31d22a12406c80d09d14866251958aa41b1a3430a86f8a3b303a407c81fa99df17ec2fc8ceea18f016ca8750b582fa34427e0d45d07553d4637f839b2271347668e8eb39d66117c22e8fc09d6747642328fc2805300a4759845d08ca3ac268ecfc523d611848ed4d13857a0eb2687d89d25ea14bc86748f191e2071a685c6f52f8a1bca684d2f52445341e1a682ed06fe0e0cc2098289a0b08a46014ced904a5882628c385216930e62298c3898075da44dd4bfb86a62fea5edd3c5052d2c0686d8c0295f3)))) (q (q (ReplayFast.packedGroup 6 0x1a0c0244a1185e252a238ac7052891061e20a871481d703ac0c349a1a4765cda4a2c6bb243d231ec5089448c27231c30948878906221a3f2c68328791ce60ca8a108adf06543f240c382224102037c9a12fc226846fd80c3057a4bb400b806f06a21a4c2ea856f0c0e1ce474f81ed15fa027c14e4739ab225a0c2ecc4d5227515be4d080c31bf60af41ba801700de563c347835105ba55dc9cc8111209615bc2ec8d09253517661ba868f06a20bb4b9b97ef0e7115be4d08375002e01bc1a880c31bf60af416e8115022207ccac786930a1659fca8e81c50306175426a988b300a1762061c9a11bf618544d0801700de0dd437f956d1bf609240f686930baa60bcc0a406f934219bc0378dfb0c16577406194270ade1f2c34b871b0cfa18545e28ea51735030e4d0806f069e181cb41809f0036030a2b7c6bb2bad01be4d08b131bf6182c037897b0ade2da4bcd9817164e1c6cb634b6992f619bc4b497ad167e34ac5a2456f934201bcac785131bf61a3c3498349150a5cdca90856f256a5eb22b7ccc11c4501be4d08375162659fc4bd856f00de5e6c5988bed30a901be4bd8b490cfe01bc5a54b13934219bc5898dfb0c162da44bd8bc316ca2e64695c6bb2431330630a85d496d3563c6fd868f0d260d2454297372a42054450f84d51bc12c4e4d08b1312f60dd4b3f896521ca2c5a589c9a10adf0dbc2b789658c2a259253ecaeb2de232ba4d0c01714fa26845898b69180f1aecc184b13a84e301a53ec9a12932301c5898a7d2aca570a53ed60b1981268633d86b7134229f45e18db1270a34ac33d851b2752189c95b55658c0e55547639565013602e485a836b218a19a43c98181299d29f6a4c98af14fa19ecc6f8b9116b61c9c5184a7db15e63249a6885b2932301c337860730ca559432e98cb05aa214c9c28a7d0bf63a46ba88d2290a7230428788531d21632e303934d10b21eb41a79293052e0d5c12998cab1bf4d3442c86b72ee162be60398c91182619432f865b315d6326a4c928b3191636e1fe90c508b16346b998d22b1970cbc5b257718bfe5dc2c64cdb1160e5bc469158c5b19e348aa4cd49916a962be30395652aaa3b1c86290412169540e34d8861104624f2a4cc6932a0a4a2ca8150b584c223ec77d932d093242d2560c60704c2526456092792e59317e3068c5eaa07540cc5758c18bb639a2c57cdb118b9301ec5798c116aa005cbcd8c06b18362bc5e7582d8aca60b2c57c017315d62d62e38b36980f301c57f8c10b15f25ec9c258abade2323aad6ca1f141e56b442c58a785920eb2c50c09d01421402c36c3512c494d6e1a6979e9a874a6c00c462585da18941a04c79820a4d6a50ec7e514392c5e34b867f0cfa31e458b986d1a85503ea079897aef617b2c4ac24d064957ce33395f2b0fb2a14b9b95692dea0c6ab75d87d27020c6a684c1f70a1e5bac684493786920da45428265126d092e125972cad071c141ba8dfb25da5544b419814b1270dd4347904ab11f10cc2ae588d88661552b78c1472ba25bc434a586d828e5692b18c5fb2c6161ae35c934eb0bf1aec5b458578d762ba2c29c4531e7a14241fe933d093e03e467f58458da60a7ab5ac6432d69583e2298f3d20b6598a931d2632c1d5fbeab497eeb083349c0528c0eb06f23bc21f8380b05f027c0a6809b305d6096a04982491c7038407688e2b05f08842635829a4f62bf496e58258da61b449e9847c9e0f3c1c1c05335a7a64aa414d420fa7564cd410745d98bb233cc1c0582189aa5c82c0fcabf173a029459d581d894628c22ddc5650b75605e5968ea51669605630e861b01f9575e5ae8b652bae2d6a146c059051934be2fd8d2eb01f17ec2fc8cc6abbb17ecaee4d4f8bfa17e459b46e388a614244c785010cce1b8c79e48b187b622c25f6c6b90d762fb2698cd4f07b634c2569c5f915a5212e2fe884ab01760943895805b0be4fcac01c0e1011536464778380862f364418b4d5790a21f2c401881b0af619442af84bd1aad6006347831f27021bd27c1cf8320155fee0ee86f48df3099c95d80f701f61874bb386f8832306440f181e50de929a6bf98a68af9f00fccab5015ab6e405284ec3c321395e5ebfd8340aecb005c9a7573d8abe163ab8dc49f26795bf6b9e84729bff17e42fe8bee95a717f460f483f8a5233d46ff883f15a5572e30293e2aa5317f42fc8bf6a20f441c7644d7f8d6e1ae46bf4f3f8ce263ea754c3db2dfa347a748cf3f01f92a1e2b29529127616ca014cf37005205a45434a8b951605a47544c218bfa17e46104a7194d63a4453845dd8ada1772979d2f308194bfe675927a948f17f42fc8a468bbb1e4c2ee809f242948e60c2850b0962115c2815207b0fe4c1a79dc7cb2e4a55c440d95ca88a315ac79d8450a0b7039c07486228bbb1e4c2f385dd01da416a6b7c6b725fd1e163c28d6e93eb5e5c4fa920f0832481a200c3c508024cf2061c0c3052d36466c892391aa5575e2e38afeab371814a1a82c30bd948e61ea83d91a6936461eb83d91a4d29be91c8a6e8b8317046c8553d8c0a08129f7c5fb0bf234d29b4c7010d614be62fd95d6a51f19c4b8d5237aeca4992872c6b90d7632e26bdd3691af542be30692f8a1370754872505b8ad64854947862288a31144a1a4d87af9e13fa6bec6b927dd35b635d8cc092f717f42fd897a8f0b) (ReplayFast.packedGroup 6 0x47d26c3c50b1b0d079e33181e6a27f1b14ab7503ba07a40e4209903a826b04d464f5115a9664d9414d511385a22cda6c7d115226a44fc31791129b1735fc91b8ba89b07289c1688a2c9a6b34d46c748339b06362c6c78d69184220ca446c29d111a0a7a7c1cf831d5a104cb58d6b1219957d6c4d98791285537eab4989b067d29de24e8a76a5b3145c96c88948c4f1adcc2a95f50c4e5db2a4cc50919f14b5e96b94de94932924a4c56af83b24c7a96bd2d7112934d669a8d82a9eb19dca7a5677acee19b269ad71d1a6a35a49f78d8b0946146cbd55449a8923c9aa7ac6fb24b54896bc994f52ff146660a89069244a466451296af1441419e34587010d5d24de26a9737126e060429a9066ad7f13d429b506790da05448334e5386a2624a727ce531c9d5af628d854329ea58bab5cc2170dcd31ce289986918e55ad62fe8a0e88ff0bb423f8340ad3f0944bf5874ead0733ac23c5679ab6610faa5cd89f297159c65e38bd52f262ed2628d87d0d2231425c5c4ad1715592e2fc814524ca5c9425683cf07b62efc95c8b9cac1708b48a455fd8d6e4956ab8865124a956de1a798928af719c42bd54ff96de0f645b553019aea4c04aaf831f01ee059a987c6b730bd4a86305967c9ac31a2c33b8d610635409600095b704e240926abca3107b628ca698c8b91691309635b972294df4c3c513482980620bbcc0044db90e62c0218bc4db062e0f94537920e85fb19c42fc871310520bf461185bf0aea34c4c8a94ff045a3cec61242fd8bf219c417e8d5731e20f6c9505067ab1e1734833448d85da0da42469736abdb1b0c36883aeabaf1134b3855cdb1125f5aae1d0db1b0d5696345867703cf199c33581e6907f181441f80b508a649ea458c6711161561635b95ccaad71adcc54542b85da523a79dc6b7285520ce342860d2ad515ee79d864b0c9a20cc2bd40258c96193410097590b920092ab5c51b1add53fe2518b9c9ab334ec1ed8d589acb14d46b24c91a93e3cf41fc898f29b6079400c42fd8ce21f2c40d94ff05fa3242712c6b71c4a32541168c24aa4314c407e551d8c0a527c22990a2a61f08b451452698ce24c3a6d8d2790b650bf633882fc9a1334246d842df85be49a4c61425d84be231a013c25d004d540e04e809f013658ec14e54a9b1da17cc30b83caa9330e2439950af8d6e42ba9bec09f26f9524e36397baa8ef144405d96bca89302fc1a985112a0e50f40e253278a2202ecb5c528fa4f2001292ec60524f617b4a1a80b5003149660c08344a1475c6c2f6509b817e0d4c30285112df62fec4dd9507038a096c12f812505c2569caf6847c8dc74db4aa744d18dc60d3495a866709a11b8e3028511069a1b8cb9c92b48dc7061437148c78a1661a446342fd8e260bf494744018806100230fd6df20550e0e28886092b120d4437f96d319fa197c1c1925924ba02fca839223024a4c9cc4e8f3d0dde527a1c1c6ff06a20dbc1c197b92f66187c379506da146426c83650a3839a0744851543d824a622a9d7d88b29294c9eb6986f503ca4bd427c8478a16b42d499252b788663c9a1b5c44d06d54ad6229985c89a314442298f3d0fe2451c268523f8246601a91dc0352da9412ec31836a99e308a44ba444f889e33c27d0c23500dd39be1e785789adb3e842c48fe091f708a463443e98ce217e438940bd817a0fa2227c2651cdd03ae2b286050a12184c47d8453089e000c1fc825f006e03acb4f92789a9b1ae4c2b4bed904a55acb29822d17d923ee05e83e32929184e22983fd11f6199c3094d2b8d6e330633893ae97d730b4bcd8bea96473cf4a4f860b2c952c561ec967896131adc583c6b9178129f61308390827b29f409e8b0731a2317253ec06f027a29f400b85fb162a2c8c3e08b090cfe1a5434b86bb10be1c6c66096bf2a063532660cb1f15d62c5c91f8aca9647005ca818c86962b005c5798cd7188219fc34a88590ffa5b246674b09827a2c5463b97331a8129f609e8cc1002e17ec3e08b231a5619fc34a86970d721aec58486fd0d1e29f48728b17199a306a53ec017027a5f2453e4d2b802e34ac63b4b23802e4e1458a8b230cfe1a5c35c86bb16325f245754d2b9736051c6a04cc1827a01bc620801700de04f457996f1199d29f653e8c3298031adc6b64b1785da31a2584d3851aaa33046474ae58dfa554434798150de257ec2969492909f0f6c25e47c18cde1efc3e096b5104904f6427801700de2c5c5848ae505da0dfca47897b1a56300461d813d17b92b964278ae498035e6c5cd8147180134ae6958ad495cb005c2fc8ae520962e6c0a38ca30d761a5c33f8d20a09730ac35d984318b12b96b058ae498d3523c974955497bf051c17f85732bf92c5e00b928a909f213c00b85ff2f3648ec825837f05da19141ed948f165d213e91d904b0bfe005c037864507b630f41bf801717be213c63497c912ca319c35c8b1697bf0b34168955517bd48ee2ff80170c8a0f6c90cc0172c162d72864c5651ff1412e2ff80170c8a0f6c864484f8946213a820c4dd0a71191633797af0c8a190cac24e9f8d6e1c4a6d8d38516a934aebcd8ac496d317e45b44d09a70a608c4b44a77a8c651dc21e4a7194ee29c2660c14717375694321864f264d029611680a51f292da62fd8c5c94af051452b4b138dfa6332075c01d01d514ae382852a8093)) (q (ReplayFast.packedGroup 6 0x5c1a48a8504ca0bb400794df06d219647388e39064a0ac406387b7267e4c82063c01706d239c432d865d0c0a2a14131973706560e2c1b1836503ae1b5c5918ea11c1a5bd485181f30fb502960079427091a0294a6285d5017708d4a618e22814b0d24542826505da003ca6f82fd284e0da424680bb3142198434780a50daa3d341d280c7307614d42e694c50baa08d4a619172818f53142ea80c72c1e14d42e6913c818f3014a6285d5046a5adc4198e25031502961b4800f06922a1413282ed29be02ecc50868f0cc65cdc17e82632b3e509c24686c30bc2178c3028d8b01b6029406384fd0f125f0429e40a58baa53146c5818909fa149c07e81f9075a021405241898baa53140c7801d0192029611a8abf179a2cec5a980a51739036e1b4848d30760624063c2350baa531469a85350b9a35948cd917318465b6c2c4887e81770da41a482ed2f2d003e17e8a8504c60bb4acf94272e6e0da41a4848d001e036c05d86c90d8251a46c582350c2e49e403780c7075a55b423540c7810a11e205dd4270d22159406d800f018e0bf4542826505da567cb9b8369069219b4099823500de18149d6847f074a02ec0c780e52cc502ee0018605026605f405d9279006e02d4b828eb48177609c05d964d08f5062e412881f2ce1062694981f71e460b7206dd7e1091a031c06d400f818e5f84542826305da567ca13973706d20d24246800f0312362c07e8235251e01bc06d4189ae6e0bb42b286910d8219b409983cd018e12d206dcd7f1611003e54297e10bc6031c2b2869105fa098c13282ed284e5cdc1b4834901ca03a406d86c10cda0f341e59241001e07cc93e8eb481b72a142f482ed2b3e5cdc1b48349091a1b5411a8189277a036a0c4c0e901ca0d240c0956d03e60214ca381c92e0a054cc458a4281b708d40728f4501b6005c0c48e271c42385c6e486d91449062606d968503121adc9a695ad1ba90626b6d98ab1aa9036e11a886d01b5031ebf085650d222a1417694272e6e0da4246983b0316031c22985e9066e13ec3368235027a21b40a880db9b923754b6d8bcc818f1a44b9b818909e20bb4acf8a853076268c32e84a92fc20bf4131942706d20d24246815108fe031c38283a509aa404443696b5143e005c68440c78aca084c0a886d5275a17dc11a813d10da036c063831681b70eb49d0994701b6156426a8de324ca3bb4c208a1889e35cdc0c4869105da1594c1d82fd150a098ca1383690692123427e866d0d921b0411a964902a211ac1d6808508f204f44368dd91bba000422f8b9c88d705443648afd08f204f44368317b03e000217ed73705da0c5c27784f109e60bf43488565294d0bf63659427062e60ec4d0850706921b144ee848d0baa531411a8151027a21b46f482fd17990c5e362836906925cdc23581a7075a2a14131942705ba045436786cb257a4e8439e848d0302362c176823512f601bc18b89370d221594bf0866d1afe12a41e5946918a2166cbb94c51891a0da41a486c52e6e362cc1e85ad087e0f3cab88ba896132f345d48b532c9628fa49bd7370d8a0da41a481a7075a04549d0848d0baa58aa235c34906d25cdca1386c51b161b2c3678a8504c60bb4acf848d13423144b7a818f1e8a490400e803321923574330893707460b749d08115267a103c22c850d08d61354261843d1dda28ba49bc34906d25cdca1386c51b16063c36582ed2b3e490400e8033219235743308a8504ca537c4d086cf091a0eb493995ef298a17545849295267a103c22c846b2c7e135449b919919e6340a584c50d1611362e9cc96d096132c244bd976510da362aa4dd49b294162be3059246aea71afcba98696a5a74b4c9a458a984024dbab16c38f2c5a1b7ab10c1452c4262563d087fd31292f7e3fe87a117be5d82c50c3493125625617d86552ebd624e17697ef0c4961f61ab942ab0c748ecc6d45d3a346174ac2fc6750ac5615e20d89eca227444c5bb58558cd6198cc4a4a6d94da0e4ac01c01b300542fe85f8554b0a71f1cc4c584d86960984a1458238d160ca26e9c6b7144a374a4f6c9ed00fd1e8e28d87a2916b19b494381311169605e398932f0b5e15fc2ea49e18d86278209dc209027663fac05c1c9038a04945035809886e631ac02c6c70d860b6c9af8bff05393c4604d80a108f13b5e7858f1109c23b5a6bdc01712d12f4e6bd8bd31ad560062fc980aa56b142430298532c1d4976a67866907f9451e44190948fe30d342858453256a1fc48a3866724b9245e2558916afaf146ca7b8f5cacbb19d4b2e57c9af6661349c546e78b32552a125d56904961b9abdcc381171d5ece240845d10cd5ebe19c9524ab6b025cada4b0f8e8e1f4c264848f161e421abd5d7eb250d35ee5e98d7aaedb07740ef970aad9b61fc82d96cd0c455d661e396a6ae7310f42aa849b30115c96b8589430a5e60528d4c25b0539469e59882d116e13bf677e91a9082e469a9cec0fb27395abe0e496af038d5c7698f80f726b93c7600e8f1cae3718344d256b1879a1162a7fd4ff16ed41fe15d89429d5b403c775816920fd27564ea96b108363ab2ab1c40d081603a4ab153698d164da286fced721c6106c86f56fba802478aab7c2a52add5b7ea0b954b0de1593eb278f10adab1b1c3628211038e076450156c78d1e0dd4b75958eaadf04ec99052378c6e) (q (ReplayFast.packedGroup 6 0x2be4053917b27f61cb2628c78b0ebd2be608b917702263be42068d091912165c0d0885502d240823fbc12d28850c562ce9187081a07540eb83148ccb19948c246e988ca60e4a05459d8b3a4412371d185085e45fa332c4352ba90c568bd83152121086e10d82388b3b03a42ce917d230a4c1c2a784d509a610cc4af459d81c203a40738bfd22ee039457e8f9902263be420686650cd634248c18e2d08ca167486986e32872559c0cb826904e240848a0805d27d51b8e07280e701d22bf47cc81131df203845fe9177081a19a4332866b1c5a084c848918502d2153c810929b024e1b8c134827104da45048ba821b23424a8c91c82668dc7460c23286e28b3b039407380e915fa3e648c1846501c22ff48bb81131df2165c41c872d230a1f242a7929b0f0213742ce4597881a19a4332866b01ce38b4134826d0b2d16769c591808b2f0cf48ba442ba8321664221440da30a33ec6bf8f99230610ac8bf840d1a1203a407380e11df244145fe91770b2e314437487f70b3a45f23fbc22901c203a4073910517fa45dc8c18c510b7a00ec68483b10fee1cc499787cf2ab216bc1ef862f0d0a5cf4a7e8e3e8fef038407480e717fa45dc2a7803b01fe20e4054826904da06548ba81ff2a8a493498346e9a2ee450469a936d2a8516762198381260d165e20680e101d2039c8828bfd22ee116c6bf8f992306103422f91812ef6039c71686370c5e46248c585e50bd2165c2ef866d0dd205ca224c63722ed10ae6c5840d230638b407487f7085a1674a0b440d81d238b42159105230a045c8bb844922fe314421686e7081a2be49484c51a3061fde31b91888893460c8c384a30892460407280e701d2460c8828afd1f32045c8bb8c5104da1fda628c0e501ce03a48828afd1f32044c77c86e39a121b8c41c4449a306441407280e701d22bf47cc81131df212141db918308be342422487e30f171c94aa7442ba30e10ac8bf8d7f1f324414089878b1a7246023c5c1131df2045c8bb8d652306121468480ff0f16129c3fa872f107209b4628478b822e45dc049806d2306121407f80e508b611942f4917d22ea0a8c6f393330f161cecaf881d1212265048694de7877e5454ad991409bb356fc8484dd58bd246026b2d18b1b1618bc8c14d5d8c5e462a69acef92f9e45023fbc62f0fed10ae8c3842b1a691fde628918a885710ac8c08d5d1b1510ae8c184851aca1fdc3fa87250fc21cbc2158d8ba2ee045c882442b9a12460c15382a322f645d46bf8f991b1645f4aa7842b1df1362e9c5940b09ba13840ca873521a53596684918301fe129c22f845d1f3245f408891770552359269acd351f3235fe08791049abb460c3178637231665948c44d35a306461c2428d0901fe03a40498d5d212201a40ea87df1a6935768c19187090a03fc88281131df2019c6ae903721b6434a6b2c63723160afc8c44d5d8076342407f94529a733be401d9183090a342422f93e69a6b1fcc253846522fa51e48c24d09a30a460c0748d091a6a462420f8d389a6b342420886e71a1203a48c58d351a7351e48be4d35a306108477c81150c5e45da684d7e719f7044c8824cef84d209b4119917498a317a48ba4c49a1a6436c8484c238ce253ca602cde70da92c8e2df85d296131a3cb77970a95ef114c1cc4a8b8c120e0c67e958903e607b432d98151e792a163ed83989503071c129948a94df196c79e478585ce1a6c777878510c529b635591ca931f060c259898e94d75db4101425d8c0e0d4c14f82990172097252ccf671ff1292e11a82db22a1290e5258a6b15ee04fc624493795662d1c09f8a3290ff2fe400c976690fb04c4bba487986ae05bcb0848338c9a193cacb47b7830a494a3cfc6750d7617ec9b7478584521f1c60146df8d8a1b0c1a980b331f23d7a0a1c143026e4d243cf87a10f561efc67d832e8287144405f83530286071a2f1c6732a25055e5e18bb10a36055c55d8a3b0a8a207c3fe95bb1749055e5e18bb102ae207c410881d101e216c9228f5d2ff21b7c3058bcb16ee181ca348445247a2eec2858f470bc5055e5e18bb10a361a0c0ab8467179a2e643c28f5d2ff2182c5e58003088a114c5dd84af298e18acb8c4785979a2ec443e885b2485178e9218bcc82af2f0c5d8851b02ae119c5cc415797862ec45d294f5179e146c288835302ae2ddc2f187fb248a1b7e7ae86df212a182c1ab932d16c9178e05f84ab25620f3ca4a945f177611147a044f3a84649e2278cb2f2b2a289a23dc7010aaa141c286850f0aae4b8c34586ad2b5e1b9caf083e5098608046778b6b31521afc1ab87c714da50ac5a18b81155e2e1452c8b5888d731fc63b84ad248621643fe880f25ce5df495843f38a3621e47ae43a59502128c54f436989f2254a1b2c4a107e50d8e1b18365209a42ea1b2c415083242b21b1d0b32162107c85443378cfa5b9caec431795160bf6812901484cb025ca16418989ba14d206dc49f0ab1031e6108d6e814b34e4b178d3a801f029400b8349001e0bf4a138369091a175411a806f0c0a031c711915b275a3d3437f9893002e198c33086792a3a1a5429a885922e620b43c28e3f17a5031e0529427046a01bc302848d001e175400b8349150a099417694df05fa0da406393ad1e9a036c18d83a50311062e5378a3a831317542ec40dba1b65cda063c0a500de) (ReplayFast.packedGroup 6 0x1d484340a9a3063be4084917f000e06540d881a11f32434c01d90710e421c8c3ad872f015254cc22d9181311626dc08d9091039a2c3c0bb912d230d033606692a51df103360a88007032a06c4a1c8f988183134c8c2402b800e14d43c89186802b4a948824007a306001c00a93d31df1005600a80ed220a02ac01581fd0aa24612015c007220a076c0159090802b03b40039105015638b414482b71df2030405580ed220a0ab414481fb03e2033406c8705071638b400382b7002a45fc134966105220a3c8bb907d1a690a2600393d3051244120f8c2ad01da001c88280ab1c5a07c415b8ef90526030698180c1204200740b4816721210a4e71680ab220a001c07682ad03e20adc77c81090e0a0e2c00a917f090601b4148966122820a2c1478292856f518cb2a8716855b001c9e99105015603b40fe828983b642440038ef9005705a401540ed800e441405581b1037240840768ef902d242440ed828904060ab48c381b9055a076c0b396c730d231cc0a28d3d17550ab60ed9381025e5b1cae18534852745dc3cc91748513001c88280ed1df2461408481a321a606dc0dc801522fe120c03680ab1c5a153c2a991870daa0744144917d00b64ce4238950f018a34d48bb828b0e4a5b148ba4289800e44140d190d3036240840768ef9230a153c8c381d10a8205a484881db007a0054bf3811f012a45fc1d88109090614649f39217054211743858afd230209b624c860f231503b69e98006802b001c9e98007220a0054015d3d12041005677c801522fa44140b49091230a076ca218033005610b48c480ed273e011a076d1051df205a484881db230a00548be87f7005610b48c48e2d03ce16a4023402ba1b6434c71681e708424a14a0e8b832302126c8c385050702138468a851b2f91005600391051c5a0ef49e8902102d242448c287f7084e079cbd292fb23164a443159188800f001c0769105285e0c6a003c01522fa44140158ef9000e076c78e8166808f18ac8c5402ba20a076c0b3801d0b2d001e2088007220a3e6407681db02ce00ac2ce801522fa02ac8c284332312005c0239181031a47a42da8bd10d6a513cae6404788be011a003d1052b7e40847cc90db21a6065c0ed8167023600548be80070467109c8c24007a8264a148c380072301063615e8499278103b68c280ab002a45f43a68ef9220a38b40c6909101da104421297e723120ef43fb840b03ce4a42076c0ed032a3e64055801522fa1d3477c803b22ee08cc8a093c726da649a119c0ed032a3e64055801522fa1d3477c803b22ee0414030954f0e461cbc99b8233014d063607681951f3202ac00a917d0e9a3be401d9177020a05a4810805f031a462421299270e461cbc9e39337014e4504119d17504d208ca0c6c18d22ee0afc6ae418d88663be47cc917f1ec6175c1df857f1eb64602076c0ab002a45f43a68ef922ee18bc31b918b23120afcbf39185086603b4848816924ea4082076c433136e290c81040478076649c391872f020a02a49f381950a8207f200ac0ab002a1044210808f1df100567cc8465079e441400a804704da03b4a17818d26b909b6882859d1df2019c2328105012638b4a17917b04da09a4a2c87370e5e1fe443385412e3a0e9c1d08289274e072c0ed873b21220ab40b48283204206d436a4289a20a0e841d3826928b21cb48bd859d1c5a07b46888289055a0ad4141918b0daa11dc6868499034e40848c3918123ae434a144d17b020a024c3ef81d3039e3122136d105285e45ec2ce8ef900ce041404980ab04da0654a05872d0f920b749cc82a1056e1f7c14481d3039e461cab0909121a64604095834684db4414a17917b0b3a3be40338465020a024c055826d0fea1fcc3f082dd05421f7c14481d3039e461cab0909121a60bdc8c0426d90ce150468c418da2f6027404f80a13236434c8ba8475065a25ca023c0151df245dc7cc804708ca1cc43f188390c5e09b48c591750bd20ecc8c040478f163be200acf9908ca011c2cb801b003a014c8a087d1231215c40c686e322ee550c3ba8731002a0a4a371c6e308ca011c88283ef07625e141ef91e90f9a34343e991872ab2132457cd44321211f46055808f087246122cec487090a462c68691868b2f02ac938440d88ca1f4210dd3d31f31063604780aba20a16748c3840d01d203940738afd022e3e648bb821b20422be43af80ab04d209b42cb917521a607441128267032e047c9f640ab95f21cc407280e701d22bf47cc81131df200ec0c6918301fe5164bf680ab22fa460422d95fe95f3086c81080e501ce03a457e8f9902263be42068d090e4a41c40b487f72121086e0c6859d230e10347a190d303a22be410d80e501ce03a457e8f990126044c77c803b022e45dc8c1859d230e121468491412a9e5fc4138872305520a8c397918b22ea5fb46ea4af9822e45dc07280e701d22bf47cc81131df234248c1805d00be45048be954f04e20c569b69458831b1674206866b2306137418a818d21a613fc36786d30a1235fc7cc8197220a408408b917715f2017402f9141053e45f4138846516592be620684dd062a06348698d7f1f32065c810812727e9063618a8195081a039409882ed03190c568c1859d230e103468480ff1afe3e6404991050226045c77c917700ce00ec18a87f72122314498690d30b2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d44657407f8cfa20642c7407d9882333cba88a6480eb02e414d406d8a1a5c0202ac2d11681012e03a804b00da25b402a40759f1601d4168804b0bf201b402a8b3100fa5154a84407da48621643fe82d100fa2cb42048b2e80fb17e432283cf257101d603a804b00aa01b45a4979b166101d616d807d00ea104402a806d009617e433f947f27c2121c16d83292376175421c8433085a15fc77f91b1236600fc1d8877d07f501d603682db0bb601d203ec329236d01d619491ba8097444c02a806d0d36218c3e3804b07263e2a025d113046a012a036c01700ab5d5411a94c300970b6c194914a808f2bd4021c52913fa0b24867402b8dfe0b741bc9860802b1bfcb5440138da21b0c7e095ec8013039c15e990e800f461400a80131df200240219181000e109c8c1804b22f9005606080d90011004e8c281f10013461401591050012010c8c080152042001c0559443002604bc9e790d3230e14142708a1c8057441400481db0086460400a9021000e06540238ef9007a4614a218055002604bc869802b0a9e461c8c197e703a2138408484c08057441405582032d8e361c0154047a20a021c004d17f220a02ac848806d008e13248c39185279e06549e980091f31011e0238043230245fc1db848900ea424400a9021000e058203ad6650e9101b677c80472fce0054810803d008646048bf83b70912001c8c1810913b201fa025d8f70e421f24ab04047a122460c22d80432302441422f845d1f3245f402d947521a6011c0848ef901124612023c01520424414003918501123be4bf3803d00fe01d43904043a20a010c8be91850142001c055918300963be4084805500da45fc24a89ff250a10b48c4807d2122011c07e81cb2629011e0558007014246148c1804b00da45fc24a89ff250a10b48c4807d2122010c8be8ef931ee1c9407b91831df2042403380ab008e45ec0e980830b3a2ffcca29174810746242249182808f46248c182c9008d01f6a2181fd1422520c26793fd14d65f0a036c007008645f40258ef931ee1c843e987250212019c8c280ab0b5e01b4848801303b6434c04a807d03a2073c8c3917b092e1f6c1c2930680fb120c05080ab0fae0a8413680fc80db120c8c28055000e010c8be804b1df263dc39087470e4a042403380ab210e461c2a787810fb6434c1508095039a1f5a02ac0152042046c08e8af88097086c00a90210096434c0cb800880974614009909106ee461c0ea8015204204740348093008645f402580070156460c0828055090a45fc24a928518ea104421782a1260a020a02ac4130906421c26487510fba5082021d185002a4084003846f1f3205dc8bf9183001204140cb910521a6022477c97e713da1c840099091161e0ddc8c340138256510a004c00700260154030808b1df200248bb8cef00f90026045801301da09a400484112fce0ef49d084068013022c07682691df2004c02a8061002a4084036811f21a6027408e90910012046c8c181050086001c05580a920e2116c22f872523020efc67583690432461c8ba8485220a0634a23918b22f6075c132408b80260154030808a80ab004c0668055011702ac0458435230903360a780cd01db3be400a902100da0474848811f21a6078408d80130146001c42a84112fce0ef4205840728861a449d0939d2ee63ccc1a996ce80db01b48c240cd84d2028c055814f2a924e5a036d183020a00548108043000e01b477c80cd230254ccb2b8730819b01b477c80132306041400a90210086028c003817722fe5f9cc2b80a90e42116c3a39105094603348c3908721224f0ca2140cd802a001c08280a302ee45fcc2b872b0ff2120c1df80a10a9e03b43c080cc80db5024009d1830146001c8be80130822104c8bf928508ea0364bf94013a30645f4a0587310e8a001ca1c8ef9002a40840218e2f230a004c25b814b029201b48bf81f1885e0364269406da8161cc43e7932f0e5a1194049806d076255642d783df0e121a1411585bf0bf20ba4934414b802a408408e811f1891004ea0587310e8a0414021840d0026052a066c4dd019a434a0bbc4272509053e77c9141000e616c8bb40cd802a40840cb811f0e421c8c3ad872f02ee00548108197015607440e7918722f6125c6238b7f0199036606c9183077a08ccbd2918b080e126c07d80ab1c5a18bc8bb814f07ca143415794a2829f0ef402d952307ce143438a82e081b315048c1800722fa46140a7823d1df207c48c09285085a036424291870a9e441206cd189000e460c77c98f70e561fe42a081f12302219c31b845b22ee036429c423d81f202accb3414fa30a45f42a091830156053c77c842f011d053e00380ab03e24604050928513fe10b40a7918883fb005c51f41f1b1ee4e54bd9414f8c5649e48c540ed892e254cb00845b1f32041425340d98a564d7a00ac151002a3e640d89104802b005488240cda2ea4cdc8bb4015802a06540d090d31bb201d48c18ef90202001c39687212a6641c48c08411250a5f9a03ac0072635005600a866522f9005603a8101002a3be203ac19500ea15040559185019a08f4c69918322fe104424186e8819b06540038ef92872460a054d071020250da041cef9000e020a03ad185220a460c0608411000e02ac066917d00be10d42138ef922fe02a49e7814f24de461c08d90910992) (ReplayFast.packedGroup 6 0x28ca1c1d81d2ad628d207aca3b01b228c42ff8a291466355c2f140d981b228b407a8a3f1476005c34d88630f8e28a4bcd8a27070633c4601438381ea28fc51d8017145252ec2fc8b9a81eb03645168a3b0ce219dc1c18a390a1a1c0407a8a410d6e0f4c9ee8a2b30a659aa1e9c0f514821adc1c18a390e0219dc5148a3b0ce2289c0c58601238a1c4c51592c10e7a52ec17f40f5870628e43808677145228ec07a83d3141903d61c18a39008628dc28686870e0219dc514859d27ba28ac07a8a328b3b0e0c51c8043146e1ae406c8a2d145216d451d4383870603645168a291476290435b859d0b6b0afc513459d81b216722d4d87d071d167652086b7145a28ec33885f926de0d5c1ad942b14550e0e33b8a2914761bec1c183d38e7a53d45158a27031616a21c1ca29147628341c18a2b0d760b9c2fc8a29123e28ca1c1ca2914760e0c2ce86b90c9e28dc3098c39144e0f4c51e459d81b228b451d867111250e0e2fc8a3a81b3223c1c18a3f0b3a290406c83a7144d03661c18a3f0b3a29042da8a2b0cee03644d045b5945228ec11685a98c0247122cec383147e28ec2d48a2703161804514848d0b3916a61c18a3f293228dc1a7860901b228340368a33297628e42568517145212345268a2a870728ec00b8383251629021c1c0171476003cbf08a2b147a1aec53a40d9945228ec62a8a3f002e0364bcd8a2681b3315451f800f1456005c514888f070629049a6987325d62164114813701b10e0e37f83831bf60dd497681ed0c3a40fa2ced1c5145515d62de85c9112e0802071c4af0a422114b17887b105a203c07185748b2f1b0c446821083e307640f8407586a601d2035c06b2b69163e30391a88ad310442e244778cc211da2adc0431a1d154e2b486208a930734986452b8fe21342294c3532a0514660f197ae800b185c00244c18d6e22e2106c683041912de333940e89131adc38f44778cb657ca235c3032fdd117e2fe94a4880315ac200445d8aca1772206c061130903d60a384ad02e2293407a833087eb133c93643b7827e0662100cb43145e08045ac8b832c462e02100ca2f17060edc2468b6b07ea0d5c1bf8b8f040258b45c34201876e2d0c206834d17060804c4385f72e7e2e021fac2ed081a229c4578b8502de5ee45c183f5151a2e1a1facb830a4210341a683b7310e17dc1fa8b80889b051447f440d945e2e045c18aaf028211245b58381171e0804add8afb100a1f1c3b7989907260e3c0cc819f16b20d5c0b78273081911261db8b4317022e0c5179623091a2d62206d61116550fee2fd83df8cde5d4a1dbcb8907022e3c5c6969725150ece01f85492c090e9e19395b6874305c485094d686ef455477b43478146278218cc37f05da5edc2ad97a085fb17e469742158d721afc3da86493146535c2918215262d0b7e36386c505bd0bde33a85fd10a10afe300867530350ade2fe8e4e855f0b445be42ad9de20c248944293a0c610848294289abce631c23e4275ab2a193cb9f426d89565b92132d03d0d56417a11ecde52d4508ce52b8ba2845718342e197a8844310648064011a0aa00447fd421b84420bf42e48a1e8087010c29486fd1219010e02197be808f35b47fa4043808e010c2ea41fd820a1ba2023d7c70d1e23340fe861b008d07f602197c70a521bf4b9495511226141c0fd8cff022e044c08781fd0bd24e4c02541fd8a521bf4b9485072aa233fc4c497c70d1e242c48986cd06aa5d641e685e9052a20fcb3c84d680871a3c021890b2cfe5f1c29486fd2e52554448988cd0a0e19dc26797e519ea186cc0a883f008e2dfc57e8113131233fc33685e90bbe12ccb8081fd07ca36420fec6ab1aea557c14a835483e3068cae041d594262b420e8c275033d073e1a794e683975ddc1bf82ed1d9a04bc5844197864e06366fd97e10df60dd4b63882930f105de28693dc82c3051c2f1414f85da498a0a5c36d2c4d0526b6d8bce8257530c8ad411f86321d3a08ed27902bd033633a95b081571adc33997228153107c75e4087abce602a015d3a10055020e2fc85fd00fa2f9403e8b69010601f42fc8c6b191e52d442c87fd010e287c9738c76810f52d442c880f0ffa19ec0438af718fd021e34c84ad2f45020e03e85f90bfa2f944e385f900fa31ac5b480830bfa2f940a880bf08d605444c793ae810717e403e8c6b149e020c56e93d918ed020e2fc807d16d2258c63585fd17ca17dc2888353017e541c0e381d90106021c6208a8b2d4a23c2043c5fd0bf22f944b18b69002e1a6c430886310461f1c1c986350a96321c572883f08d5020e05f835313762fec8d4811717fe2a14c0a844d32fe49ec37f820280fb17e4054807d0156271c041407d815217e4043807d0106033409b8a1f01da2a8cba88d5481db255ca5a822910b203663d6808a80fb02a42fc808701b2355433d94b510c61f1c0768a1f2d32003c176822918d201f2076c5f9010e02a413095c5059a0e4c007807c81b35d44b798aa3026e287c30994b5152e216425687fd101e330c25c40ab8bf2033409b80ab143d033600b8ed48157021c05482e70bf202ac11482f90f52218c060c0170d3502aea83851106a656ac04589bb0f5e1eb4166885b0f7e0e4c967807d0cf23d42054c5f90bfa291cba88c0c811714441a980bf15022fea043c5fb0bf23a4497c408394b6)) (q (ReplayFast.packedGroup 6 0x2b8c63892433086216435c86bb0ffa321461b840909a2318a3ccc6012bf10d1ec1a85c7068d1a6e31c98330a850d1e34d8859189a1f243c787990c0219149a783cf0d72190c3e88c31187e1f5c62d868f26b6094c666834708bd1f5e4ac8c668fa318049a786430c8a0f3c3cc92b90fa230ec4ac8c3c8fa31a6c3e6c8630f8e59ca3e4c7910c021f243228d7b079e08a495c813c8f9361ac56d4799802e1a6c6fd860b0f32005cbcd885910be1c6c00786011d4a216c33786450e2631341e79653257230aa3ccd83516991e4600b86012f361e4432283cf002e08a40ca813d269e1ae495c8b4a8f23005c30089688f1737746e6862f1bd51626815909702d23bfa1b9c58902750dc61b883728f1317f45f245ef803617ba3bed37b053d1dd601a856c8bdf00b43a2456d8c0e15b412f85ee8ea300dc179983e8e934464891857121fd1d1636782392ed517be2f796130be50c6618c86f28e774b441738b668e6f0e0c0c5472582a2053444590428e3f374436a41b9837244fa38bd81728b11c5610b90788e2310c4b04470b887a3c1a378c6f1282110a621494108e13077cb7646f78cee1a1cbac46f1893650642e8884c8dd305449e992a530151b8e68f8651109d1b868b49163082645b235aceed01b119962b285990a7217b2313c627318e558c4fa462790764bec6794621a7a64f7c14f45bbad4a4d620abc157179d15f633a972e89c70f6c2be884e88db17f413a44519ad632d41ad8cd687eb2dfc89c43558d2216ea164d05d1d823b6a0fcc68f06965e841bf979f2e5207946a186f281631a3c286841108b61bf402185410d3207e432f8669042602c437a86f12a72156428c942f06020b24a6285d521ce46ec85291f323fa5a7c0858069090a001c25382a5206e1fca058c1f90a1a1bf41aa92dd07ea043c17782f10c0a54f405892fe87eb07e4334850d0a5a1a64021887f06aa1bf496e83f508a250d44ff87db087a11b4b3a4451a7a66024a9e43f5a7e64f4c089874d2b925c821aac50d03f2197c267854f298a17548918329060233f4c508451249e18149d98ae483f314340fc86d11e221b3434c86fd008618841fa8897099e611ca9c85bd0cca0e7c289852d2dfa0f3c1f186b51ea60d54b4f98291442287c22285f92566189c415883506ae0c241bf92c50f8e064409a84a9071e284c2718c3e8d6b14343688f110f4a07d41c2972486ab18841fa81f9308e0e7c28686d1099e1994b7e83e3079e54e429685130dfa1b34bac8f110d32578420880430e2207ec7a980ff2d3e60a422286270dde0c241bf819106aa04d483584a904722b8435a9035205a3ae4456901e8d6b1ad480d8ec30766408a35ac62f11ca37b45de921f1775189e4a183250bca084a310c6fd03f21b34bac86d1298a17543108627079e1ad48218329073e404a35ac86d1442287c0418ece8c4f08149e998368c431b343688353257a012a0fcd5cb0c42143437e81f90a5a53142ea86f50ab24dfc73441f98a1a1b2478886210c4e1a6435a94c50baa39a419481f91c191ad637e80fd298a175473483292b1e0dd46fd854f1a251a6637e852f2ff62c4a313c50d0dfa4b742aa852d0c4e1b2433285d527e519969e981130e9a0812313c50d0dfa155429692dd2eb217549f981132e41188633b95ca8c2f2aec55589451579183e7de8029165917162cc94112d8116d615e907e88933bc406c410583420542080c1010212041475341019dd604047c443f9a0f63b9c0b4900a84f30f64b4440eb828a178a063d34516c5012628d86b70092340436b8541018e012425181950f123822063c0490946146c7494049a44a11240ca8049018e53e407585b50b8903ae30286d70d6e1504284845325724ad41e78667293e54bca4c8ce319a217e4bee40c7a9f2012406385d10d12112430294230aca065419586b70c1e114c075967d07f224ec95c860b04a616dc2138f5d0d5a59a443d870301461e3c660952917ee444c13c460f8092031c2e886890aca183c0b886f726962044305880b0b620fbcadc460f8ba2146c35b92272a16336a063c51b0d6e031c660881f0a86170e2528200818f012406386d70a8214d428d8b89094a1f942a1835b103e203c37b8cdb064e47c22dad2250d6e203c66086f71aed031e0248677089218140ca86d70a82142422980c7256a19a43308f4e818f114c28486770c0a159434485c3192101262248605244a012436b854117a2159406385b50a12114c648865d0cc6170e3358f4e818f1124912804917a2065428d8683018e16d62e280490d6e203c66086f71af1031e30294232cfa03ac30596b7018d11262da8449244a170c28d86b72a1634cc2eec5d1244d170e35b85c3212a331c66085c5903e5e4a2e1c6b710f6220c66087c73132331a224c44929f2170a224c4490a361adc2528543103e1e8466098c518b9170e6638cc5301e19c4252956a8b6b01249f780ab1a4d012628d86b70092189a0f8c1f1034647621ebc68930910f4e28b86e0870724dc0a08145155103d650f841107ae0f645388b03027e315a06cc3d31476036451885ff0ce203d4520868b0b6a15d41c18a388b6b03d45208a3b01b228c42ff8a331aae57f207ac3d30df619dc07a8a3b01b228c42ff8a331aae52ecbab857b146e062c285859d86a6539a1e9ca3b01b228c451f85c715fe) (q (ReplayFast.packedGroup 6 0x9a406580d101a6035404a8099012e097414380e3051626644d789e516c617eca6b82150f661904a4b428b812a026404980970fae1f9ca5887f313190a1e4fc82e31371038e071925284bb038c22e80bf012a025c3db84b1051615b486c90e9050e0a0416098b704b915b604a8097094626e44b894d70f6a220c84a89aa851702fc14584a3096726e41ad897085170d4c33b80950132025c87890d905160a042f4962521ba43f431690e30d4e43ea258c095012e26344b785fb1a8e252a22ec0e3017202fc33b89af0bf61edc28589f908ba1adc4cc8091012a025c5b194d70f6a220cc37891508ae159452c8095012e097c6fc86be88bb26640488095013237f42818501096612c428987510c922d8a071c7ef0d861bec071856d02fe060c05980b908ba17b42f9825f0032231a2b6c0e30fde1bec0d180bf04d2025404c8093012e15b433c87d70fce52c44c689b90fe725c44d692c929ad1f5e04a80970f561f5c4ca89ef29ae25fa3ebc7ab258a025404c8097298213a4a5b898a8cf3032c06880d301aa025404c8999135e27e44f28b630bf6381c10a456d81c61fbc37d86c3017206042b5c45d07f90b8e04a8099012627bc4f194b1291a4daa071c2e30fde1bec96580b90cee038c27d88c70d164a1a071c56b0fde1bec17180b3017202fc04c809321ee15b407189b914020edea588671076d038e04a80e31336260c4f389db06b660aa071c539050e1bec96586c30cee025c07189150d121594a5488b50fe61744b6c40e384521a0404a80970fae038c28d898d108225c22b6c0b3017202440be8181023a3a0c9fb942a81c70264049855f2a220f6c4de80e3137d15ae3f786fb05c60a1c96586c3016602e405f82690cee032c06880d301aa024404a8999135e27e417e89f10ce215ac4f2821516c605f408e891501c6275a2b5c999012a025cc34818509f6231c90a8b63250e182c33c8f1485c71fbc37d86c301220f1417144f393f20bf44f88b630d6e19c4a7843c5816602e405f87b702fa06041309555023a1dd422e94b885c702443f786fb25961b0c05980b9017e0d4c1e284f30df61b0c019840108ae0efc97a82e305025b64352862108790f163f781a329c615b4019856b08ae0f1497a82e30bd21fdcaf385d70ff323bc10047f7adc21a9c352911e85c74d7c171456d81221fbc37d92cb0d8602e405f84f38fee0b8c27988c7273a1162279c0b3017e15b4835817f08aa13cc93047f7834606bc05c83530cee097c2f58037249221f23f9d5e709a63bf468191ae8fdf06bc33b859c8fc70cd436a419d9d9606723ebc9db12fa26ac4de83db1289067602c87ef069a23f40ce894b124e251c35d86730126025c22f85fd249506763eb814509ee067449547d78126025c44d889111321fac3d881c108bd06760498097028a09ec27b898280b3016448e819d12aa228c3f988cb027e13dc3eb419d91ce06743f187f311111f8e0ce814509ee1f8c3f9c3510fdf0cd4c43419d833a1da496087ff0fde051cb1c47ef945256ec4ad419d812a024ca50819d028228a2376d4a112cd0d26303826120950bcea4089c880b3016417983490dda22ca3f0c7eb12cd1bb61798059069227a44b389c906df0514a5e434986de1bb44aa8349102e1ed43f587d7891a25da376d4bd0dda28a40a088bf0fae31544a847d78132025496389608ddb026404a9481102e1ed440987ed10221ffca5e87030cee024cbf181470fd62264444873d2962227a1b7c36f13a513dea6887ea86df22a44ae89bf2c4612344bf4349812a0264a40923d13790bce02c89f313ca275c2578095013213a45a688170f6a1fac2468b6280b30d2402c848d0e0619dc179898b0d6e0dbc4bb8947012a024ca74833530da230a1b7c5fd0bf624aca4c897085e71c0c33b82f3066a61b447380950126025c3f587b10f661fb43b694a111aa534c6a385fd0fc10bce5d188e70fd61ec43f694d30fd61eac35d8095012e26a46a38c23293217f449f4047922a024c04b804706de3e5c7cd85e90b023e8a023c91505e6024c04b8fb30bd2011a1b7c0930b0616147f185e91f550bce04c8093280e3e7202cc96706de23641a48a0913e61adc04884f72472061429589b529a61fbc17b894104c25594a678f3500b20bca27bc9fb12ce0d244c387eb0f56282435b8c22876f1fbcabf436f86de259a1d3c15f12290dbe1a48a090d6e0254049836f074e53a44e443a78bfa25021b7c34914121adc4e4809501265284a7487650f561fac4c38613136a17fc4fd4349812a024c48483a712ce0d244c387eb0f661db41b788d9294227221b7c9670692261c3f587b10fda070404980970a1627eca5f89411516534c4da43498dfe0d241b784f713be0edc46c818530ba1bb41a185e90de50ede4b38095012627240a392cd29410e9e47383a704d21f5c45b83b702a2123404b8739064e5b1c49d90268fe3166cc3c43b78fae22dc04a80930fd61ecc3b694a1076e228a3f1c48d11850e9e19a83a68fc32324a4c88ba874f19dc37f809130da1f841d388ba8fc3025404987e3033a1f843b447e3827e051c45147e18ffe4b0404882fb0caa12ec1d389328fbf4b9c4be47d78cee1bfc1a887d1866a58923e4c69300951e4612e825b016614cca9044d186a6142c12e966f118d0d1e300979d068e1e643c8860118f6) (ReplayFast.packedGroup 6 0x24400e8033089e0df40c08091012a0264be686c50a22035cb5880fd1eee043c86540d783020074074987f2bee06fa069c68b3125011e006813701ad002e01382ed0d16038c1a686770126025c1a2971f067e06b4183800b03524cc47d786a90d561cf4b5885392c06011a005c00d046a009c1a682ed067e06b4184971f068a002c0698093012e068c0008f611f1a080c98f8a031f4a3aac0b4815c8407024c04b8f7e834706bc0d193d30cee0cd436a86a90d6906b6176834d068a024c04b8fa70346025c8854193828a2e8a071c027069a19dc12b8027001a14ac47988a706ae238447388f9124619d4301928881af024c04b88e111ce09ec487402781ae009c04a809711da248ca6b835b0f5a1efc1c740d7801a24b44b78095012e038a068c89105a2226a013c0272fa2034406b970b2d82599c2f48387012a025c79a8afd2181035e0688027001a025404b80d71e6a430408798b10fb5038e4a585fd1a8d035ebe886870cee17a44a181eb2d7e4202068c0270d0e003433b80d10bd25b044a18f252101034601380d70f021a1c33b8093012e5c2cb6081e32d1a3e9c18085e50cd9009e37d800d0cee009c06880e3001a025404c809721ae0b040c98335044d064e04c8095012e435c00680e32576089449d90d50c2a438487989150df61a1c33b809501325d6435590ef0b0a43d2071c00d004e1bec33b80950132025c4a180e321ae178432b90ca81c7003401380d78df619dc068c1ad035e1f8a013c6870cee026404980971f5a3ddc013970b128636e42f085e71e51009e37d86870126026404b8fad1eee19dc95d9081044a3c947f3966d1f865d641848fdb1ed21324481400d8cee0264049809701a2035c013828701c63eb47bb800d2e165b04c4e851902661baa006c25f01a2038c7bb80930132025c7d68027001a3f34c48839c801b0264071809301a200347f580d7004e0a1c14e8fe6801b0344049809901c6009c7bb93531f9a097c06b81931ed20a1c7f3820309923f6c7f294791fa6090c0068bd28487024c04c809726463eb2006c0930132025c7d6800d01aa15fc2d685991f3a3fa42b882431f224c64aa387211f7251ac7588f8700a6044ca1f425f81ae009c06880e3050e2b0c049809901f63ddc0c98f691fce5c1c7e6825f093a118c7ed425f8132024c7f3829d1fd5038e01380d70cee038c07d80f92fa212641c4828b04be5494b4685eb2ee9038e143802701ae034433b80e31e6a0a2c171868729ea5c2c28c96b085c70d4c79a82e30126025c9a98fa9096257149af84568963025c0498f3503263d847d885391f56118e264820288af4bd4019812526ba541c22c42e3857a4e4a145c0d11e6a0a1c01383532d820a2c9b393928517024c06880971f6a0a1cb608fb1004e035c14e8fa881c71a2c143802701ae17a4b60867701c652cc12f95252d1a571a12fc2872d82009c06b80d1012a024c7bd8f7d053a3dd2071c287004e17a4b6080d106a6025404980e30a2262cc1458f7b1efa071c7ba86d9026e097a145c3532d0e41ac068809103b205ec75a803700ba426a071c2872d82009c06b80d10cee024c29c95ff08b25ac401982e30326627422b8203096236f47b68fdf1fae131414580e313310a2e04c87d7103a150c14589b913de118c47244b18406024c14e8fe309923dba22bc0931f9e3f2c7b284c913ae278c28b89d285c70a1cb60802701ae034404a80931ef63df414e8f7506023dca14ec6d9040627e428a89ee850f035c06880950126025c14381e503d63ddc7b885e9128614d2143c0d7004e0344c0692830cee3ddc97a95251b7200c433685370126026407d849f093615941438914804f034404a8093012e53bc14e86770e7a03440498097004e0cec7d386a91f5d009e013818101a20a741a986770e7a18147938a7328ee017c2cb429d853a035c068867705c6098479a851908ae1a2cb58445781a2024c04b987f1efd0b8e06880d7053a3b1c99685e530c50a7606880930132025c1308fac850f51941288f9c81af1edc06b425f931613dc4b540d795ee0d4c33b80d704af1bec3e840d78a1603441a980950126025c258825701ae3dc4c598f750966025404984a31ef1095e04a809709e5038e4fc835b16c5035e30381830a16034407194db01ae199cc3b85eb04ad035e07194db01d219dc285859d0c0e060c06883530122024c06b987708ae095c12f85e9006e0a1ca2d805100be134414e868929d619b41818f80853b181c4ff937905390a1e22b80d10a16181c12b85e901d219dc2ce835301265abc36f96d52b660a1c4ff96b9053b011c352843d0bad0a1e33b868929d619b41818fc51f9218bc7db425786a60a7414d93592d5d035e1a980d102fe181c88a850b0132024c331866b09f63f347f385ed267a080c26d857f0cee032c06b80d301aa02640498f6909923f6c7f28f570b5a10bc2088f9d2fee3ac2101c99313c60d6c4be40e3830605fc28580d106a6080c0e493590c0e0a7c2c782e081a30d4c33b80d10df61f4407180bf050e025404b845d05c626b44bf825712b90b8e04a80990d720b8ca40445d812a025c4d4897704ae2552171c671102a0b8cbc6895085c7205c3da88150ce21facbc68970850f038c04a80991306279c4b087eb0f662054a4089c484bb1fac4b5421592de1fac4a540d1817e)))) (q (q (ReplayFast.packedGroup 6 0x1e3c071809101ad009e33f89e2801b1eb406880e3004e26a406589770c26009c06880e310c61f1c4df8955101e1e8404a8099001a08a417c865509d1009e06880e310c61f1c40787a10ece025404c8093012e52040ae82290336009c023804929420bfc130834b11a604dcbbc80bf2b8a541c9338fa6804f08a430980590c26114c3d687a1105a002c17c802700da194ca2f80171cdd066e04c8095101e52043d68767012626b44a887eb294225c43db88c882bb026404a880f29021eb4005815d027a26b43db89710fd625420aec15d001b003458b804882bb114c30980590732009a02cc05912c1038e47e80e30f1e024c04b815d297e239a0aec92f124e026404a880f290224e43d6876701261faca50892b0a5622ea071c78f01af0034049809701c503463c7800d0126025c06880d701c7117c49f40d78132025440789c52902116c3d680e30452035a071c00b027a279c3db806c81af258400580170f420be432783fa81a31fa4048845b0016005c0688955139e5e6c22e89c71265034600580172f890036005800d0181032e3f589548123026404985ff29b1009e3d68767012a024c3f5802680db25843f589828093203c3d680950132011c03687eb009101b640787ad12ee1fac0234049a90225fa023c0950132011a013d4a1118500360068859004e1eb4007804900b3591c4a340498fd623b2013c8590f5a25843f5800f130500364a58027125a17f40498097001a21643c791aa804f009c00589c72856267c1ab92470c1618341d34027801a21643d68214801b002c00b86950cfe264a005c00d00da0164006800b0ed21ffc4a589912d92264a006c027001a2382023c95d29022552013c093012e0b4422f81c10f860e4a005c00b116d003604a809900921d9496287ab008e0034013895d0fd6271c4bf4049804e002c04a80930092234c4ae94a1137d01b60058059012a024c46280cb1295012600580950126066c45f88cb06de2222023d48109d212bc4de400d804e002c04a8099012600344f7804911b90036023800d0122009c5d189e5012a02640499481102e1dbca508b4c801b02440138059012a0264049800d132a01b4a4088170ede52844a5406d80b22642006c091004e43dc00680d7137a003406b80950132025c3399481095a205c96283a10ede0344b47806c801b00343038701004e025404989bf01c614344d685fb29d22572071c027001a19dca55897f12ba051c27b40d7812a02642578093101901b6303800d012a024c03680d72942254206bc607001a01b44d440d1869625f2048c00b008e2354013800b11a6034440a809081a3025404c84eb11a10246005800d0c0e009c469809501321ecc048834b00da232446592c711ad011e013800b00b2025404c8047118a237446994c1102e1f1c3da85a90121011e01380950132024c02389ef0093203425789e2808f009c02c8047290a1d943b687c50b521f5a023c02700b2025404c809312962654a6088170ede032a013c027009225ac024800d0016016402188bf12962d34a42876d0f8a52740234049804e012406b94850ed2273c3ff814725ce278a024c0d7009203444bb9485028e1da43ff87de81a30cd400686fb0cee0d2c06840d78092009c00686770016237446186fb06960cd4068d4ab2f4213bcb94404980161aec02488bf0cea1fac3da88cb0d7e1fac3d787ff0016025404b96cb11a24ac42b988d68093012404a809301a2010c5a680d71745034601380950126273c06887b30eda52844b540d1804e0972024c027001a025404b94850eca1eac3f5833306ae25ac023d4850ede209cb8585130a89009e0058059008e034446280270c2625bc0248992804f034402c80470d6e2634a6985fb0fda009a06bd49b0fd5034604a8097008e0344a4287650f56535c3b587ed0ede1adc04c8093296203544d8861313050356338966a81a3011c35b800b0132024c068861311920edc46b40d18016011c461809111a21ed48a340478c0e003433b800b00b202540498047118a26643808507295625bc4a587eb0f661db4065d4a11321011e30386b7001a011c1a58613019626bc4f885ff0ce2026404987cb0fda11a41ed8ba28197141cb80404791da011c00588b7012a025ca6b87b30eda0d6c04987192942228a023c095012e535c3da888330de24543d887ed001a2424c25895b129e1a0c0238f1525422542048c00b00b2025404b88c329ae2312023c099012652ba013c3ed1295003602c899d001623640498097001a250422f87950eda5212006c047001a17e44fd400d804e0264049800d0ed61d943b787ed0f561afc3f086b7130e28243098043136a52c44f9400d8016236404a80930019011e33a8966804f27a44e4800b11b2025404986ed012a02643b292c505e5003637689c88017247402c819d01c6009c33b868b05da002c048800d079a035a006c027008e0cd41a686770132024c0068fc31f0e069c36a86a91fc900360138047066a038c006834d0cee06bc36a86fb21ee578406588e711fa353c85540cb812e22440c580d1148e09da023c0470016009c17680cb01aa025404c88af02ba3ffc7bb90e1060e0c249bb93d321aa41bc86894411db505760488677004e0bb434583cd01c6002c06bc5eb0475024619a8047004e002c13182ed0d16038c006834d0cee) (ReplayFast.packedGroup 6 0x58c21d4c0c110b220b400b83471a3e2fa21cfcbef05a2326a1cec1a90182217c38d88590f42005c5d1839d0d721aec3278cad12f230b465182f92c6208a4166833505330d4c14c879101b90e7606088590cde20942fd85f91a450706252869a835306a40f683530382143cad541c1938e554402181c115c907b600c87c88353020c0608859008619bc0d488250d72057463f41a98352005c06088590dfa010c33781ed0c1657ec1bf8bec851b594c41241ed8032216442f871b0cde1b5c4128f490d7201f41ec863b2fea2dba0d4c043002e030442c89c7035207b409e822913660a320f6cae501d2010c0d48775027a1bf434786070d2648ec11c95b308b2014cb1485d503d90d3e2b08d1d04fa285a0d4d24f0c0e2b9405b82050032010c06088590ffa005c349834f06ae25940d486fd25ba067426b41a980861bf400b8019249e2b9405b868f018221643fe8607040a5544073927b077e0d3c1ab86f30dea17a42f2896501d22ff414d81a90d9a01841098c532cbd0d3e1e795e516de332c25c428d8cde209419996528493143c2ce422780fa307466f84a505a247920f9c3e5039f089c4774197994e617c62e412b9a2e0802063d7e1018d02568a280951f1e3eda063c197018e07cca6283750492006437f83a91cd204ac34781cf0bde3d42124c019069e04ae11a812a83e7065c2ea40c7832e17546fd861d0c36563c0ef8afd0d1e0e7c1d186ff018e08d4ac0923b2d4a4eec303877d006e01840f6d6a7306d031e30e861b032e563c0ef8afd298a0e7c1d1801901ba60bca6198151f2a07ccc0f405982a203641c1861e80575a94037401988560d4402c86ff0d1e4bb41ba958f1bf6006446081f72526003caa884631a2200ac7d0401988560d440638019005a006c3a295aa8033031c215958f049207b46fd81f3003201643498d0d076a57142ea806f08d248ec9ef95b308864ab4c1b4249818e10ac6fd958f06ea4bb4347835100b21bfcac8824908c640fc0f2929900de5a949ac828d0739031e0608861104621643d0958f0a26003c2a280c6805714441a8939900561c7405a93630efd10aebf086930baa10ac243848f00b21a3c37f83751a16005c34985d8891f5f840ce44878182216400780590dae10ac208807d0d7211c609e82290f4219bc4128b6908db4d1454140c7af5a031a234c73f2476581ca0f983688c70af4c53442bafc241d41c0967b0c4d098e68882d70a5e3a6a02cc0430d26118c00b82630a1233f426a80591d31098e6fd837508c60d3c131958f0a6614c402186930dfe04f491d95811a220eb438495b309aa3c1c215870a88c7003c7d092b9079e020c06088590ffa005c33788251e921aec32684b9195d117e041978086f31bfc9b0425f84be3442131c50b06a2563c299853108be098c37f86072b125b4cc0a83790de5098eac782631f41117eac7826308be181c7d0445fab1e1bfc0f9826308be0924377850b008661b432d85ed0f0251847d0445f85ae3e82131c50b06a214cc29880430dfe098c2298605275a187454c98bf01f911765148ad50282315a22bcba32c462d8a227d87f27810fee82a8ebf084a4162063c0c716990fb63478387271e1bd21efd62316dd08ae2fc97690c8901fe30685bf0abe17e4060807f2d5a08ac9a1924710be5814418871b267e1634bd3848302160aba1dbc22d04ad0e9e33a8cec87434b4432a9264873b1bd46858d6286df17e43c4436d8182216400b866f104a4e14583433597d632ba199c3df0c86193c99d429d853a5962005c00b0921061e005818685e7002ccaf42e38016241a160c00b2c290abe005955c853b002c38640df8016037a145c00b0e810a1e005870e8503002c437427bac86036213bc2af1679025e247809683730a040dc426f8a5a21fa131ca6f13b9097eac0852884bb3394a378cd284af18048ce42438dae009211dc1e303ca5c2a113c6ab0d3d089653691cc842b588c5b04025974201f41ec85f90b92104401292548407320c6af8cbb1a96588c06c419d82a202c20aecd492e662c6203ecbc1033a01f40ae41f98b8e64120e0c0e701d2312a0d7c5fb2f0101f603e8b4b035e336c4e390e519723524b998b19038234b42fd97648383005c3c241af80fa2d2c2fc85c7180e271c64c99050f8208a46568aff2e663294c188c031a9906b65ca83db174101f65a5800f16c2005c35d807d269d06a64e6813c82bb2f040ae8bbe833b2f045a5815d177e2eec2fc9509226d05765a58381033a05720d1cd77309635c20cec0d90df61a1c5d081452c422ee4c258897177a16f45dd93130bf254244e38b610d760b9c458891f172a53d455b415d8702066c1c08a6102ba133c9718b7282bb05740cd8cd482bb2e840ae819b86ea489c19385d102950576b1186fb193207e42368bf282971bec34386f5105257d4b7540e3affa2cca06bc34d310d03460a2989481971954a5640998bfa606a04bc097092612149104097a43a121c9144095a28a3d64137914a8127104498840918efa3ba2036c06d246e46f2036c62b2ec5016661c85d480930d441b6817d0296070c0e287bd2ab63bea023c91f0caa54da013c1370115003636884712c7650f40e4400b8016003442c80c0801b011c006800b0092271ca5a8027259d012600687ad00164b3c33f895b0fd625f2023c8fd0fd2)) (q (ReplayFast.packedGroup 6 0x5440b2804907460e6c38f831d063e21b415c93a502ce00c4015800504a1059608b83c8801301cc004817102ca045c2088677065236849db8e6b1cca10b472f8e61021222b49aa800682e319dc1d1817082cb59440b283a31cc9059633b83291cc905669e9980a80e701cc0b28e01001201cc33b8e0306520564a61825f01b20e7416a425f8cee175432f86c125da37ec12f859b07d90b5600480730cee530c194834727de175416a82d702ca16f416686cb0cb6197c36686c90cba0e5c6378c612ae6211cb18863b1582111c5a6860b010a17b4b598853038a0e041b443978cee4fbc5d481452afa003c5b343478cee35a46a98c8d2c46003c65f415982ca19dc701832901b20e5c038806f073a05640a4867b169e22ac5d2415980e2052433d85bd02b25dbc77196ff0e4e5dfcc1d8b2682b3030442b880710b2203c3fe86cb0cb2197c36686c10d9219745a48b47164a12ac1a3988f2d664bc428984cd09ca05645a583250572214a1ced2b71c15059636586cd321662b2039c00900e6054433b816510da365c08a96191bc105960a886cb0d9203641c18d97022a4aa49e9874d08fa04f2039c07301b205446e28169073a380a039c0d900ee054433b816500e6080e26a8e0a82cb196432f86772c864dc4194407380121b2c36081510aba10b42ac988f0cee1b240f493811c0600c400e8239065201cc15e849f27723444088820500de21b41d440738cb6196433b9680801319dc0b2937500e600220b8c1f72af10596248800880e7005c734404981f203dc32c865f00e5002632c865f001203dc07c935f009201ce1d1839b32aa0c7a024c0091c1a380c33b8ba901b254140a294c526be1b2c32f86cd0d820e5c0b298ef02e21ba40a8842b0092121c9a487a710062f345da857100e505c633b8ba901b254140a28dc482cb19dc5d480d92a0a051436586590d9a197418681e103d20594312980709fe2d9c0a884711b8605c410140098cee117c36586c10012530c1da80fd05c20fec976848f298a11a475084630ab21732247c45f0d961b0433b84052e9e036cc1043fb8cee036436586590cbe1b3436086c907460e6c73495051752051438f95bf063d002633b80d908be1b2c36686c10d9200241da82e1091e0e8c7348e152a0a2ea4b5283fa891f002424783b58cee0ae416a83290769123e33b845f0d961b3407e848f26a25a949ac98ad10da3712247c6cb0d8219dc7118e1f298a135420280db2e9d0026004845f8cee03940748117091e0b5c22f849129863802248c0171c19123e08b86770652380a243c67716cd11c633b8abe8013196c32c867727324e8416e80bb00125312236c677173911a632d86c93219118e32d86590cbe197422a94a688bf56046888234885736646f88e0102d2587c6e243fba6b2051438f43b58cb2197c9c340bb8cee02ea1d4d4c31b910e7e74a8dad0402645c9f284211cf50e761868df0870300ccb8288f0866b0d6c9b7432f82824b6a18cc6012c150a2e985828a85c718343408e9f278a3304ac58d6f105e211c0eb973d0c760ac417142f9af2a497a14cc9252ffe212a146c8db30dd094e05980b928560bb4a4194cf218a06043c9422b8dfa0dfcb9495510d1e0c620f6c3490aca43120d4c10304e20b4a0cbd1072c1a0fea065c15122a603d480c407183522e940d48197019607b4038973315d501c606088590f4206a40cb80cb00e21aecc678b210cfa117a0d4c0c110b2591c0d48b5d03db006434981ec8353065cb9980cb0182216434980190096271cb238aaa832f2d3c349807127f2006402580cb0cde17e406089c70c8a21640cb83cf25720a320cbc13d045203040cb885881074aec49d8ecc80e3020c1c080cb002e030442c882d0ffa01c411581a907b22c54b7884b90ca215e4114813d18722ada0d4c1a91746030443088232e1908ae0608861104606a412940718182218441181a901060e04115807104a75c345a6422b83525c345d140718182216440787ad0f42032c30a856501060e04b79814704562b2c30389c700e258a45758253088a4d14197822906ae04f49068c390a2651140ae422b8196006457981a9163e030442f871b002e5ef2041c0cb010604f411a80c110b2032c041813d0452271c0cbc1970d7a11c20cbc0c110b235ec1d481968107030442c84110dae30e403e86b90cde020c41240cb80321a4c06581ed938e012a065c2990032030443187c710b2005c0658b6f03da0be41158cae85f31e8435d8cc118d634149a241ed8182216400b866f066a1aec4128cc10bfa3032065c2990352030442c866f019607b41b788250d7630cc1a38bd683db181400b82f90c9a191c0418696819700640d482990c0a032c11485112de604dc0f68353017e5abc4dd42f9802e5caa065c0170666030442c87a1268a005c6ff82f9017e032a14cc0c110b21e8414c8229073a0e7c2369488873f30ac5b4839e873b0e7414c8229002e2bfc1d4c0170bf60e7c1998c3285330e740d48298873f1aecbb2429985321aec06088590cde20945b4975125f10a6600c8b63073e0d4c303976b076a0a6416683a8876b030442d80170cde0ed457f96f8876b30ac6538ca51506547a1d4c0c110c61f1c1d48393192d0ea6060885f0e36005cb18439f96c6030442f871b10b2005c337897b104a192c1d48ca7073e) (q (ReplayFast.packedGroup 6 0x1b2c36681588093012433b820280e705446f040498d961b042ac40098016398400482010092107c20c8e5d31e6397a024c0090cee6302004c00b009200247344049800a390c31b8e6080571274a01400b8016001433b80490afe00ac0398d9f1c7a38acc88877926321c8404084112d2a176c72c4081800a51340408e11007200f4b5281531b9901ce33b802b009215fc00580050d9a1b2407982352d4a09a4a2e801f040e01ccc8881a91c6e0a94c7f933f26321e6c39082d3071602ec208969504bd06a600299110d921b3411a945d040e007c13496a50afe1b2c36086370352075c1c58217010200f40a98dcb180a1e2c44385991bad085e390872926321e74c7f82d3054638a20ebc1a90cee1b2400286cd046a5174103801f2d4a15fc05d8721263263fc1948006835319dc20885db1d5d02ee040803d02a65382039c02b0d92001436680f3046a5174103829b0cee01242bf800b1b52367431b862f31fe36b46d787830bb616643ee8411035100ae0399377043208e40308039046a09a4024800b0cee02ec0158da91b2a368c31b862f28b236b46d798170b323692015c6c90d9611f42bf81d71c6e39d452884110055075e2bf86370c5e075c73d8e311cfa221c2cc8e7283af15fc12c87210e461f4c39785af28b236fc6e085991b6d02ee0028e511b3e36d4724831504b101ce024800b000a196c32c867701e639446cf8e111c56075c2db80731cb209a4b4b96950eee15c405d8e4883af00140798e11001638ac6cf99110cee01242bf85db08222172079c677001601242bf80050d9a1b2410b80f31b52367431b862f320236b46d787830bb6075c2cc87dd08220a7c0d4cda520e616bc6d340f3809219dc00582170afe001436686c9322203cc71b86370c5e38e471d85db03ae1664208829f1c66513439087d3273616bc71a846f1c6103ce0248677042e00fc2bf99010ef64c64397872101e61044b4a81a90bb63a5416a8259253a39ea10bc57f0016366c7078e1d110e18dc3178e1b1c46166471341d7809215fc33b85db0822085c005800503ae367c7088e2b322221720ebc5bd0afe18bc0eb8d9b1c1e389c44385991c35075e0858677298601c40a4883725fa0a9c24281d70582367401f82f2842f002c0028da91c6e08fc7284073809215fc00580050cb6196433b85b30b6e01ccb4a82170c6e36a471b823f9c3a64443ec9900842f19dcb4b804b000a1b2c3648e1129863e842f484730177109c72a40738cb6196400580490b66182c002857f1b5a396474a8e391c4602ecc88990100e24cfc0a4883725fa121415740498016001433b85d5298a36b472c8e951c7218bc751839f082201cc2f48e8b009208d49bb82691b7e553c9b697ec80e719dca6285d5000a644436586cd0d821b24720807327d200f42dd8c0480e7001472c80498766388a005c0050d9a19dc364823f00161754a6295691cb23a5402480731c460a5ca618b39166e18bc19b4073800a1b34364821700e501261348235000a3964711826b1c81002e1cb8381073a0e041d181a907360e5c024800a835319dc20885db322d012633b804b046a15fc024860b0b363a5474280bb1c46120c038806f007e052422d946d27524f9a024c2010cee012c1c582350afe196c32c85b1086601243178e9c80933a5c73f8e1d055200fc07987210e521f4c3ce907303523a242378dba801719dc1d1839b046a0e5c1c0857f076a166c2ed80490822002c73f43b5b22e10fc1004049809215fc32d86590cee16c42ed84110c5e3a1c1da8e7c87470e5c1c085a10b5a3a543178ea287370e5c1c0839b073b36b46d4859b0c5e36ba1cdc39707020e6c73f8e850b3618bc743439b872e0e042bf80050d9a1b241ce859b1d2a645c100843f277e0a7c711846f007e03cc1cd8e8a873b0e5c2bf865b0cb219dc2d885db08220e7400583a31cfa01041dac5af0fba1cac07943a38c5e0e5a005c00532223a5c73a82a900163984183830d1cda074c6fb439d800a1b3436493bf053e11bc1ce8e1d1d1200fcb6b80f2873b18bc7138e8d007e03cc1cdd3b127350e5e1c0857f000a39647288d9f0b42166c0848e4b1cb6106c1cb8db51c860c1c1868e471bea0ad40e9800b10d60e747244397800a396472883971c22106c10086cb0d9a19dc36480a3053e012ca61806f08fa10cc72a4397800a19dc9df8715046a39246da82690e2d0e0600283811b3e394421282010b7a18ac72d85ad08820e6c1cb439d88de39321cdc6772a0a18c40028d9301b20ca426a8017060e4a4c5d4908508e10e5e0028e43070316f42bf83810c5a18dc74b85ad1cfe1074100843f277e0014c8886cd0cee1b2470e803f28e23a242378dbb053e09c4c5a94c2870318dc6d44369802e173a1a3c00f00950b5671180051cb21b3433b86c9053e36fc02594c31f42116caa140498092368c0268d9a82e305a406c4073a8ba08d2016d23b080d00ae152963d01e50016015802d000a19dc4f596971b5900b60028171250a1b2c3648073005a528a039c02b000a0f94039425f8bb63a520b8c005320e001433b8c4f000a080433b841d09ae3a02039c005040219dc26b8e7708463a62024c041007e3862016d29d08e500aec838005800a006c04f802d0136561cabb400988723992002c6cb0cb2197c36686c10cee1b2403981170012) (ReplayFast.packedGroup 6 0xcf60028c9e866f0014ae5432b800a4272194c0052b190c6600283cc862b00149d64311800a4af2109c00504250bee00293e285e7001467e42eb800a0cf2174c0050e790b5600293dc85a7001493f42c1800a0c42157c00507290aa60028f56854f00147a6429b800a1472148c0050b550a1e002959284f300149eb4273800a587212fc00531750966002932a848700149ab423f800a4202113c005232d0886002925a84330014a0d4217800a54d210ac0052a4d080e002988483f30014a6541c1800a495a0d6c005295506a600292968347001495f419d800a0f1a0ccc0052a3105e6002829082ef00141e1415d800a1b520adc0050cd90566c25819c829f1ce45738145159d013618196a0808301040268ee08273142400440f3800a6192071c69f0401037e2888cf881774b7cb0d408988ae2d3203ec4cf26d100265a58bbb01b2002403e86b706322e82024c2531d8d00260048bb900fa03645d0988117590026599800500921c04124800880fb2f041218bba80f30d5cc57404997760124025807904522efc0248009213601c45e08bbf0d6e030442c8b4b2ee22e5203ccb4b03f22efa024c0bb1775011e25082008013002406c402587b20802005c6b70cde216442b8863104a49143e386290db900260ac8025001201f4060885910c61d9c3e3804715b66264618856f0332067c0b7800a808f0094ba88ba0804b012406f8cdb0112012406f8c3f027e011c5f980090402009403c984b19ba08b498940df81be17e400480470402009403c80490d16225ca8480e30b7a0e4c3df882d0f4215dcc848b4a81bf002403e804700f2080401285411b6616f40d1971b1835022602380791592002403e8201004a612c58d804915e22b6c3068b231631011e0048201004a01e4c25807d0092011c58c8af1163617e433886810c1a0224574835b2789022603c8047004a0024100807d30962c6c58c85bf0e021adc0408b0511622c2a023c049004a0024100984b099e01f40238c3f19021a043069341309e0d5c618834b0d164da4235814e808f0124012800904021c0403e85410112068c0238cdb051a17ec65c80811a59011e0048089027e19d403e86b7008e23fc03d8cb8808f002403e86b7008d02262fc8005004a04fc3808ba10bc655f40d6817716c101e6004807d0d6e0124a488b1d19be320c09f88ff197635e403c85f900f74dbc43c83b880f335e46418b1d001201f435b8c1d0f2e352a005c049187e219496788630f8e0e3c1ab93732bf209ccb088be280132adc00480490ade002c61f8c8318ce219403893d9259e2f0442c886125861d9c3ab819902d6073409098bd02f1002e0048bbf156e15bc024886500e22f0435b97b1296a568cb4c82e510b2218c11487c702ba172c5ef91a316de32b46348c0a80132adc0a88b4b027e0024012870108222e845dd83d904f24f34828950916c202041f24009975a2d2c044806700f201ec00580250a8201245b98ab700122e84195961b2b2a0344ae884ab0ff6201432982e905d61d4c3df88090ede05ac0cc815b02f21d7c3b1931d050e1eec1f883d107766394245852501be0d741c74089800a01240a88b4b0016022435186ab082205b43a987a105f60b940798eb723b23d5c0cb40f3882256bcb0490130442403a044c411200e47640798ebb0112546caef903a81e7104403b954d2802596a012c0f30092009461f8af119322dbc0a3813919a900965a580f317722adc01281a900fa12942a5881f0f422d84c678ba0835332e4a7c8d5a804b19d42fc8243004a32f419a8b6081e72adc00280f317821adc02482ed035207044cb8bf328560d5c1be94cf309a490466d801d00663304864887b2aae33720ebc681215d070607981a916660014779834b17821adc176942b299e0984303835706fa0e44a1493412482035400e8033219235da0d4cbc10d6e01240d48c3f013219cc63341a98d6e17f433a8099008f01240238b6e81e72ee407981590dae0dfc02481a92856089a0d4c6d700fa12941bf80492e16144c2a388270f8e0e4c4e380e282b301245b940f381e6271c079837f0dae01f40608861104601240ac970d1831056636b807d0d1e0304430882310be1c6c00b85fd02b2070466c41598f9a0302079c0c110b621643378bc10d6e03cc66093db183503ce060885917821adc079886305da0db42fb8049198229f466d40f399822c62040c00502ed0126024808118fd012602480bb977e030442c80191a562f02040c04902ba2efa024c48d0011002e09f81451615002606c8bad169608545d040058012012400486770102002cba794c5001200147518e590c5e3a52005c00b0872641a040c00b0cee10bc26b4049800a3a7472a862f1d1d002600586cd0d92002402982350472086499a40098092002400580050d961b3433b86c9010210d49e9829f08fa530c563846c8103002400580050d9a19dc3648e1f298601ce9e9829e80930124004800b000a1b2c36686770d923b4caf38087053e21b40a883a8809356bc00540098012002c0248113000a1b2c36686770d9218849e9874d065211f47d0404980e2182c024851300e6005c97e8081144901ce039800b0d961b343648ed3010e0a2409e40738176020403940bb801610e405d808102a102ee00286c10d921b2c3668dcd1bba18dc60240818016))))) (q (q (q (ReplayFast.packedGroup 6 0x433cb6080530e86073a029c6870dce5e944af8301033900b6100970504065e94c458a07039d001693689a7000a55443438053128600b4439816704260c1400e80330b22086405883ea815f166c1c8402d934e0014c04870101b200b477681510a1e1572016c053128649b44d392ab01b2182c002802d0b7a4b8c00080e10c160f3c02180af0c3a1e92057cd4f2bc2002435c80af134a1c4c5928b3729ba2a9a057cb7716822ab4594813f2c89014e93689a7000a6024aa8802d25c60004021868706ae0c241c2830106fe05dc05796c10a5a0b6c06c805315fa03247de86f92fd608fa064cd4f2bc2010c00486b926de2ca2029ceed00be014a057c0af0dde0ee2057c6ef00024b8c00289a706ae16f402180090d721c04c46953912f6143caf080dd26de12bc0724005800a269c9368701019214340228555015e03bc01980210602054c4a186e70b3202c2064d26d0192182c4a196c1000a0c0402280ef8d0e067405740c9800a00b44d385bd24da4b8c00080430e02032428780d905b6554407097450a5a01142ae8539015e07d4010970505820eec062860e8193578406440e596de036c7c58b7709c62db2064c005134e16f497180010086002435c80450a72554407281910192155c01080ae81cb054406d8f37165a212c5b640e1898e23a447a85d31221013e8af82711fa100160028711134d00160028113323e2b92017c0430d0e08ec086855b2dd2063a002c70125ba37bc369850f0aae00bc000804f02a2001452a8154805f0004b428001009e00b42a086e12d0a458c7c9916922da120c0fe402d800208d2015ced909c23c62000c02f005a00044d3923b015e00acb6040db870652ea057c7010de100be016802f008a0004030823900861a1c1cf40538e024b741f54045898610f4100402f8002010c3438053073e08e2016c001099e3b4c00084cf005e5f94844802c805f000426782010e0200bc0bc850d03e500be00080430d0e0e7c2678201039e0f940308f1d0a1a1824b41401f8d0e554410940018e02000401780e5022a045c0888045015e14341108609040a007cc738151099e08042b485d71e3a059c22440af808a133c000802f0222045c08a80e901ca1a1c05797e528024a141548407283a00ccb8280db0a1e3d7a06dc043031e036c355834e81b7185418940af808a133c1008001005e04540f94045800200bc0888117022a03a407280e10b6a1a1c38087a525ba01141eb80db2d4e10f49e195eb015d036e0198871015f059c35a4045a71a1c0496e80452fca50041494045840237bc38092dd0086002435c84c3255e635c086816713aa3bb450b8a19122e286a017c0010b6a00bc97182e0805f000401786cf0da61534bb596c1008a03e482440458d9e1b4cbb585b50d0e3a6c9af80fc805f00bc077852d008900be26782010b6a02bc00d802f3006101c06d83e7039d036e17982e0815f16d434380fd04c64d7a022d6672d821a1c867804501fa0a145894045ad821a1c8678701285e036a00fc28304fe09e2000c687015e0a54000801f15864df405780450d0e0a54000801f219e0eec6238b12803f010c297826e800302bc0228701003e0fdc00040dd97622ad45c98b9f0afa2d22000c607003e4df407387a5015e000493680dd008a0a54343870104f20a4c07a85e9023210f41ce96a705ca0c14b8280d900522d145c995951721046610092f3098503d605780450e0249b4343894306020e74ae940dd803e02bc4dd86090002081200fc01f099e080407480af052a010c004868701ba153c0fa90cf2d821cd42f480f512be1b9cb2790df09c247ac785841b23bd03d60a882010d0e1aac18080d907060aa40cb40dd803e02bc08c401f899e080407480e5015e011402195d5318e0234b0495af1ebe007c00e802102ce063c096845901ba58a452285690bae0d8c89a9103026a104c07a9058826b43b405b92091fb2463c0e6836481bb02bc36880dc825b182414440b7a38e10648e040af82b202dc36786d3052e143c286937d2aa202bc1dd852d2d8229dc1dc40af82b24df405b95510d9e143436982970a1e518c1648687021e02bc0a8813512860f0c0b3812d025e179c0ad43c3816e1434287946302b2043c0a886b4826b155c93680430d0e1cd409a830924d904d618084b702690eee07e8bf930250b26c2583e50527612c10089a7008619942614159816e143c2868159099e0804a3186870e025b7c0f94159816e1534b3640a982b222f40548ec282b30a4c76440b7a6fa056405b8ae482b3056476584cf0d0e1a640c883e505910166355805886271c0418942c982a2294406c8383201506460638a5282b31c04124870125c65f2c2ae40018e0201142aa86870086269c1dd820107ae271c0c8854102b242fc00093c3270100061349809079e054406c800107064072022c6cf308900060a880d90706185c00082c9008a31e413243bb88220ee4296940124da0eec2b2861512860c1cb8b43bb934e10442eb43b988f65b021dac1bf1e3a1dfa013d345269208a401343b386960df21d4d84b176508ae0218008800b00141154249800a09221d1c0050b39047e002811e873f0014bd54135800a04d21cec0052e710e6e002967683cf00140f34397800a54fa1cac0050e9d0e46002969e87030014864437d800a539a1b6c00530d9) (ReplayFast.packedGroup 6 0xb26c8d90b48583128c5a642ab8bf2002a00ac6150d1a0052153c5c904010a7e0a881ff143e404214bc667312d0a4e452962105ce326a145c43b13ea0802144c4f116610a165a68b632f5a4712141c60905f50566ade815884ff0bd492c418383060022005c00b179909e6005873a84e7002c5e840a580160292138c00b1ab109be005978284c7002c9f7425b8016308211fc00b055508ee00597548473002c436422580165a4a10dc00b1a8908160058a0a83fb002c69341f380162afa0e8c00b1599073e0058bc6835f002c5ea41a9801624620ccc00b181d065e0058ce68323002c69d418f801636220bcc00b17e1057e0058cb082b3002c64a415580162bb209ec00b16cd04d60058b9c825b002c60a411980162ed2089c00b1675042e0058b5281eb002c5bd40ef80162ea2076c00b1621009e389886925821eac01340e1828a55f206ec33b2e110306c348008812318141aa408d85da056a038d5e724d60242021c50d054d0066303856504b6627c30c82ca802f056c86283fd07960d2c1fe826104e5002e00580170032023402180192a1a01c400480c109b221da038d4b510c2208c00c800b1732010c28b8466801700640388bcf296a216c35b97270032002c046c071179d002ea5a8019011a2ddc060800b1a9d023642b92450032244406080431a9e184c04690830011030600c80c116ca01c45d28bcf2e665bccafc8abb026e03740768d4e81bb00640388bcf16ca19ec35d81af1731030600c8b4e80ff03845544043808600645a78abb00fe03040078b648183030442c87a10032037203fc04300322aec5a780c110b21e8403f8b6501bb633c5d2407f80322f0c5bb807f0a1a1a4c0258609069609e45e7800b818261f4005407f8086005e00c8b4f002e04f411495dd0665010e060885b002e0064349866f00fe2d3c06e8b77009603bc5cc88a10012010c5e78d370f6e2d92077c0c110c61f1c42c87ad0f42006401380bf16ca039699292e92855037603f870501e6014c7d0407f80322f0a03cc199070101be0728b4c8033005c03c8aff00f200642fc86b701825d8442c401980e201bc60380790182218c3e38859002e03742fc8ca900fe0bb4bb0801911f6346a037c07901ba301c007801700e22bfc654806f045219ec615975d01b101be06e806e80ff01c403c801701ba2bfc664407981de037403c8ca30bf2030442c985f18ad01e60388d2900fe349400c942b00f2057a077c0ef01ea0bb400c8ef30bf201c40608859101e20b400b8607001e533c02487b702de00bc1148009088a21d42bb40f58bf24862077c0dd027a08a400b8d1b018221643378f2080e750cc03940e5a12a316205ec60908f202f423940dd80e2030442c8975045203749878cc081c34d2455540dd80321824010c261001e0082065c35f06c2309a05bc62f237102c61b6800880331f242fc801901822164337800f0ac62c9a057c4fd001100663cc87c90182005c42c91a300322d52054c3d50401023e4608370811b4cb413086070be2545c1b54087827e074202cc6ff00a714441a88314809f23ac004402f830209842b583fd0be201d42b289d0805b1df414f94772d4a29ca010c34b2ef22f6a00fc6090a1a06a2002c5950b3e056a000c005099e08040298001039e0004029802d000a007c2a7852d0a5e133ca08941d2e0a036452883f88003007c296852f000a133cc0180010b6a651a000c005099e579c029802d003e15342a7852f0402000402180210d564a9c388802f011e575404a80e72076013c39b80ca809f579c04381bf069a5c0a017c00500421aac00284cf2bce014c00f854f0402000404695d52076007402c8a0e8043001426795e700a600b400f854f0a5a0804000804312be3b4c054804f011a575400e8021005e11640df8f83141e3cdc56240a9800a133cb04404f8152013c20f84131fc245ac1388224809f02dc02784191fb209c48b240a9815202bc20a91c322c209c47ea40afa3a645bc1388ff081533f748e4827122cd016601781be80a7001401684cf07c900b6002802d01ce133ca6a8ae4805b001426794d5003e15342a7852d0a5e010c07e802d016a014c00680d72b4e0efc7b183b480a71814978402d800a133ca6a801f0a5e14b407e8053000a1aac00f852d099e0804000802d015251e494286e708ea044402c40a9846a05441bb87372cb5014e0028151003e133c100802d00a6139c06d819680a7054406d80a8805b609419b401fad821a1c8678005099e0804000870100a6007c2f3802d0d5602bc0e795e72baa27ac769808d2b5e0074ae7802f1f06086c55340af8d0e433c01680050d56007c33484cf2d82014c3809729040250247df83e51e3a08640cb850d0ab6016c2f2927b0da2071c06d402dacce5b04021868712be02bc00f86692aa20014267868706424e444398f1d01b9007e00284cf0d0e433cb6080530e025ca41ba95512cce0004021801f005a02c4070895f0402502420682db1da2593c1bb80af0642001ca9280d920da1e1c2c4848502160a94145960481c30c0478e832a81631a1c00284cf2d8200b486780530402010c0e780b101ba0c040ad808d003a12d206ec005099e080434390cf2d82014c0e795e700021c04b94895f20764a9cb2880c9012a283cb4595ce819324ecad2823e8163001426782010d0e)) (q (ReplayFast.packedGroup 6 0x4665d1814501a21efc08c82db2fd239141c983a10bfa2fd208cc00b174603443df811912be17445ba838f06ae052a08ccba301a21efc5ba838f17920d5cc4c942b16c5042e54e8aa50a362eca076c0ed15262a7a076c52101d904261e191e081eb06840ff40ef88024e7a076c517151d03363168d6e815b28a40c5965c814b103c022408ba08216c2013c60507aa0dd40bf890101f9005e07b92e4802b1a0ca8092e6801f1f2c389881b0ffe1b8a005c10b002e003c00a80a50016022a007c00f004d005e00a82ab047255f200ac027002a005c04581af004e007415580ef039e02ac08c408b847e0aac13c40278116009c0f9408b821603bc15581470742051c4194059804a0792013c027038606bc00b813d0216016407a835b0f3d0166013813480971adc19a4027802e04f408582ab2d6e012c35d802680870dd423c401f82660e6a005c00b0231005602c81c28017036400580150bf209d200ac01509aa1a3c5d185f9003e08e40a8957d1bc64044066815f2fbe07fa00fc5f90386005c0af86bb2afa47146118137045205f43d5808b0331005611586b903861bf406c801504420ba433a800b04b609d438981992b52057a00ac6fd038614340e885590a2608ac35c823901da007c0218279002a02b2076c151047207440f6822b0d72036408481fd01da2dbc0cc80870eda0bda0fec22b0d72096c45c41098dfa070c28685590a2608ac10d82d505060894526815f0212403a0f6c1d103861bf426b92dc83a3074426b81ed03861434ba241ed83da07dc37e81c30442135c347852d29aa0fd49e4823b236d07b626b81c30a1a08e40a8974520be07b4ad78ec483db0f241e183c720ae41a417d905083a303640e8823903da153c0fe961b0ffe08ac35c83e9001507f611586fd01da4bbcb94815e83a3070c37e822104b609d40e841ed8dfa070c28685550a2608ac06c823902a2417c07781098a82116cb11961b126a1fec4028481258a1d643b787a9324a05ac0b6800b02125cec1e687f50eba1cbca988839033d07460fb822116de0664b3987bf0f42002c00b822d268a057a0e1c13503a2070cb5b86bb1cf10796153925483a3073c0e886070dfa08ac0f2868d0c2a25942b295db2c520a5c820825e83cb042c0e182730456098c17386bb02321a1425792510015074602581cf2fc202b20e1c1c3068e04f20e1c9c7027905a677b908d02d240620d4c3e5250a0ef405e419797661484ad0419183220eec1008f0c83230f64789418f84fa03620abc2a702ad060e09c837508e505f6116810a82f343ec91a84e1245905667619063077641520aacf2b09c23cc20a7c8f7169904768ed8f0d07964782059c75502d502960aa814702bd01d62518ba2805f12640784017802e0d1a011c68327fe5324be94017938e0d3400b80f30a1e008c9298185030250ac06e83390c0e00bc03a837b04a64c949ae966f0f265cb4348807906320e6a03ac60700460f147634017802e0d540c2834d04c249741d1834301420dc41a48706802f494c0e7800b002e029403a86b70ce25e3a052c16f00ea53042228607001e00ba00bc16f00ea05e4176851703fa550440a8881014a1a442b2801680eb01d41aa80b30e0e0e8a059c0b32e6d01d635c80b3001605e40c885ff00ea0d343038261299e0d0c172835703da0564085819704525cc46b940b382f201d40be818504c21594303811d218a17cc05980f124763b1a03ac00b02f206442ff82730abe063c102814f0b8201d4423882d04e25a8a03ac26104fe181c31c96310c160b3403a8e8282f3098430380bf0a220ba4ae28707055e0b220a7c4a3031d04b61f691ea822706141aa8382818b4dbc53340ad815a007c139800b003a042c1379312815b002c13194c5015a09cc2af801d026a031411580ef095a3aa2062c1a904d219c4139838b035e1adc17140ad803a002c139855f04c6531400581132b3a042a021c01d0bee010c2fe81d102f230a4096408f815212fa00ec01d01b502160a780d8803b1c1428781f70ab204dc0fb850f06a2070c38298b9003a0444ab683af06f202b407481e51182003c18583011b720cf41ce8182803b04dc0fb850f06a2070cc5c80f303ca1c14042836b001e0e4400e80530189021604780f303ee1c141a883ad05ba04dc28781c303ca4e84188828f057a0ae4c5c808521b60e741b183f70cc217d21fbc13706a2070c0f283ad27420e741b18085064a19a42fa428f8d1e4d1a009c3af02ba0444147801287e33ce47968ede87db47c427090e287cf0d340c2834487bb16f46d994c487b30f248f943d582720dd41c143d188220f721e6c411094d0da620883688403106410043cb882e08021e4c41b04010f1e21082008787109410043bb883a08021dcc41f04010ed620a8200873f108c100439d89ba14fa1cdc4dd09690e4626e92f4801313fc00443838a0200221c0c50300110dde282800886eb114c004437188aa00220bfc17f00110db627a800886d7149c00443658a6600221b1c4f900110d862768008830b061400443558a1600221a7c50700110ceec58844e83db54ec0f643378ba21712024cef300910cce30295d684a7026c129432b8df61bda08ed53b02390c4e0008d0685f70ef4214427f869a09fa17ac5f92bf90bce0a88dd2858b19c4c00411f858a047a165c2f10735) (q (ReplayFast.packedGroup 6 0x4bc8f7911d003a01f4269854f0aa2002409692851e3a047200ed11d0016003403481db0d16436cadf8167042600cc8f784cf03fe61fcc58971d236a00748f0842d081e168c03691f2803b002c006807d1e1a40f48f784cf007a00cc00e8981005e524a00ec00b023600c403e8f0d00ce174400e82512d4a0ec40039157054a082414e4069801a002c03e8f0d0d16019c84f878723de133c0ff98b12e3a503408281b1236a438c7e28121007601a48f081110ba2007412883b1000e079c152829d04b208248ab411180160034034807d0f0e47bc26781ff30fe257c21f87b9311647c406f80c118e6145c08c40698016003403e8f0d0f0e427c8f784cf03fe06c47e2803b2e3a51cc08290e3236a0654216895f23e6554c8f880df00d218b45b883f316e900be00591f312be1b141aa85110d5e062434491f1025a065c017858123e901f688e800b2b5e01f4006800b2b5e4a949e981ff3162280c6f996d503ba26042e88d6080d301a416782d1014e1cb43ad90370a46152207fd369001503ce0068235029209dc16d8e1281e3003411a814904ee0b6c8a740df979e2d5406f80d881c717fc1ed816081bf17e45db8275175501be0068c3b00de30aa063ce092e25025e0ef800b001a47647a980010e020e741ba9828810f00345a38151010e07fc06c813f012e2e92043c0d9001a002c0008b470cea2dbc09f8bab018e1adc47f85fb16ba5e2c03d8087165d031e005800d027e2dbc000870117222eac35b88ff174a0afc5ae8081165d02c62e188f6812f00342fc8b6f0ce2371c1f4809925822d1c597934900f62d72029c00d06ae2dbca158ade801b002c193800c802717e479d400d8026036c06c805300260bcc005848d001a038c2fc83a12afa2d72035d52d1745014e0c6800a8027004c0298351018e1444ad58e5280a7002c2468052802b050c306801480a7002c029806b012e03c435b800d0cea39e462a8b90812f01ac02986b7001a19d473c815f012e003433a8c2514f1014e06c800b00d6003438180b11966034440f893d00a632a2058c06b01e6002c35d92270b7a003433a80df0016003417386bb0cea1c0c0a288a5269202c496098d881e7002c00682e70e062e9407088a5027901ae00981f7001a2e8c5b182e700d62a7caca8d6680d7004c0fb80d9001600345d186750e060514035934901624b042fb8e9e81e3002c35b800d0e06051496b813d0741037e1db8e791822037c69440e3801a2e945b29623176103262518ce8812f002c62a92f880d700340a18a23174501960958a5102ae484a009c00b00264b8c03280f309a50196005870306a20eac1d782bb25ee002c009815f07ca0d4438183af27420eac98492e301c6134c203970528cd007e00f81848027002c009809706a256449fe806502be1c0c1d583af05760d5c0ca800d27324e8416e994701fe044491181bf06aa04dcb82940d282a42dc0788237313641b476b812d000e448487f8485007e2a24390875b00d64b4c83b95312185004e005809706a21c0c064801324450326005819b0192002c032835503124b8c1a88703244e10cc2168269075650540de87d48193002c36783510e060ebc9138269012e4ff41d582bb037e06e4b9689c3000e083c885409780161234005819b00161c0c1a883ab075e0aec86d81e327fa11dc04b82dd00161a2c303824b02aa08541c8409780161c0c1a883ab075e0aec9719227085a4ff486d84770d16078c0b7806506ae003407f82d70222536c82d80c9046a5cb42fa86cf2d1a072408f8137000e0cc45b1912121fe449404b81490566147c306828082bf3154005415580161c0c058400d82f2002c0aa817f02be00340328b4d02fa318cbeb93fd18bd05fe005800d0336002c0c98191001a489c2e8817f1925064e005815f032200340328b4d0946146cb5e8467103e1ff420485dd19150646005800d00ca2d34251815f18e25af42ee8c6c82ff002c0068065169a128c0af96bd2896323a0bec00b033600320afcc6502aa31640af83db18ed057e005800d00ca2d340aa8c5909464b8c913801d801610ccc38400d80160c9c005800d02a24b8c269801d02be40e40aa98a482bf05541f2400d801628a497184d302aa1c0c1a881f70a1e297c0bc88df0b265c04ae781eb02be038cc6a800c82bf126ca08941d2e0a590a0aac00b18aa055206fc0df001505565a7815502be2aa40058065169a28a45a4832f03362d520bcc3270015057e0058155064e002c6328065169a4ff4636815f244a31c20afc19b001505561538155004a2d1a0aac00b25c6134c0058001168e0bd45aa4147854e2d3a0a1c1931699042e0858a9d1a0229fa015c143028e00ac0af839f02aa3b720afd20b09c243aa015c3c3077200aa0a3c14707860ee478f41479e620e7c908414387e2246c1e381788213064478481910212479a006c1c9001a431a024c00b00921c0c2468b63144655f409ec5f701610126670804916c655f41ad82fd02862b4a024cce10ce61adc0248ad33036307a072c185115d01261768ce10ce61adc02486bf2cba1f1c47d404999c20bf405f804901ca08a4ba041358d6e051c09e8ce1051a04d45b1887b11060bb43d097610f8e0bfc47d8ad2827b002c2468b630742288c2fb82fd15a604e4b874135aaae0d5c35b986f16c650ac56997ad1109) (ReplayFast.packedGroup 6 0x437445793a3233e095404940a58016003401f8077002200743458303014a033cb26817705361104a4386a902a2088416d40cf8016003400e801100ee00fc052868b060e0c0c15c8443087e566420185a7053605444a1820309520e6c067835305b5033e005800d002205441aa801d0d5205742fb82e1022e601c0c280df018e4c3c93240a5857250341284093ac3e453201fc00b00ce004400e86ab0ba200fc04991cf001a01dc9ce82b9050e0944b2680350149024e005801d0d56464201fc00d001617442de8067007e024c2dc87bf108e18fc31e85f90c162ddc5e5838d0c1a0d5c4a180de81272d445a785f9109238fa01fc03f0412024c3b8877326321c8c54480cf0481024e0068209007e16f40338093046209a416d82b6812708242fc803f0b7a019c04985f90c7e211c3d086712f125392049c00d045e09a416d8e4e80cf019c049800b00ce0a9403b8011003a5c140a880fb0d5616ec8b7810722c210fca3587212632091c2bf8583273e45c2083c00d059a0f3caf589bb22265b746a7857a81f716ec8b64093820e00fc049960480d700340ff913080cf0044a06800b0022019c1e7806b059a007407d86ab0d4217448c895f50606037c1948013018e03640a889bb1a9e03aa07dc01100ce01ac08380fb228600fc54487230e5e05440ca93c71f3e06c488440fb8016003416680fb04a261e434588973162363a07dc00b0d12004400e964d060603362b2815a80cf002c035810700ee004400e80cd00ce110c21f86a30d520364b828151032a047cc6e8303060e1bcc06f86b70026031c07d85a70536080c254815328a25d7c01c880315120bdc391872f014e3fc43168ff281f7103c07d8250823f01dc21f918d2286464ca3585710e5220f41b4857f0c5a4e7c8ca4067801601ac066801d0d5617448c8800b003a1aac08380672bea1fc4c4d956904a2037c150830d2172480c8b691ad2466074c105826b0c210336a06801080d716ec008c00b04ca002c0ac9063023e376c6ef8011309603348178633117201aa066c00b019a1bec008868902ca418c0a683f5201d033606680de8023033406f800b02f20044289800102fa40bc2da815e82fb05648318ddb1bbe18cc45c92d5174505e6005801102ca033408f801d03d205e429e86870df60c3418490db0426408c82386f32002179c1b3902882f336cc0054011819a037c0058159003a5c2c0bc8301065600420bcc00b06125c2a0b2c00d001603340ac9063003a4e74817816501be127c24e970b06120042066c00b023e36cc063801302b2377c06690610a362f0c2fc973f01b1033600686d702b21a0c8318ddb0a26005ca6d82e1205e18cc06641599762002c0069063023e377c2df85f902b205e434386fb16e22ebc1d38b4882f317e46ef80df00260e8406341598752002a08fc00b023e05640bc902f02fa413c1cf89eb1d8505f60ac8179205e00349ce940082b316f482a8159076a417ca04904e82f305e4827839f2c123b0a0bcd47d02cb18b4832415f801a5a6c9ae8ead01b105560069112827b00340b240c7827a031c04385f91619031e09e80c7174617e4005850f0e0217f41d18c0c827b2e9400580c71746004c345800b0e02032c2878575020719d435b9575001a032c31f83a32db9032e0438ab2818f00345b786d711ee152c41387c7072602ce00680532db9004e5a380b30046004c06587e50a96207c413880f0f8e00345b89899018d032e0068013145202cc2a0815509a6057c5b8851b07e60cbc2a182b515a2207c41087fd101e202c09e80cb0205057e0aa835f06ba057a063c00d14521504617813d15b207fc063415f8a962084405881f0ffa2d24081c00b001a007435585410dae1a0c28d83f3256263941e783ef087e4f4c0af80172d3605ac89a8f89221e040c0c3416b801a481a0afc00d226648d47f7971d030e040c8e84155801a150408e835b0a9644c440f81ff101e2cfc09ec2ed115e05bcabd8184818f050480740b386ae004c03ec7e5001a23dc5b840238026008c1ab85410fca054409b86d718ca152c96c881f06aa031c3fe973500f9008e0068151026e004c059851725b2150c5b788270f8e626461682ed069a008c63240b3945205440ca81370026031c0aa91270166146c2a1881f0ffa04f2059c15706b6152c8668821271202ca0abc00d16e10556063815106aa065409b80130a96207c41087fd0eaa05ac0ab81cd024215240aa875f0fca1d2c0b14157801a004c2a0987f002615042a5881f0ffa1b5c3dc90f90012146c25484bb18c9055609085490ebe1d2caf4813da5ce2d1a063c15106aa004c2a081ab01ea44c4005801d0d5205742fb80c6825f5f642a540f5801a03d2096d203239e464482f8f2f279642e2009c00d001600745a68a29023a004c5a38147025a2aa476582db164a0b448e786ab23a5004e00584cf0e020f5c1ee95e1169e004c5a8412d801606540a08151023f0994831411d801a2d0208dc08715ad0466302818282230a9c01290631f7e484a082c68b001501f60048381092e0ffa038c00b001a0bc4018868b04a20c844fb988880d30d4c1aa9806805f01c411a401d81b201f400e802f0f0e01a49428fbf023901a688e802f00fa1e1c8f781b500d2153c082812d070501a600e84d323dd00f628b80de805f44740ed90db02ce)))) (q (q (ReplayFast.packedGroup 6 0x55a43f882c7020a088c0b986c300d506f6082806a836347ec10581398c1a037a03bc5bd00ed01662fc80588267005ca7640a9a3ba0f1c7874075815201d2098c3c91e1d04be190831b05da0902092c1330262056a03bc10500ed04463398675023501460a18b63169a4b845d1404395a60a1201cc139008500161818004804700e401184d300a1035e181829a80a3035c028801d00720a5c00895d503423efc02297050572049406f40d780720044088812f2baa035c022412f802200e47df4111804600e42694023807200447df801d007204bc049801102a20004aea80df018e04440118a511e4e029c0aa8f01073e474a011c12f0002037c0638bb109560044011801d0072024cb8281512baa3c6c90984bd07761fec4029205100e1ea4a0892852b724d240898b64825f000401c801101be3efc092c125241d04a61a981ec824b05440638a51004a3c9c0538155239d035eb82840a80a300740cd805d002200e4aea97051e5e48c41cf8f63241d00e600e803900a2035c02e8f2e81af014401c80d703563cba06bc01101ae037c011803900a236ac0638125175e03640a8973f2c4617dc5b181c105f9049601c812f01b1035e06c801102a2091c000868f007204a40978b4c80a3578401c8011003a4a9494093d301b20a5c0a88a07024a58ec14580d70002091c028843525e2039c0948b45023a2d340b6c5fb055d04a609193490f4e1d5c0b6412380022d7402b962116c5039e35d864f16be2d74aca8b3e80a300740088297140e048c145815101ae091ca1993d302525c14028991f18a64a0407382b5034216ec12185bd064a0d5c0d886bb0c9e015cc088b3e836357848e78fed05c655bc8c840d7803a004494080e92e0a0a2c0d8943302a24a949e98a07024a58ec14b8123040604a4028991f18a6039c06c93292bc2037c35b8023018e06f415a81a101ae090c31185bd043a42647b590b1212642f41b9908e837b037c35b81ab086a536c97880c125b22ebcc418b9681af03a40d8963b01ce007415a81a1048610dc19292f102c606f406b85eb29b608e20d8c431085e06c2145c6c50d8e1ba211cc28b0472486c7f6922f245613242308b9285c700748b7809322d90a7e06198dd0522593421f41d580ba0e8a006c00d03a9031600680c485270034149400b801a0a7a000c00100150b8600688e285bf260400542dd801a0cea14cc2990015035e06b800a85b70be400542d79586002a0a5c14b0015034e069800a84bb003412e42cf801a469a06ec00d01b90b260069582857f0034c5842bd801a5b7215dc00d2d5d0ae619b800a856f0034bf442b587ae002a159c00d08a10ac667b800a855f224c00542ab801a165a13bc00d04ed07c600681f0854b00346c142a1801a0b7a02ac00d00a9072e0e5800a853b0034c024297801a608a147c00d2f850a36006971c850f00345254283801a53fa140c00d273909fea7a800a84f30034b664273801a4d7a138c00d149109be00696d484d70034b884265a0ce002a131c00d09b5097e006931e84b7003484d4259801a61d212ac00d1601094e0069528849700348ec42478626002a122c00d11390906006987a847f5b8c005423b801a3d4a11cd871001508de00693b4846300349db422f801a3e2a116c00d125108ae00689d0844b3b2c005421b801a280a105d26d00150826b33800a840b225c00541ff801a5aaa0fec00d30fd07eec44800a83ef611c00541f3801a34fa0f6d887001507aec25800a83d35f4400541e7801a5f320f2c00d2f75077eb60800a83a75ddc00541d1801a52ca0e7d53900150736b85800a839300349ae41c592be002a0e1c9a7001506feae9800a837b0034a1841b9801a1b920dac943001506c6426800a835f49dc00541ab899e002a0d0c6ad0015066e353800a83331bec00541938e02002a0c8c69d00150636344800a830f003464b4183801a2dda0bfc00d16dd05f60068b6c82f3003461d4175801a2b420b2c00d1559058e006838882bf00346704159801a0b820a9c00d03f5053e00681fe829b003452e411f801a299208bc00d14c5041e0068c428203003462240cf801a299a061c5d10015029e00682da814b00345bc40938d56002a03bc6b3001501ae358800a80cf00345ec405f801a2ca202ec6a90015015e0068b56807f003464d403b801a327201cc00b001a00ec049803f0022007402f86a92e0a054401c82db00ee10fc11095ea8073002c0068011007e024c01d8151032a5c14345889700ee4e7416d971d081e09a42bf80670072017402b910102022a24390872326321cbc12280a71f3d019e00680112e0a4e74207958318a6054c094807880bf002c006868b112e01dc2218441134e1ab402f83bd2b064d7c9ce82db2e3a1b14363806b18a654ac0918125064a071406193648077002c033809322f200fc8e9814d00220074345889701b2033c0ca803b06ae0c2484c910f27e2068405290dd0e42073409087470eb64c640b18175275603ec969814e81f700341ef8b40819f00340ff910e807745e48df82b1032a033ca398fbb014a00ec390872326321cbcb488241014e45341038322819f002c02b868b2e0a51446299636814b51cc7dd803b1511024e005803f00ce004400e80a50d160c0c1838897239e46fc354910f02a206d40d881a1036606540ae94731f76) (q (ReplayFast.packedGroup 6 0x5142fc8025001e591400bcb9304422cc200ac6b701b2032c00a8bb11692285455a4015805e036c0a881ab04ca03fc80c80cb0d6e578406c85bd032612ac00a85f9004a003c57d84bd15625a1440280810f5201fa00ac0db01961adc06c81931576060c5a7884311fe57746a7808116c9001e0988115000e007c0618105002e00cc86d831f1f0a101400a803d008209cc29e91252242445c36c80de808301b4891403d851a03d406c806d15dd00ce00380c305be1b1c3628017006600f40ed8262807b00bc00b800701860b7c019816b003e041411686c50d861ccc18f80091f0a100c6299327208251a2019c6c70d8a0414c0380a905e20c7a00fc007003a007c363835305be030c2e180be803f005c00f81fb063600cc003802f2886134c06180a905bd007e0198007002a005c00f81050b3609342d685a505be042421f82cb0d8a0f3c94f988b300e510c67581f30e660ddc06c9635007a0142019c007002a005c01981d903c205ec18d859b0b5a0424024843e8067001c00b8105006616442cd8213063500ce00b8007008209340194041820a0c6c1ac821280670b7c3628007002a005c00f8105049e16b42d28109087e0b2c0b3988b07221ccc0198ceb015e536c24f853a8067005c39986c5002a0414030805b05560aec113813b062e05a44828b2702920d6c117401f820a11fa00bc015000e045406182df0d8a1b1c019826300820bb4ba5824d002e0a442d6829f087e079c1e0801e802f001c08a80c3002e0a3400e806d2401005e003811501860b7c361801701ba63aa00bc007022a030c16f86c70d8a00cc1318041300e492400b404185be058c0dc824f2d3a5d22019c007022a030c16f822d0d8e1b140ee81e3300e3d2c178924900f1005e2b281d2802b001c00b80332bce00bca0495af2baa0074bda8a69002a40e403a8077172d00ce061817305bd005e003802f022a030c21a814f003a005cbc892a90e91005e0a8814f2ded00560a181b1003a05140644007820a001c00b801524765604b52930126b219ac10b827a802b001c23b80170176041408a802f002a1d2421c842d003a381488c8ee521fe446c020857301b20ec4b20827d2c86065410194511f021194a058731265e1f3caac88b907a1005e08282bf000e04bc0a7847704a255a4018803505de0c7c0ad828f07360f9a003c1310066001c0c4801727024e0c0278070800f436c0988033000e03140cb80c102ce01a413980a522190316019912081531b14363923f01ed00ce0038131005e05ac13c944303b60074060825f032e02a2003d0db026200bc062810b02d60afc0fe82792886076c57e80310066030420796a500e209448ae8ec7000e02fc0a485172c65042e09b813101ee042c099822b221a448406f821d06a60df41aa80ed0a2e050a085c139224903de3628c7c818b04e406282792b7e4112062d007224a07b443940bb822a00bc00a83cf08660b7c36286c7017626dc12a82f3243e053c5109006817700bc08a843305be1b1c3628435079e005405d964d07821ccc1ab80c5129a079400f8270818b19c40a782f304fa17e490f80c481770454017843501760afc07b82f1009103de08282d2817700bc08a843305be1b1c36286c3020a049c07b95ab01760efc09a9327021504d616f810507d6016c1088395025d03de08a802f086a0f3c00a814f05e609f409a867101ed04d60178115020a10cc39283e307c2042e62982d28177049c05d802f022a10cc16f86c70d8a10d40f2813503fa590c0858399054204ea085c01d079e005433892f9074a1adc08585bf1e7d04d6017811508660b7c36286c72b561b0c082853d01fa02bcc5f93c3072211fc06e9928824f0414c45812705a502ee08a802f086a02ea07bd21f021502ee07b810508ee0e5410a812f0093622c13d4015841600540ab8a911a8231dc6b581450d6e4d041d08357056617f4a158c12802b082c00a80df0a362d345d18a9b028604d40248b1e802b00545518d85174a02ec64740158416083c5d180151535083e10594f72ff1082e5d98c8b1b02363455098811aa100ae015838283db03dc07c86228383207c1c986350a9506f645780e502de2a320d8d7d5003902fe05382352f5a0adc8a5402d86a6182405f802c835f09ac1cc8f27077e3d8a0c8d12f046905ce9e9828b04dd05665988b25165e353c13a413b846a062c152914a826305440a780db200d0456269802e81ff3b4ca028ebb207203be1e3801c814b2ce416880a4816f0b3c15b862f091102a605b91fe805f03fc01740778b860072035c3b7168900be017985900ee06bc061818d00d60a0400e80a9022a49acaf3829c815304c4b7d80a8805f01dc0d780c30b32478c0178231003a0454098402f80ee06bc2cc91e30b36001c0c6806b0d8e1b0c06185bd0afe46dc0178131003900be7338e632bce00bc7e3813b22b101de105807723ee536c00b813302b2616203bc20b00ee2ecc06f851b178901de10581b1045646dc0e0807723c603bcaa5407780ee47e40d8820b045646dc0b98007037a07b40c886c50b0e162c107821d859e146c15b420f800e082c11591b70a26399c7318269041e469499185e904c203e48f681d1003a429c18e8635015e0b9426f41ed8416037a0e0c51304161b0c36786070bbe01ac07882cf0cc6148405741738416) (ReplayFast.packedGroup 6 0x64c0a78173005e1b1c2208443080651ecad995eb01720aaa01fc18d0342064c017828d029e00b41f281c300c900e60b78b8b030900c62fe9798805f06340d081930386029c0a78173005e00c413b82a5059e00e4af082b704a6309201cc2d100822cbcc408b3480633c0c8e783c323a900be017818d0342064c0a78173088500be1e780d92bc2005c06f86b71a9e056435f87c72ce60474075817e800b005c0618031000a00f406f80cb166e1adc02c4005800a001c01f8039006208d4053819b002e015c54a985505d2020c0174057800e00e401f819b006208d405381dd05d2015a002c007007e00c401c8235014e030c00b8105000a07e40308a95064a0bb411b8fbd05860242030c007020a0c040664057802e037c0e88fbd165e017c592844d164d00fe003819b007200fc28881b7062900fe003810f0336053c0a9850d2e9900e606183e500a200c405380c3009d00c600380c3033600fc018824b020a0f9400f85a10072015a027c3e5009d015e11d813d002e09040658a95001a04b476283c720a100fe00b8221029e04f411d808104822a54065800d2062037c02b835b007e2aaa02bc11d02ca015c141844a801b005c512808502820d6c0064031800e00c40cd824880a3030c2cc801e809f294478b4031851a00b406181fd020a0f9400f85a1006200e617682a880630a3400b828f025604b2011c18b047d005e06c8031007200045a68023002e070c2de81992bc22cfc08e86bb1cf20a645a28221164900e601880230332041401c827f0246013caee957c809f008c0cc810502461aec33a8001028605140bf816d172100e601c81450046066408281231a9e55f201cc17f004619d400b81c30b7a06640828123057a2cbc35d85fd05b500c601880170002053c06c8039155250ec0434039802e00040a7803101b200e409f9010807303640b280010332041455c96210195008e011810505da0dfc0e581b5064a179c187403182a2091c018819902a204dc0828051009e00e44bd957d0246036201cc355062a06ec01c404f80a200c409b8199020a1ae4027957d024602b2027c051006200040218199020a17e40278a4680a300c40a88137033201842888315037600e41b780508073181401c40618062000400b8043038616f403086bb186630ac1588b5c80c3005c0e185bd169e2d1c158806b17b90146af097470ffe22545a3403182a209fc0cc9705002e00c42dd8607020a0ad4af5835300e65a9c022404f85262e9201ac11d02fe08bc8a44031802e57540e18fbf2e0a066402282b9037d009e25181788047001c00b81c3060e06d43f8940d000e041400b81c3060e06d43f881a3039a008c1238db90446087c01a803100020e6c1b6836506c217cc36881e48047001c183830d020a005c0e181b50fe2068c0e689a30002053c7828f550446087c103803500620e6c01e836d0be6181c0538a0f1ffa400c8028ff72012048419682a30ec1005e06c8001009e039c011805100c217f42fd8017011217ec2fe802700d1005e0cc801680d303642a2881f00d209fc5a280d1172101a606c8b2501a22cba013c5f91222144c28a820905ae009caee4061abc20004157804880a3036402b80fb02ad008e00380010126032c0a7815101b6404c01183a11a61008e3188022809f001caf08001012606644e382472e52029c0a78151007a036c2898dc72026401459a86332b61012606c8b4d175e09d45d1404185a22c9201fc001010e010401f86b70d76193c65b9595186d00fe0888087007e00042fc80d501be1dbc19a819f167e028c07180eb2e862d6a020c111059a0bb4020807b00021adc06f403f8002064c0aa803f0d7230041a783b28083064c2fb81ad2aaa533ca4782612d4a078ca66403f82aa00040c980df169e23fc5b280812bba01ea01ec15104d2036c01e80a705a2373c020803f010d010611a9685202d00fe2fe9761303100f606d817f023a09a401dc157045e09b2019d8c720a500be7de8236803f001c02280930ff1007624a80f901d218143c64007803a026c00381c5003e030c0a58385070e00cc07e8007038a007c0178433000204c4199803a806700740038001026202d401d401d805e001c0e2801f003a10cc019809f01425f6cac082c905c23acc04a8930806700cc01dd5dd0076036400381c5003e030c0a5837f01cd00ee01d8007038a007c061814b06ae57849b7403b800e071400f80c302ae05fc01d811f029a512c067403b803e05fc0ab8007038a030c0a5837f0076061cb1181788077001c00e80010582007c0bf8157000e0714061814b06fe588c0a2803f2d8600ea019c007038a007c061802f02960e141c38001086610e4082847503d203f401990b703be18142f292f10426053c0c74033800e071400f802f0866046200fc0070002045200ac22107c9001e0038265005e06ac06f85d701b2064c00a850f003e2e945a78145074600bc0d580a702aa40acaea8fbf1dfe03bc8d8401f8326005428782650b7a00bc0d585f9003e2d1c0818047172206440d780a7057a61448a5401f8bf21adc0c98015003e00bc0d584ab004a00cc08e975b2eae2d1411082e9014e2c9416891b1139615941ba959a806700bc0d5802501b209942de8145097a2004402881b0f5208f200fd5e1005e036413285bd0356064c5cf8bb11692))) (q (ReplayFast.packedGroup 6 0x5d2018c023023a008c00b80df167e62643df87fd06b600ac0118b47011e2d1401880b1169900c65a3819304422d24add8aa8805700ac01180a7028e2c945a38b4f00aa00948e38fbf206500ae0118017020a0814015817f02ae019c08085fd098100ae0158c7117ce31ecaf19672805701045a6802b119e3192015c6b70ce64b6c0188be0804700ac0c98105040a008c0bf8157095600a435b803502fe060c14185f92eb605840be822102c900d6011803b02fd00ae011817f005600a400f80d12ba2207c43d97150a36055a017c32f02ad00ae011802b006e05fa015c5f902bd008e01a802f004600a435b802b175e08ccb11822900362d8a01bc275175d00d60178035006e25ec00f4037806e00d401e8158806f00d40c9802f05d2007c2fe8b2705ce0a2201ac225005200dc01a88ff16bd00de0c9802f00521adc021850d05aa00dc84288ff0bf22d92021c01f2c46295c2fd8b5b0452006a01bc2d511fe2aaa01ac34b05da064c00d8261299e0df4b52971f021900be0118ba3020a0814017860700462e8c09480ca805f0af45d29851054e0a1a011c029002e00bc01486b701a21efc011402f91fe19d401787a105fe08a435b802f104a17f401a851b29f602cc50240359956006c604402f903e151428d8b9e80575e1c569965c804742ac06881c08043005c5d5401f90660e8200ec01f003a2d8a00fd57d0cea1ae45af85152b6100769a492c10cea0bf4ba3401b8c0e0082003c0d3000d00661568006802b0c1400340118336001a004c093000d000e02e80068003001c0048093018656bc00083e500a2013c0038009018656bc00083e5012601142d080a724ce0b241408b7f0031000600a80010006004401e801b000e00240498003002a14340cd85550c12025a00ac003029d004600380090186066c04985bd029e00f400b808101e2032c59b8005804a0bd2001c0070012030c0018f1d0336088420695af01263efc00894430009004605382a50045000e00380090126030cad780450b324a1400140098022053c00483550d720054288897b002e578400e8043005654b4ad88517095a55c402d825c803b001c00880150012005c0a795e106aa1ae4288897b034e063417688af0aca0d5c18385b30c16037c1e980488013004400a814f031a00d4368834d001232840178011002a00d402b814f069a5784021801d304a25ec01580612a5900760038011057e005416c8035002e053c1a681b70366002402681fd13820a4402184a90da2154c1339425088a0c3402b81a5046a007c1e787b9003a0f544bd9571005500767a080ed0a2e145418b8c168013001c00b8011005e053c01a834d051e06cc12c82bf002a0b640db81a50da208d40fe818d2aa600dc02583251d9a5a741138009284a4104c12801d0035012e0fe814f05ba51e4978897b00c900de008814f006a00541a686d1127616b4c754035800e00bc02e815d000e00440a7804b031a00d401b8303033a05dc00fc43f003d00de2b3802f002206342db840309a500d62fb8011029e012c00a803701b2018c07a803505da0d142f0894880c700440a785f700d20bb403181e680d30054032c0d9006b005c06f86b72bc220943df8035071e2b7cc4c90ab167d006e00d805e80c700440a7818d030206142b2839b0119012e9e992a5043607640e34037800e0c0c183801500220afc0a7818d006e0cfc1a080e50aca0bac0c0839a806f001c126830d0bee00440a781ff057e005416c804b006e578411a801700ae010c02c95b10a2603046be851704ee052477a81712115012e003801500960c0c2fb8011029e0634af0805700b2033402180572a5a08d42549571079e018c030c05b045e009c8a480d880b7005cbcc80b704ed01660bf82bd2f31015e00b805a8057005c021817f00560162025c02f00220054025988b09a6001caf081370bee005c21f80d70952015c02dc6b701e5015e41292650f7e05fc15e8392809706342b28202802b00440a7801505da012c0d394ce8097001c017801103aa053a01fc35507450056003802f0022053c02e8221002200545c8802b802e561401f8ba2802b001c0178011029e0174af0801500521adc015803f16c60bf4025403fabc239e2015c6b71cf22d32014c01701bd005600b80df002a2da497c82fd028a0e8c96b8354802b1adc434924500de0e840a28a7b015629e2008c007005e01740c682050a9e1544ad78011250a00540d4802b03b200a412494568053001c017818d040a153c2a88011250a56bc00a81a9005607c486d93d500ba0bb40d682a90bee03a41258245030a036452880292eae2e4200ec31701b1006e06f80d900ae2c9200ac02f031a081400892852b5e15442a78565002a0194015812500360bb4046819d05520e6c089824a803715940c681250db615940f781f5007e49e449d85f4802b0f94a3c94d500390046003818d040a56bc017805d009a007c10c83e5003600440f781f5002a0182008c007031a081401795af003e3efc02683970022086402d83e502ee154411d803d141e02f4b0b81c905290046008806904020f0c75f40699d920f2482c4065813a0284c01802a80c349e41748a8680970384025811680b30af46948ca30f46348202bcb27089a2cba01fc18d0aca36c2017c02f031a06840c9828d029e00b401f818d0342) (q (ReplayFast.packedGroup 5 0x353c007400d802e037c006801900222e4402380c6802303640a295dd003d003e35b90ab1749003600180150186005c06f80d92bc200340a28ba700a6075a006c019001608a400d8003002a005c06f80d92bc200442de800d007e092400e400d8d6e032c00680e1001e2d6a00cc00b0452006c00a801701be1adc06c825b019600640708aaa80332bec0708b5e801b00340c14015802e037c06c800b045217e40c18ba500360514006c8ff16c9002e00b800a8003047400089a50c1a2d42005c0df0d6e002c00185bd001a2cbc5a382571749003606f86b700160364006811d00be05142fe965c801b002c06f80d9001a2c9452b8b30801b19cc35b80988017002c35b80288017000c2de800b168e2d3c162928d16a2030c012400b801a03640018011001216f400a85f92bba08840054015a33a45245d2400d8006004412480030012036c0a8965d0bee577400681f7012e073a006c0030012175c000901080070364001800d028a005400b867500321adc0bf8ba50bf2014c9b74019800600340a280150d6e19d402c85fd0bf2303200ac003001a0514010401381be619c08e400d80320d5c0018013023600aca15800c8027005c00c8013169a0d5c00a802702fe008c0174027823a005c00c8013169a00541ab80230052004c5a684ab0032041428d97d70d060d6c2a2860b0c1a208461a880b305a132a011c2ed037900561ab8c7b02ae31941ad8c2f00720bb44574013802604141028146802704141028029032600640018137002a004c0238023023600ac22e80810019008ec6395af27a65ed45a24015823a0414102802900320d5c001835b002a00040098047004e008c59f4027832600ac042808108b90056014801906b60d5c00181371de2436c00a8027005658440424027915e2cfa011c34d000d006600b800300322d340118a2502360504a7d8ad88047005c00c802301be2d3401394fb02ad009e35b94fb17c224943398c648047005c06f8019169a01f40119449051a00b2011c4a3004e58b462c40198032005c01180de805700f450740238d6e5784b5d811c8033000c11280da8007000c01486b7003200ac011942b00360d5caf08229169e24842fc936f020d006600b80230056000c00c81eb169a037c5a392db169100660a3987d168e2d3c01280192baa00ca00cc00100323efc89540038046005c0828031040a2d34001802f16924b6c06f402f98e230b4a7c8c648007008c0828205169a00ac00b8101005e00d400181572fae183408380012275000e1028b4d0006055cbeb860b0c1a041c30383a30aca51a4110808b06a900d60bf820d02ad00be5a6817f005e) (ReplayFast.packedGroup 2 0x52000c0058001164a2d1c2de8b4f000e030c00240078dae2d44004835700260d2c00340098c1a1a042fc95e1278900060058003001216f41348055014e003406f80012221003602a811d2bc200242de8e570531002e0058017001a037c35b80d91a9e003c8559850801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35598 : (runProg 6 (evenMask 217) (s35598,get4 s35598 0) p35598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 54] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h44 h46 h56 h64 h76 h84 h90 h91 h104 h106 h107 h114 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s35598 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R Z7063 u104 104),(R u1 Z4 1)⟩,⟨Z808,(R Z4691 u114 114),(R Z7768 u28 28),Z808⟩,⟨Z1792,(R Z5258 u106 106),Z1792,Z1792⟩,⟨(R u62 Z2790 62),(R Z6294 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z164 u20 20),Z3885,(R (R Z7198 u16 16) u44 44),(R Z164 u20 20)⟩,⟨Z1105,(R Z4858 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5392 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3029 57),(R Z6638 u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4154 u20 20) u84 84) u107 107),(R (R Z7406 u16 16) u104 104),(R u7 Z335 7)⟩,⟨(R u91 Z1368 91),Z5000,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2345 u125 125),(R Z5672 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3302 126),(R Z6834 u104 104),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z631,Z4394,(R Z7591 u28 28),Z631⟩,⟨Z1594,(R (R (R Z5128 u20 20) u84 84) u106 106),Z1594,Z1594⟩,⟨Z2619,(R Z5838 u114 114),Z2619,Z2619⟩,⟨Z3505,(R (R Z6936 u16 16) u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3760,(R Z7097 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z851 65),(R Z4746 u76 76),(R Z7826 u104 104),(R u65 Z851 65)⟩,⟨Z1831,(R Z5301 u114 114),Z1831,Z1831⟩,⟨Z2869,Z6390,Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4010 u76 76) u106 106),(R (R Z7253 u28 28) u44 44),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z4889 u76 76) u114 114),Z1129,Z1129⟩,⟨(R u56 Z2042 56),(R Z5523 u107 107),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3106,Z6702,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4186 u20 20) u84 84),(R (R Z7450 u16 16) u28 28),(R u1 Z398 1)⟩,⟨(R u91 Z1391 91),(R Z5042 u114 114),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2413,(R (R Z5708 u106 106) u107 107),Z2413,Z2413⟩,⟨Z3351,Z6861,Z3351,Z3351⟩⟩,⟨⟨Z679,(R Z4474 u106 106),(R Z7639 u44 44),Z679⟩,⟨Z1646,(R (R (R Z5149 u20 20) u84 84) u106 106),Z1646,Z1646⟩,⟨Z2649,(R Z5990 u28 28),Z2649,Z2649⟩,⟨Z3564,Z6969,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R Z7134 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R (R Z4767 u20 20) u76 76) u84 84),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R Z1869 u104 104),(R (R Z5346 u90 90) u114 114),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2936 57),Z6486,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z294,(R Z4060 u90 90),(R Z7295 u16 16),Z294⟩,⟨(R u71 Z1169 71),(R Z4921 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2200,(R Z5576 u114 114),Z2200,Z2200⟩,⟨(R u126 Z3200 126),Z6742,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z453,Z4247,(R Z7491 u28 28),Z453⟩,⟨(R Z1496 u125 125),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2454,(R (R (R Z5755 u106 106) u107 107) u114 114),Z2454,Z2454⟩,⟨Z3388,Z6887,Z3388,Z3388⟩⟩,⟨⟨Z700,(R Z4562 u106 106),Z7705,Z700⟩,⟨(R u65 Z1694 65),(R (R Z5171 u20 20) u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2668,Z6098,Z2668,Z2668⟩,⟨Z3616,(R Z6993 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R Z7164 u104 104),(R u65 Z71 65)⟩,⟨(R u117 Z1058 117),(R Z4830 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,(R Z5371 u90 90),Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R (R Z6550 u28 28) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4123 u20 20) u84 84),(R Z7356 u28 28),(R u71 Z318 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4950 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2310,(R Z5632 u114 114),Z2310,Z2310⟩,⟨(R Z3235 u64 64),(R Z6779 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4291 u90 90) u114 114),(R Z7541 u104 104),(R Z517 u27 27)⟩,⟨Z1569,(R (R Z5107 u20 20) u84 84),Z1569,Z1569⟩,⟨(R u57 Z2515 57),(R (R Z5796 u107 107) u114 114),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3446,Z6905,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z742 71),(R Z4618 u107 107),(R (R Z7749 u28 28) u104 104),(R u71 Z742 71)⟩,⟨Z1739,(R (R Z5199 u90 90) u107 107),Z1739,Z1739⟩,⟨(R u117 Z2749 117),(R Z6154 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3663,Z7020,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R Z7073 u16 16),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),Z4731,Z7801,(R u1 Z814 1)⟩,⟨Z1814,(R (R Z5268 u106 106) u107 107),Z1814,Z1814⟩,⟨(R u126 Z2818 126),(R (R Z6329 u16 16) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3975 u76 76),Z7203,(R Z189 u76 76)⟩,⟨Z1109,(R (R Z4866 u76 76) u106 106),Z1109,Z1109⟩,⟨(R u7 Z1990 7),(R Z5402 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),(R Z6654 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4163 u20 20) u84 84),(R (R Z7418 u16 16) u104 104),(R u7 Z341 7)⟩,⟨(R u91 Z1373 91),Z5011,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u126 Z2382 126),(R Z5678 u107 107),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3317,(R Z6841 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z641,Z4418,(R Z7595 u28 28),Z641⟩,⟨Z1603,(R (R (R Z5132 u20 20) u84 84) u114 114),Z1603,Z1603⟩,⟨Z2632,Z5852,Z2632,Z2632⟩,⟨Z3522,(R (R Z6941 u16 16) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3773,(R Z7113 u104 104),(R u65 Z27 65)⟩,⟨Z864,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z7831,Z864⟩,⟨Z1847,(R Z5328 u90 90),Z1847,Z1847⟩,⟨(R u56 Z2882 56),Z6402,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z269,(R Z4019 u76 76),Z7265,Z269⟩,⟨(R u7 Z1139 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z5541,Z2083,Z2083⟩,⟨Z3116,Z6717,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z422 65),(R Z4192 u90 90),(R Z7459 u16 16),(R u65 Z422 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5060 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2430,(R Z5716 u106 106),Z2430,Z2430⟩,⟨Z3357,Z6867,Z3357,Z3357⟩⟩,⟨⟨Z683,(R Z4515 u106 106),(R Z7669 u44 44),Z683⟩,⟨Z1654,(R (R (R Z5155 u20 20) u84 84) u106 106),Z1654,Z1654⟩,⟨Z2656,(R Z6010 u104 104),Z2656,Z2656⟩,⟨Z3570,Z6973,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R Z7141 u44 44),(R u1 Z43 1)⟩,⟨(R Z943 u27 27),(R (R Z4785 u76 76) u90 90),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1894 u53 53),(R (R Z5353 u90 90) u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2941 57),Z6502,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z298,Z4079,(R Z7300 u16 16),Z298⟩,⟨(R u71 Z1175 71),Z4929,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,Z5607,Z2207,Z2207⟩,⟨(R u126 Z3204 126),Z6746,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z461,(R Z4262 u90 90),Z7510,Z461⟩,⟨(R u126 Z1530 126),(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R Z5762 u106 106) u114 114),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩,⟨Z3424,(R Z6891 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z704,(R Z4583 u106 106),(R Z7713 u104 104),Z704⟩,⟨(R u65 Z1701 65),(R (R Z5177 u20 20) u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2678 56),Z6114,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3620,(R Z7000 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R Z7168 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z4838 u76 76),Z1076,Z1076⟩,⟨(R Z1949 u46 46),(R (R Z5375 u90 90) u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2962 121),(R Z6562 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7365 u104 104),(R u71 Z322 71)⟩,⟨(R u57 Z1244 57),Z4971,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2320 u46 46),(R Z5653 u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3254,(R Z6786 u16 16),Z3254,Z3254⟩⟩,⟨⟨Z548,(R Z4310 u90 90),(R Z7548 u44 44),Z548⟩,⟨(R u91 Z1580 91),(R (R Z5114 u20 20) u84 84),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u121 Z2548 121),(R (R Z5805 u107 107) u114 114),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3454,Z6911,Z3454,Z3454⟩⟩,⟨⟨(R u71 Z749 71),Z4643,(R Z7753 u28 28),(R u71 Z749 71)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5224,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2761 117),Z6163,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3672,Z7025,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3737,(R (R Z7078 u16 16) u44 44),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z4737 u76 76),(R Z7809 u104 104),(R u1 Z825 1)⟩,⟨Z1818,(R Z5276 u106 106),Z1818,Z1818⟩,⟨(R u56 Z2833 56),Z6358,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨Z194,(R Z3983 u76 76),(R Z7217 u28 28),Z194⟩,⟨Z1119,(R (R (R Z4870 u76 76) u107 107) u114 114),Z1119,Z1119⟩,⟨(R u7 Z1996 7),(R Z5410 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z6675 u44 44) u104 104),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4168 u20 20) u84 84) u114 114),(R (R Z7440 u16 16) u44 44),(R u71 Z363 71)⟩,⟨(R u91 Z1377 91),(R Z5019 u106 106),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u126 Z2394 126),Z5682,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3322,(R Z6845 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z649,(R Z4431 u106 106),(R (R Z7623 u44 44) u104 104),Z649⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z5138 u20 20) u84 84) u106 106),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2640,Z5868,Z2640,Z2640⟩,⟨Z3530,Z6953,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3780,(R Z7124 u44 44),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R (R (R Z4757 u20 20) u76 76) u84 84),(R (R Z7844 u44 44) u104 104),(R Z887 u20 20)⟩,⟨Z1854,(R Z5332 u90 90),Z1854,Z1854⟩,⟨(R u56 Z2890 56),Z6418,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z286,(R Z4042 u76 76),(R Z7273 u104 104),Z286⟩,⟨(R u7 Z1146 7),(R (R Z4910 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5549 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3120,Z6725,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z430 65),Z4212,(R (R (R Z7479 u16 16) u44 44) u104 104),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R (R (R Z5064 u20 20) u84 84) u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2441,Z5736,Z2441,Z2441⟩,⟨Z3375,(R Z6875 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z689,(R Z4531 u114 114),(R Z7689 u28 28),Z689⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5159 u20 20) u84 84) u107 107) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z6030,Z2660,Z2660⟩,⟨Z3594,Z6979,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3833,(R Z7148 u44 44),(R u65 Z63 65)⟩,⟨(R Z966 u84 84),(R (R Z4794 u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1903 117),(R Z5358 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2945 57),(R Z6514 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4087 u107 107),Z7314,(R u7 Z307 7)⟩,⟨(R u56 Z1197 56),(R Z4939 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5612 u106 106),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u126 Z3208 126),Z6757,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R Z4271 u90 90),Z7520,(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1542 126),(R (R (R Z5083 u20 20) u84 84) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2493,(R (R Z5774 u106 106) u114 114),Z2493,Z2493⟩,⟨Z3430,Z6895,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z720 7),(R Z4590 u107 107),(R Z7724 u104 104),(R u7 Z720 7)⟩,⟨Z1714,(R (R Z5185 u20 20) u84 84),Z1714,Z1714⟩,⟨Z2700,(R Z6130 u28 28),Z2700,Z2700⟩,⟨Z3641,Z7009,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R Z7188 u16 16),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R Z4843 u76 76) u114 114),Z1088,Z1088⟩,⟨Z1969,(R (R Z5381 u90 90) u106 106),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6594,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4138 u20 20) u84 84),(R Z7383 u104 104),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4983,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2328,Z5658,Z2328,Z2328⟩,⟨(R Z3258 u125 125),(R Z6791 u16 16),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z609,Z4379,(R Z7560 u104 104),Z609⟩,⟨(R u91 Z1584 91),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2576,(R Z5817 u114 114),Z2576,Z2576⟩,⟨Z3488,Z6920,Z3488,Z3488⟩⟩,⟨⟨Z794,(R Z4651 u114 114),(R (R Z7760 u28 28) u104 104),Z794⟩,⟨Z1767,Z5233,Z1767,Z1767⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6174 u16 16),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3679,(R Z7029 u104 104),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R Z7085 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z843 65),(R (R Z4741 u76 76) u106 106),Z7815,(R u65 Z843 65)⟩,⟨Z1824,Z5285,Z1824,Z1824⟩,⟨(R u117 Z2864 117),Z6370,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3995 u76 76),(R Z7243 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R Z4882 u76 76),Z1125,Z1125⟩,⟨(R u71 Z2019 71),Z5513,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6694 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4181 u20 20) u84 84),(R (R Z7445 u16 16) u28 28),(R Z386 u104 104)⟩,⟨(R u91 Z1385 91),(R Z5030 u114 114),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,Z5692,Z2406,Z2406⟩,⟨Z3333,Z6857,Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4443,(R Z7628 u44 44),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1638,(R (R (R Z5142 u20 20) u84 84) u114 114),Z1638,Z1638⟩,⟨Z2645,(R Z5970 u16 16),Z2645,Z2645⟩,⟨Z3545,(R Z6961 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3787,(R Z7129 u28 28),Z35⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z4761 u20 20) u76 76) u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1864,(R Z5340 u90 90),Z1864,Z1864⟩,⟨(R (R u56 Z2899 56) u64 64),Z6442,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨Z290,(R (R Z4052 u20 20) u84 84),(R (R Z7283 u44 44) u104 104),Z290⟩,⟨(R u71 Z1161 71),(R (R Z4914 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5560 u114 114),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6737,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z443,Z4223,(R (R Z7483 u16 16) u44 44),Z443⟩,⟨Z1485,(R (R Z5068 u20 20) u84 84),Z1485,Z1485⟩,⟨(R Z2450 u107 107),Z5745,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3382,Z6881,Z3382,Z3382⟩⟩,⟨⟨Z693,Z4551,(R Z7694 u28 28),Z693⟩,⟨(R u1 Z1675 1),(R (R Z5165 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2664,Z6079,Z2664,Z2664⟩,⟨Z3611,Z6986,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,Z7156,(R u65 Z67 65)⟩,⟨(R Z1049 u53 53),(R (R Z4816 u76 76) u106 106),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1919,(R (R Z5364 u90 90) u107 107),Z1919,Z1919⟩,⟨(R u121 Z2949 121),Z6526,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4115,(R Z7338 u104 104),(R u7 Z314 7)⟩,⟨(R Z1229 u84 84),(R (R Z4943 u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5625,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3231,Z6771,Z3231,Z3231⟩⟩,⟨⟨Z493,(R (R Z4278 u90 90) u107 107),(R (R Z7527 u28 28) u44 44),Z493⟩,⟨Z1555,(R (R Z5103 u20 20) u84 84),Z1555,Z1555⟩,⟨(R Z2504 u104 104),(R Z5788 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3439,Z6899,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4598 u107 107) u114 114),(R Z7742 u28 28),(R u71 Z733 71)⟩,⟨Z1726,(R Z5195 u90 90),Z1726,Z1726⟩,⟨(R (R Z2717 u84 84) u120 120),Z6146,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3647,Z7014,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z156,Z3881,(R Z7193 u16 16),Z156⟩,⟨(R Z1100 u30 30),(R (R Z4850 u76 76) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z1974 u104 104),(R (R Z5385 u90 90) u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3018,(R Z6615 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4147 u20 20) u84 84),(R Z7389 u104 104),(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z4993 u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2336,(R (R Z5666 u106 106) u114 114),Z2336,Z2336⟩,⟨(R Z3263 u125 125),(R Z6808 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z625,(R Z4384 u106 106),(R Z7583 u104 104),Z625⟩,⟨Z1589,(R (R Z5122 u20 20) u84 84),Z1589,Z1589⟩,⟨Z2584,(R Z5826 u114 114),Z2584,Z2584⟩,⟨Z3498,(R Z6927 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z804,Z4671,(R (R Z7764 u28 28) u44 44),Z804⟩,⟨Z1787,Z5247,Z1787,Z1787⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6245,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3696,(R Z7043 u28 28),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3713,(R Z7070 u16 16),(R u1 Z5 1)⟩,⟨(R Z809 u76 76),Z4702,(R (R Z7787 u44 44) u104 104),(R Z809 u76 76)⟩,⟨Z1794,(R Z5262 u114 114),Z1794,Z1794⟩,⟨(R u62 Z2792 62),(R (R Z6310 u16 16) u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z165 u20 20),Z3886,(R Z7199 u16 16),(R Z165 u20 20)⟩,⟨Z1106,(R (R Z4860 u76 76) u106 106),Z1106,Z1106⟩,⟨(R u7 Z1984 7),(R Z5395 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3030 57),(R Z6639 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4155 u20 20) u84 84) u107 107),(R Z7409 u16 16),(R u7 Z337 7)⟩,⟨(R u91 Z1369 91),(R Z5002 u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2346 u125 125),(R Z5673 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3303 126),(R Z6835 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z632,(R Z4399 u114 114),(R (R Z7592 u28 28) u104 104),Z632⟩,⟨Z1595,(R (R (R Z5129 u20 20) u84 84) u107 107),Z1595,Z1595⟩,⟨Z2620,(R Z5841 u114 114),Z2620,Z2620⟩,⟨Z3506,(R Z6938 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3762,(R Z7102 u104 104),(R u65 Z24 65)⟩,⟨(R u65 Z853 65),(R Z4749 u76 76),(R Z7827 u44 44),(R u65 Z853 65)⟩,⟨Z1834,Z5305,Z1834,Z1834⟩,⟨(R Z2876 u120 120),Z6394,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z247,(R (R Z4011 u76 76) u106 106),(R Z7254 u28 28),Z247⟩,⟨(R u7 Z1132 7),(R (R Z4893 u76 76) u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u56 Z2044 56),(R Z5532 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3107,Z6710,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4187 u20 20) u84 84),(R (R Z7451 u16 16) u28 28),(R u65 Z415 65)⟩,⟨(R u91 Z1392 91),(R Z5046 u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,(R (R Z5711 u106 106) u114 114),Z2415,Z2415⟩,⟨Z3352,(R Z6864 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z680,(R Z4475 u106 106),Z7641,Z680⟩,⟨Z1649,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1649,Z1649⟩,⟨Z2651,Z5998,Z2651,Z2651⟩,⟨Z3566,Z6970,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R Z7135 u28 28),(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R (R Z4768 u76 76) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1870 u104 104),(R Z5347 u90 90),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2938 57),(R Z6494 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z295,Z4067,(R (R Z7297 u16 16) u28 28),Z295⟩,⟨(R u71 Z1171 71),Z4925,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2202,Z5586,Z2202,Z2202⟩,⟨(R u126 Z3201 126),(R Z6743 u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z454,Z4251,(R Z7496 u104 104),Z454⟩,⟨(R Z1497 u125 125),(R (R (R Z5076 u20 20) u84 84) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5756 u106 106) u107 107),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3390,Z6888,Z3390,Z3390⟩⟩,⟨⟨Z701,(R Z4563 u106 106),(R Z7707 u104 104),Z701⟩,⟨(R u65 Z1695 65),(R (R (R Z5172 u20 20) u84 84) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u56 Z2671 56),Z6106,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3617,(R Z6995 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z87,Z3864,(R Z7165 u104 104),Z87⟩,⟨(R u117 Z1064 117),(R Z4831 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1936,(R Z5372 u90 90),Z1936,Z1936⟩,⟨(R u121 Z2956 121),(R (R Z6553 u28 28) u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4124 u20 20) u84 84),(R (R Z7357 u28 28) u104 104),(R u71 Z319 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4951 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R Z2316 u46 46),(R Z5638 u114 114),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3245,(R Z6780 u16 16),Z3245,Z3245⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4292 u90 90) u114 114),(R Z7542 u44 44),(R Z519 u27 27)⟩,⟨(R Z1574 u27 27),(R (R Z5108 u20 20) u84 84),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2530 u53 53),(R Z5797 u107 107),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3449,Z6906,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R Z4619 u107 107),(R (R Z7750 u28 28) u44 44),(R u71 Z745 71)⟩,⟨Z1751,(R Z5200 u90 90),Z1751,Z1751⟩,⟨(R u117 Z2755 117),(R Z6155 u44 44),(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3665,Z7021,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,(R Z7074 u16 16),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),Z4732,(R Z7803 u104 104),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R Z5269 u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2825,(R (R Z6334 u16 16) u44 44),Z2825,Z2825⟩⟩,⟨⟨(R Z190 u84 84),(R Z3976 u76 76),Z7204,(R Z190 u84 84)⟩,⟨Z1112,(R (R Z4867 u76 76) u106 106),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R (R Z5403 u90 90) u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6666,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4165 u20 20) u84 84) u114 114),(R (R Z7424 u16 16) u28 28),(R u7 Z344 7)⟩,⟨(R u91 Z1374 91),(R Z5013 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u126 Z2384 126),(R Z5679 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3318,(R Z6842 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z644,Z4419,(R Z7596 u28 28),Z644⟩,⟨Z1606,(R (R Z5133 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2633,(R Z5855 u114 114),Z2633,Z2633⟩,⟨Z3524,(R (R Z6942 u16 16) u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3775,(R Z7118 u28 28),(R u65 Z28 65)⟩,⟨Z873,(R (R (R Z4754 u20 20) u76 76) u84 84),(R (R Z7833 u44 44) u104 104),Z873⟩,⟨Z1848,(R Z5329 u90 90),Z1848,Z1848⟩,⟨(R u56 Z2884 56),Z6406,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z270,(R (R Z4026 u76 76) u114 114),Z7266,Z270⟩,⟨(R u7 Z1141 7),(R (R Z4907 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R (R Z5542 u106 106) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3117,Z6719,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z424 65),Z4199,(R Z7466 u16 16),(R u65 Z424 65)⟩,⟨Z1447,(R (R Z5061 u20 20) u84 84),Z1447,Z1447⟩,⟨Z2431,(R (R Z5719 u107 107) u114 114),Z2431,Z2431⟩,⟨Z3359,(R Z6869 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z684,(R Z4519 u107 107),(R Z7673 u104 104),Z684⟩,⟨Z1655,(R (R (R Z5156 u20 20) u84 84) u106 106),Z1655,Z1655⟩,⟨Z2657,(R Z6011 u104 104),Z2657,Z2657⟩,⟨Z3589,Z6975,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,Z7145,(R u1 Z44 1)⟩,⟨(R u91 Z954 91),(R (R Z4787 u76 76) u90 90),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1897 u53 53),(R (R Z5354 u90 90) u107 107),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2942 57),Z6506,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4083 u106 106),(R Z7301 u16 16),(R u7 Z302 7)⟩,⟨Z1177,(R Z4931 u114 114),Z1177,Z1177⟩,⟨(R Z2210 u44 44),(R (R Z5608 u106 106) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3205 126),(R Z6749 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z462,(R Z4263 u90 90),(R Z7512 u28 28),Z462⟩,⟨(R u126 Z1535 126),(R (R (R Z5080 u20 20) u84 84) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z5766 u106 106),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3425,Z6892,Z3425,Z3425⟩⟩,⟨⟨Z705,(R Z4584 u106 106),(R Z7714 u44 44),Z705⟩,⟨(R u65 Z1703 65),(R (R (R Z5178 u20 20) u84 84) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2680,Z6118,Z2680,Z2680⟩,⟨Z3621,Z7002,Z3621,Z3621⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R Z7173 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z4839 u76 76) u106 106),Z1077,Z1077⟩,⟨Z1955,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1955,Z1955⟩,⟨(R u121 Z2963 121),(R Z6566 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4134 u20 20) u84 84),(R Z7372 u104 104),(R u71 Z324 71)⟩,⟨(R u57 Z1245 57),(R Z4973 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2321,(R Z5654 u107 107),Z2321,Z2321⟩,⟨Z3255,(R (R Z6788 u16 16) u104 104),Z3255,Z3255⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z4311 u90 90),Z7550,(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1581,(R (R Z5115 u20 20) u84 84),Z1581,Z1581⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z5806 u107 107) u114 114),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3455,(R Z6912 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z751 71),Z4644,(R (R Z7754 u28 28) u104 104),(R u71 Z751 71)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5225 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2764 117),Z6166,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3674,Z7026,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3738,(R Z7080 u16 16),(R u1 Z16 1)⟩,⟨(R u1 Z827 1),(R Z4738 u76 76),(R Z7810 u104 104),(R u1 Z827 1)⟩,⟨Z1819,(R (R Z5279 u107 107) u114 114),Z1819,Z1819⟩,⟨(R Z2851 u53 53),Z6359,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3986 u76 76) u90 90),(R Z7222 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R Z4875 u76 76) u107 107),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z5411 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R Z6677 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4170 u20 20) u84 84),(R Z7442 u16 16),(R u71 Z365 71)⟩,⟨(R u91 Z1378 91),(R Z5020 u106 106),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2401,Z5685,Z2401,Z2401⟩,⟨Z3325,(R Z6846 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z651,(R Z4435 u107 107),(R Z7625 u104 104),Z651⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2642,Z5911,Z2642,Z2642⟩,⟨Z3531,(R Z6955 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3782,Z7126,(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),(R (R Z7845 u44 44) u104 104),(R (R Z911 u84 84) u90 90)⟩,⟨Z1858,(R (R Z5334 u90 90) u114 114),Z1858,Z1858⟩,⟨(R u56 Z2891 56),Z6422,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨Z287,(R Z4043 u76 76),Z7276,Z287⟩,⟨(R u7 Z1148 7),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R Z5550 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3121,(R Z6726 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u65 Z431 65),(R Z4215 u106 106),(R (R Z7480 u16 16) u104 104),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R (R Z5065 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2443,(R Z5738 u114 114),Z2443,Z2443⟩,⟨Z3376,(R Z6876 u104 104),Z3376,Z3376⟩⟩,⟨⟨Z690,(R Z4532 u114 114),(R Z7690 u28 28),Z690⟩,⟨(R u1 Z1666 1),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2661,Z6046,Z2661,Z2661⟩,⟨Z3595,Z6980,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,Z7150,(R u65 Z64 65)⟩,⟨Z1023,(R (R Z4797 u76 76) u90 90),Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R Z5361 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2946 57),(R Z6515 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4091,(R Z7322 u28 28),(R u7 Z308 7)⟩,⟨(R Z1203 u20 20),(R Z4940 u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5616 u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3209 126),(R Z6759 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z4274 u90 90) u106 106),(R Z7523 u28 28),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1546 126),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2499,(R (R Z5777 u106 106) u114 114),Z2499,Z2499⟩,⟨Z3433,(R Z6896 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z722 7),(R Z4591 u107 107),(R Z7725 u104 104),(R u7 Z722 7)⟩,⟨Z1718,(R (R Z5186 u20 20) u84 84),Z1718,Z1718⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6131 u28 28),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3642,Z7010,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R Z7189 u16 16),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,(R Z4847 u76 76),Z1092,Z1092⟩,⟨(R Z1971 u104 104),(R (R Z5382 u90 90) u107 107),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6602,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4139 u20 20) u84 84),(R Z7384 u44 44),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),(R Z4985 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2330,Z5661,Z2330,Z2330⟩,⟨(R Z3259 u125 125),Z6794,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z615,Z4380,Z7564,Z615⟩,⟨(R u91 Z1585 91),(R (R Z5119 u20 20) u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2579,Z5818,Z2579,Z2579⟩,⟨Z3489,(R Z6922 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z798,Z4667,(R (R Z7761 u28 28) u104 104),Z798⟩,⟨Z1771,Z5239,Z1771,Z1771⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6175 u16 16),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3689,(R Z7030 u104 104),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3757,(R Z7090 u104 104),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),(R (R Z4742 u76 76) u107 107),(R (R Z7823 u44 44) u104 104),(R u65 Z845 65)⟩,⟨Z1825,(R Z5286 u114 114),Z1825,Z1825⟩,⟨(R u117 Z2865 117),Z6374,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3999 u76 76),(R Z7248 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R (R Z4883 u76 76) u114 114),Z1126,Z1126⟩,⟨(R u71 Z2021 71),(R Z5515 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6695 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4182 u20 20) u84 84),(R (R Z7446 u16 16) u28 28),Z387⟩,⟨(R u91 Z1388 91),Z5031,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2407,(R Z5693 u114 114),Z2407,Z2407⟩,⟨Z3335,(R Z6858 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4447 u114 114),Z7630,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1640,(R (R Z5143 u20 20) u84 84),Z1640,Z1640⟩,⟨Z2646,Z5974,Z2646,Z2646⟩,⟨Z3547,Z6964,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3789,(R Z7130 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R (R (R Z4762 u20 20) u76 76) u84 84) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1865 u104 104),(R Z5341 u90 90),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6446,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨Z291,Z4055,(R Z7285 u104 104),Z291⟩,⟨(R u71 Z1163 71),(R (R (R Z4915 u20 20) u84 84) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5564,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z446,Z4227,(R (R Z7484 u16 16) u44 44),Z446⟩,⟨Z1487,(R (R Z5071 u20 20) u84 84),Z1487,Z1487⟩,⟨Z2451,Z5752,Z2451,Z2451⟩,⟨Z3384,Z6884,Z3384,Z3384⟩⟩,⟨⟨Z695,(R (R Z4554 u106 106) u107 107),(R Z7695 u28 28),Z695⟩,⟨Z1680,(R (R (R Z5166 u20 20) u84 84) u114 114),Z1680,Z1680⟩,⟨Z2665,(R Z6082 u104 104),Z2665,Z2665⟩,⟨Z3613,(R Z6987 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7158 u104 104),(R u65 Z68 65)⟩,⟨(R u117 Z1053 117),(R (R Z4820 u76 76) u114 114),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1924,(R Z5365 u90 90),Z1924,Z1924⟩,⟨(R u121 Z2951 121),Z6530,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4118,Z7347,(R u7 Z315 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4944 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5626 u114 114),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3232 u64 64),Z6773,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z500,(R (R Z4279 u90 90) u107 107),(R Z7529 u28 28),Z500⟩,⟨Z1557,(R (R Z5104 u20 20) u84 84),Z1557,Z1557⟩,⟨(R Z2505 u104 104),(R (R Z5790 u107 107) u114 114),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3441,Z6900,Z3441,Z3441⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4599 u107 107) u114 114),(R (R Z7743 u28 28) u104 104),(R u71 Z736 71)⟩,⟨Z1729,(R Z5196 u90 90),Z1729,Z1729⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z6149 u104 104),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,⟨Z3649,Z7016,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z159,Z3882,(R Z7194 u16 16),Z159⟩,⟨(R Z1101 u30 30),(R Z4852 u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1975,(R (R Z5389 u90 90) u107 107),Z1975,Z1975⟩,⟨(R u57 Z3019 57),Z6622,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4150 u20 20) u84 84) u106 106),(R Z7390 u104 104),(R u71 Z332 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4994,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2339,(R Z5667 u106 106),Z2339,Z2339⟩,⟨(R u126 Z3291 126),Z6818,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z626,(R Z4386 u107 107),(R Z7588 u28 28),Z626⟩,⟨(R u91 Z1590 91),(R (R Z5125 u20 20) u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,(R Z5827 u114 114),Z2585,Z2585⟩,⟨Z3500,Z6929,Z3500,Z3500⟩⟩,⟨⟨(R Z805 u76 76),(R Z4687 u114 114),(R (R Z7765 u28 28) u44 44),(R Z805 u76 76)⟩,⟨Z1788,(R Z5248 u106 106),Z1788,Z1788⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6247,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3707,(R Z7048 u104 104),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3715,(R Z7071 u16 16),(R u1 Z6 1)⟩,⟨(R Z810 u76 76),Z4704,(R Z7798 u104 104),(R Z810 u76 76)⟩,⟨Z1797,Z5266,Z1797,Z1797⟩,⟨(R u126 (R u117 Z2806 117) 126),(R (R Z6311 u16 16) u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z3903 u20 20) u84 84),(R Z7200 u16 16),(R Z166 u20 20)⟩,⟨Z1107,(R (R (R Z4862 u76 76) u106 106) u114 114),Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R Z5396 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3032 57),Z6646,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4156 u20 20) u84 84) u107 107),(R (R Z7413 u16 16) u28 28),(R u7 Z338 7)⟩,⟨(R u91 Z1370 91),Z5004,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2347 u125 125),(R (R Z5674 u107 107) u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 Z3306 126),(R Z6839 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z635,Z4414,(R (R Z7593 u28 28) u44 44),Z635⟩,⟨(R u91 Z1597 91),(R (R Z5130 u20 20) u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,(R Z5842 u114 114),Z2623,Z2623⟩,⟨Z3519,(R Z6939 u16 16),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3763,Z7107,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4750 u76 76),(R Z7828 u44 44),(R u65 Z854 65)⟩,⟨Z1837,Z5312,Z1837,Z1837⟩,⟨(R u56 Z2879 56),Z6395,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z267,(R (R Z4012 u76 76) u106 106),(R Z7255 u28 28),Z267⟩,⟨(R u7 Z1135 7),(R Z4897 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2047 56),Z5534,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3114,Z6713,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4188 u20 20) u84 84),(R (R Z7452 u16 16) u28 28),(R u65 Z418 65)⟩,⟨(R u91 Z1393 91),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2425,(R Z5712 u106 106),Z2425,Z2425⟩,⟨Z3353,(R Z6865 u44 44),Z3353,Z3353⟩⟩,⟨⟨Z681,(R Z4478 u107 107),(R (R Z7648 u28 28) u44 44),Z681⟩,⟨Z1651,(R (R (R (R Z5151 u20 20) u84 84) u106 106) u114 114),Z1651,Z1651⟩,⟨Z2652,Z6002,Z2652,Z2652⟩,⟨Z3568,Z6971,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R Z7136 u28 28),(R u1 Z41 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R Z4774 u76 76) u106 106),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1871,(R Z5351 u90 90),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z6495 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z296,Z4071,(R Z7298 u16 16),Z296⟩,⟨(R u71 Z1172 71),Z4926,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,Z5587,Z2204,Z2204⟩,⟨(R u126 Z3202 126),(R Z6744 u44 44),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z456,(R Z4258 u90 90),(R Z7502 u28 28),Z456⟩,⟨(R Z1498 u125 125),(R (R (R Z5077 u20 20) u84 84) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R Z5759 u106 106) u107 107),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3415,Z6889,Z3415,Z3415⟩⟩,⟨⟨Z702,(R (R Z4567 u106 106) u114 114),(R Z7708 u44 44),Z702⟩,⟨(R u65 Z1698 65),(R (R Z5173 u20 20) u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2672 56),(R Z6110 u16 16),(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3618,(R (R Z6996 u28 28) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7166 u104 104),Z88⟩,⟨(R u117 Z1067 117),(R (R Z4832 u76 76) u114 114),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R (R Z6554 u28 28) u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7359 u28 28),(R u71 Z320 71)⟩,⟨Z1235,Z4968,Z1235,Z1235⟩,⟨(R Z2318 u46 46),(R Z5642 u114 114),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3246,(R (R Z6783 u16 16) u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u91 Z531 91),(R Z4306 u90 90),Z7544,(R u91 Z531 91)⟩,⟨(R Z1575 u27 27),(R (R (R Z5109 u20 20) u84 84) u114 114),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5800 u107 107),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3451,Z6908,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),Z4623,(R Z7751 u28 28),(R u71 Z746 71)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z5202 u90 90) u114 114),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u117 Z2757 117),Z6158,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3670,(R Z7023 u44 44),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3733,(R Z7075 u16 16),(R u1 Z13 1)⟩,⟨(R u1 Z821 1),(R (R (R Z4733 u20 20) u76 76) u84 84),Z7806,(R u1 Z821 1)⟩,⟨(R Z1816 u107 107),(R (R Z5271 u106 106) u114 114),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 Z2830 56),(R Z6342 u16 16),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z7205 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1114,(R (R Z4868 u76 76) u107 107),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R Z5406 u90 90) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),Z6670,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4166 u20 20) u84 84) u114 114),(R (R Z7434 u16 16) u28 28),(R u71 Z361 71)⟩,⟨(R u91 Z1375 91),(R (R Z5015 u106 106) u114 114),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u126 Z2388 126),Z5680,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3319,(R (R Z6843 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z646,Z4427,(R Z7607 u104 104),Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5136 u20 20) u84 84),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2634,(R Z5856 u114 114),Z2634,Z2634⟩,⟨Z3527,Z6947,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3776,Z7121,(R u65 Z29 65)⟩,⟨Z882,(R (R (R Z4755 u20 20) u76 76) u84 84),(R Z7835 u104 104),Z882⟩,⟨Z1852,(R (R Z5330 u90 90) u106 106),Z1852,Z1852⟩,⟨(R u56 Z2885 56),(R Z6410 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨Z284,(R (R Z4027 u76 76) u114 114),(R Z7267 u104 104),Z284⟩,⟨(R u7 Z1143 7),(R (R Z4908 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z5543 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3118,Z6720,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z427 65),Z4203,(R (R Z7470 u16 16) u44 44),(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5062 u20 20) u84 84),Z1461,Z1461⟩,⟨Z2435,(R Z5726 u114 114),Z2435,Z2435⟩,⟨Z3372,Z6872,Z3372,Z3372⟩⟩,⟨⟨Z686,Z4523,(R (R Z7678 u44 44) u104 104),Z686⟩,⟨Z1656,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1656,Z1656⟩,⟨Z2658,Z6022,Z2658,Z2658⟩,⟨Z3591,Z6976,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,Z7146,(R u1 Z45 1)⟩,⟨(R u91 Z958 91),(R (R Z4791 u76 76) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1900 117),(R Z5355 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2943 57),Z6510,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4084 u106 106),(R (R Z7302 u16 16) u104 104),(R u7 Z304 7)⟩,⟨Z1182,Z4935,Z1182,Z1182⟩,⟨(R Z2212 u44 44),(R Z5609 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3206 126),(R Z6754 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4266 u90 90),(R Z7517 u104 104),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R (R (R Z5081 u20 20) u84 84) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2481,(R (R Z5768 u106 106) u114 114),Z2481,Z2481⟩,⟨Z3427,Z6893,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z716 7),(R Z4586 u106 106),Z7716,(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5181 u20 20) u84 84) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2683 56),Z6126,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3632,Z7003,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R Z7178 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z4841 u76 76),Z1079,Z1079⟩,⟨Z1956,(R (R Z5377 u90 90) u106 106),Z1956,Z1956⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6582 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4135 u20 20) u84 84),Z7375,(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4977,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2322,Z5655,Z2322,Z2322⟩,⟨Z3256,(R (R Z6789 u16 16) u44 44),Z3256,Z3256⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4370,(R (R Z7557 u44 44) u104 104),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨Z1582,(R (R Z5116 u20 20) u84 84),Z1582,Z1582⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5810 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3456,Z6914,Z3456,Z3456⟩⟩,⟨⟨Z787,Z4646,(R (R Z7755 u28 28) u44 44),Z787⟩,⟨(R (R Z1764 u106 106) u114 114),Z5227,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6167,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3675,(R (R Z7027 u44 44) u104 104),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,Z7083,(R u1 Z17 1)⟩,⟨(R u1 Z828 1),(R Z4739 u76 76),(R Z7813 u44 44),(R u1 Z828 1)⟩,⟨Z1821,(R Z5283 u107 107),Z1821,Z1821⟩,⟨(R u117 Z2862 117),(R Z6362 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3988 u76 76) u90 90),Z7227,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R Z4876 u76 76),Z1123,Z1123⟩,⟨(R u71 Z2016 71),(R Z5417 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6682 u104 104),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4171 u20 20) u84 84),(R Z7443 u16 16),(R u71 Z366 71)⟩,⟨(R u91 Z1379 91),(R (R Z5023 u107 107) u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2402,Z5686,Z2402,Z2402⟩,⟨Z3326,(R Z6852 u44 44),Z3326,Z3326⟩⟩,⟨⟨Z652,Z4439,(R Z7626 u104 104),Z652⟩,⟨Z1634,(R (R Z5140 u20 20) u84 84),Z1634,Z1634⟩,⟨Z2643,Z5954,Z2643,Z2643⟩,⟨Z3533,Z6957,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3783,Z7127,(R u65 Z33 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z7846 u104 104),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1859,(R Z5335 u90 90),Z1859,Z1859⟩,⟨(R u56 Z2894 56),Z6426,(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z288,(R Z4046 u76 76),(R Z7278 u104 104),Z288⟩,⟨(R u7 Z1149 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5553 u107 107) u114 114),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3123,Z6731,Z3123,Z3123⟩⟩,⟨⟨Z436,(R Z4216 u106 106),(R (R Z7481 u16 16) u104 104),Z436⟩,⟨(R Z1472 u30 30),(R (R Z5066 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2448 u107 107),(R Z5741 u114 114),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3378,(R Z6878 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z691,Z4547,(R (R Z7692 u28 28) u104 104),Z691⟩,⟨(R u1 Z1669 1),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2662,Z6058,Z2662,Z2662⟩,⟨Z3596,Z6981,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R Z7153 u104 104),(R u65 Z65 65)⟩,⟨Z1044,(R (R Z4798 u76 76) u90 90),Z1044,Z1044⟩,⟨(R u117 Z1911 117),(R Z5362 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2947 57),(R Z6518 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4095,Z7326,(R u7 Z309 7)⟩,⟨Z1210,(R Z4941 u90 90),Z1210,Z1210⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5617 u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6764 u16 16),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z4275 u90 90) u106 106),(R Z7524 u28 28),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1547 u90 90),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2501 u104 104),(R (R Z5778 u106 106) u114 114),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3434,(R Z6897 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z723 7),(R Z4594 u107 107),(R Z7728 u44 44),(R u7 Z723 7)⟩,⟨Z1723,(R (R Z5192 u20 20) u84 84),Z1723,Z1723⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6134,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,⟨Z3644,(R Z7011 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R Z7191 u16 16),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,(R Z4848 u76 76),Z1095,Z1095⟩,⟨(R Z1972 u104 104),(R (R Z5383 u90 90) u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6610 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4140 u20 20) u84 84),Z7386,(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z4991,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,(R Z5664 u106 106),Z2332,Z2332⟩,⟨(R Z3260 u125 125),Z6795,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z620,(R Z4382 u106 106),(R Z7568 u28 28),Z620⟩,⟨(R u91 Z1586 91),(R (R Z5120 u20 20) u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2581,Z5821,Z2581,Z2581⟩,⟨Z3491,Z6923,Z3491,Z3491⟩⟩,⟨⟨Z799,Z4668,(R (R Z7762 u28 28) u104 104),Z799⟩,⟨Z1773,Z5240,Z1773,Z1773⟩,⟨(R (R u117 Z2771 117) u125 125),Z6190,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3690,Z7036,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7091 u44 44),(R u65 Z21 65)⟩,⟨(R u65 Z847 65),(R Z4743 u76 76),(R Z7824 u104 104),(R u65 Z847 65)⟩,⟨Z1828,Z5290,Z1828,Z1828⟩,⟨(R u117 Z2866 117),(R Z6382 u104 104),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4002 u76 76),(R Z7250 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,(R Z4884 u76 76),Z1127,Z1127⟩,⟨(R u71 Z2022 71),Z5516,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3102,(R Z6698 u44 44),Z3102,Z3102⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4183 u20 20) u84 84),(R (R (R Z7448 u16 16) u28 28) u104 104),(R u1 Z389 1)⟩,⟨(R u91 Z1389 91),Z5034,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2408,(R Z5696 u114 114),Z2408,Z2408⟩,⟨Z3337,(R Z6859 u44 44),Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4463,(R Z7633 u28 28),(R (R Z677 u30 30) u46 46)⟩,⟨Z1641,(R (R Z5146 u20 20) u84 84),Z1641,Z1641⟩,⟨Z2647,Z5978,Z2647,Z2647⟩,⟨Z3550,Z6965,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3799,(R (R Z7132 u28 28) u104 104),(R u1 Z37 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z4763 u20 20) u76 76) u84 84),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1866 u104 104),(R (R Z5342 u90 90) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R u56 Z2903 56) u64 64),Z6450,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨Z292,Z4056,(R Z7286 u104 104),Z292⟩,⟨(R u71 Z1165 71),(R (R Z4916 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2161 u46 46),Z5565,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u62 Z3181 62),Z6740,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z450,Z4228,(R Z7486 u16 16),Z450⟩,⟨Z1490,(R (R Z5072 u20 20) u84 84),Z1490,Z1490⟩,⟨(R Z2452 u107 107),(R (R Z5753 u106 106) u107 107),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3385,Z6885,Z3385,Z3385⟩⟩,⟨⟨Z696,(R (R Z4555 u106 106) u107 107),(R Z7696 u28 28),Z696⟩,⟨(R u65 Z1689 65),(R (R Z5167 u20 20) u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,Z6089,Z2666,Z2666⟩,⟨Z3614,(R Z6988 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R Z7159 u44 44),(R u65 Z69 65)⟩,⟨Z1054,(R Z4827 u76 76),Z1054,Z1054⟩,⟨Z1925,(R (R Z5367 u90 90) u114 114),Z1925,Z1925⟩,⟨(R u121 Z2952 121),(R Z6538 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4119,(R Z7348 u104 104),(R u7 Z316 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z4946 u90 90) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2295,Z5627,Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R Z6774 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4283 u90 90),(R Z7530 u28 28),(R Z514 u27 27)⟩,⟨Z1562,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1562,Z1562⟩,⟨(R Z2506 u104 104),(R Z5791 u107 107),(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3443,(R Z6902 u16 16),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),(R Z4614 u107 107),(R (R Z7744 u28 28) u44 44),(R u71 Z739 71)⟩,⟨Z1734,(R Z5197 u90 90),Z1734,Z1734⟩,⟨(R u117 Z2746 117),(R Z6150 u104 104),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3651,(R Z7017 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3883,(R Z7195 u16 16),(R Z162 u20 20)⟩,⟨Z1103,(R (R Z4853 u76 76) u114 114),Z1103,Z1103⟩,⟨(R Z1976 u104 104),(R Z5390 u90 90),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3020 57),Z6626,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4151 u20 20) u84 84) u106 106),(R Z7391 u104 104),(R u71 Z333 71)⟩,⟨(R Z1312 u28 28),(R Z4996 u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2342 u125 125),(R Z5670 u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3293 126),(R Z6825 u44 44),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z628,(R Z4387 u107 107),(R Z7589 u28 28),Z628⟩,⟨(R u91 Z1591 91),(R (R Z5126 u20 20) u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2586,Z5831,Z2586,Z2586⟩,⟨Z3501,Z6931,Z3501,Z3501⟩⟩,⟨⟨(R Z806 u76 76),(R Z4688 u114 114),(R Z7766 u28 28),(R Z806 u76 76)⟩,⟨Z1790,(R Z5249 u107 107),Z1790,Z1790⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6269,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3708,(R Z7053 u16 16),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3716,(R (R Z7072 u16 16) u28 28),(R u1 Z7 1)⟩,⟨Z811,Z4730,(R Z7799 u44 44),Z811⟩,⟨(R Z1813 u107 107),Z5267,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z6325 u16 16),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z3911 u90 90),(R Z7201 u16 16),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,(R (R Z4863 u76 76) u106 106),Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R (R Z5397 u90 90) u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),Z6650,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4162 u20 20) u84 84),(R Z7416 u16 16),(R u7 Z340 7)⟩,⟨(R u91 Z1372 91),(R Z5006 u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u126 Z2377 126),(R Z5675 u107 107),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3315 u120 120),(R Z6840 u28 28),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z638,Z4415,(R Z7594 u28 28),Z638⟩,⟨(R u91 Z1598 91),(R (R Z5131 u20 20) u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2629,Z5846,Z2629,Z2629⟩,⟨Z3521,(R Z6940 u16 16),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3764,(R Z7108 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4751 u20 20) u76 76) u84 84),Z7830,(R u65 Z856 65)⟩,⟨Z1846,(R Z5327 u90 90),Z1846,Z1846⟩,⟨(R u56 Z2881 56),Z6398,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z268,(R (R Z4014 u76 76) u107 107),(R Z7261 u44 44),Z268⟩,⟨(R u7 Z1137 7),(R (R Z4904 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5536 u114 114),Z2052,Z2052⟩,⟨Z3115,(R Z6716 u16 16),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z421 65),(R Z4191 u90 90),(R (R Z7456 u16 16) u104 104),(R u65 Z421 65)⟩,⟨(R u91 Z1427 91),(R (R Z5059 u20 20) u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2429,(R Z5715 u106 106),Z2429,Z2429⟩,⟨Z3355,Z6866,Z3355,Z3355⟩⟩,⟨⟨Z682,(R Z4491 u114 114),(R Z7663 u44 44),Z682⟩,⟨Z1652,(R (R (R Z5152 u20 20) u84 84) u106 106),Z1652,Z1652⟩,⟨Z2655,Z6006,Z2655,Z2655⟩,⟨Z3569,(R Z6972 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R Z7140 u104 104),(R u1 Z42 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z4778 u76 76) u114 114),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1893,(R Z5352 u90 90),Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6498,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z297,Z4076,(R Z7299 u16 16),Z297⟩,⟨(R u71 Z1174 71),(R Z4927 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2206,(R Z5602 u114 114),Z2206,Z2206⟩,⟨(R u126 Z3203 126),Z6745,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z459,(R Z4259 u90 90),(R Z7508 u44 44),Z459⟩,⟨(R Z1499 u125 125),(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z5761 u106 106),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3422,Z6890,Z3422,Z3422⟩⟩,⟨⟨Z703,(R Z4582 u106 106),Z7710,Z703⟩,⟨(R u65 Z1700 65),(R (R Z5176 u20 20) u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2677 56),(R Z6111 u16 16),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3619,(R (R Z6997 u28 28) u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R Z7167 u44 44),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z4833 u76 76),Z1070,Z1070⟩,⟨(R Z1948 u46 46),(R (R Z5374 u90 90) u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2961 121),(R (R Z6555 u28 28) u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4127 u20 20) u84 84) u90 90),(R Z7360 u28 28),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R Z4969 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2319 u46 46),Z5652,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3247,(R Z6785 u16 16),Z3247,Z3247⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4307 u90 90),(R Z7547 u104 104),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1579 u27 27),(R (R Z5113 u20 20) u84 84),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u121 Z2547 121),(R Z5801 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3452,Z6909,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z748 71),(R Z4627 u114 114),(R Z7752 u28 28),(R u71 Z748 71)⟩,⟨(R Z1760 u106 106),(R Z5207 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2758 117),Z6162,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3671,Z7024,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3735,(R (R Z7077 u16 16) u104 104),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z4734 u76 76),(R (R Z7808 u44 44) u104 104),(R u1 Z823 1)⟩,⟨(R Z1817 u107 107),(R Z5275 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 Z2832 56),Z6350,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84),(R Z7210 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1118,(R (R Z4869 u76 76) u107 107),Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R (R Z5407 u90 90) u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R (R Z6674 u44 44) u104 104),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4167 u20 20) u84 84) u114 114),(R (R Z7439 u16 16) u104 104),(R u71 Z362 71)⟩,⟨(R u91 Z1376 91),(R Z5016 u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u126 Z2390 126),(R Z5681 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3321,(R (R Z6844 u28 28) u44 44),Z3321,Z3321⟩⟩,⟨⟨Z647,(R Z4430 u106 106),Z7610,Z647⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5137 u20 20) u84 84),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2635,(R Z5862 u114 114),Z2635,Z2635⟩,⟨Z3528,(R Z6949 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3778,(R Z7123 u104 104),(R u65 Z30 65)⟩,⟨(R Z885 u20 20),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R Z7843 u44 44) u104 104),(R Z885 u20 20)⟩,⟨Z1853,(R (R Z5331 u90 90) u107 107),Z1853,Z1853⟩,⟨(R u56 Z2888 56),(R Z6411 u28 28),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z285,(R Z4030 u76 76),Z7270,Z285⟩,⟨(R u7 Z1145 7),(R (R Z4909 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R (R Z5545 u106 106) u114 114),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3119,Z6723,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z428 65),Z4211,(R Z7472 u16 16),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5063 u20 20) u84 84) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2437,(R Z5732 u114 114),Z2437,Z2437⟩,⟨Z3373,(R (R Z6874 u44 44) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z687,Z4527,(R Z7682 u44 44),Z687⟩,⟨Z1658,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1658,Z1658⟩,⟨Z2659,Z6026,Z2659,Z2659⟩,⟨Z3593,(R Z6978 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3832,(R Z7147 u104 104),(R u65 Z62 65)⟩,⟨(R u91 Z961 91),(R (R (R Z4793 u76 76) u90 90) u114 114),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1902,(R (R Z5357 u90 90) u114 114),Z1902,Z1902⟩,⟨(R u57 Z2944 57),(R Z6513 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4086 u107 107),(R (R Z7303 u16 16) u44 44),(R u7 Z305 7)⟩,⟨(R u56 Z1191 56),(R Z4938 u90 90),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2285,(R (R Z5611 u106 106) u114 114),Z2285,Z2285⟩,⟨(R u126 Z3207 126),Z6756,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4267 u90 90),(R Z7518 u44 44),(R (R Z488 u76 76) u106 106)⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5082 u20 20) u84 84) u90 90) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2487,(R Z5772 u106 106),Z2487,Z2487⟩,⟨Z3428,Z6894,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z719 7),(R Z4587 u106 106),(R (R Z7723 u44 44) u104 104),(R u7 Z719 7)⟩,⟨Z1712,(R (R (R Z5182 u20 20) u84 84) u114 114),Z1712,Z1712⟩,⟨(R Z2690 u20 20),Z6127,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3635,Z7006,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,Z7182,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z4842 u76 76),Z1082,Z1082⟩,⟨Z1957,(R (R Z5380 u90 90) u106 106),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6587 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4136 u20 20) u84 84),Z7377,(R u71 Z326 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4981 u106 106),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2325,(R Z5657 u114 114),Z2325,Z2325⟩,⟨Z3257,(R Z6790 u16 16),Z3257,Z3257⟩⟩,⟨⟨Z599,Z4371,(R Z7559 u104 104),Z599⟩,⟨Z1583,(R (R (R Z5117 u20 20) u84 84) u106 106),Z1583,Z1583⟩,⟨Z2570,(R Z5816 u107 107),Z2570,Z2570⟩,⟨Z3458,Z6916,Z3458,Z3458⟩⟩,⟨⟨Z788,Z4647,(R (R (R Z7759 u28 28) u44 44) u104 104),Z788⟩,⟨Z1765,(R Z5229 u114 114),Z1765,Z1765⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6173 u16 16),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3677,(R Z7028 u104 104),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,Z7084,(R u1 Z18 1)⟩,⟨(R u65 Z840 65),(R Z4740 u76 76),(R Z7814 u44 44),(R u65 Z840 65)⟩,⟨Z1822,(R Z5284 u107 107),Z1822,Z1822⟩,⟨(R u117 Z2863 117),Z6366,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3994 u76 76),(R Z7238 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R (R Z4877 u76 76) u114 114),Z1124,Z1124⟩,⟨(R u71 Z2018 71),Z5510,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6686 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4172 u20 20) u84 84),(R (R Z7444 u16 16) u28 28),(R u71 Z368 71)⟩,⟨(R u91 Z1384 91),(R Z5024 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2404,Z5691,Z2404,Z2404⟩,⟨Z3328,Z6856,Z3328,Z3328⟩⟩,⟨⟨Z657,Z4440,(R Z7627 u44 44),Z657⟩,⟨Z1637,(R (R Z5141 u20 20) u84 84),Z1637,Z1637⟩,⟨Z2644,Z5958,Z2644,Z2644⟩,⟨Z3534,Z6959,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3784,(R Z7128 u28 28),(R u65 Z34 65)⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z4760 u20 20) u76 76) u84 84),Z7852,(R (R Z913 u84 84) u114 114)⟩,⟨Z1860,(R Z5339 u90 90),Z1860,Z1860⟩,⟨(R u56 Z2897 56),(R Z6430 u104 104),(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨Z289,(R (R Z4051 u20 20) u84 84),(R Z7279 u44 44),Z289⟩,⟨(R u71 Z1158 71),(R (R Z4913 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2145,(R Z5558 u107 107),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6733 u16 16),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z440,(R Z4220 u107 107),(R (R Z7482 u16 16) u104 104),Z440⟩,⟨Z1475,(R (R (R Z5067 u20 20) u84 84) u114 114),Z1475,Z1475⟩,⟨(R Z2449 u107 107),(R Z5742 u114 114),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3380,(R Z6879 u44 44),Z3380,Z3380⟩⟩,⟨⟨Z692,Z4548,(R (R Z7693 u28 28) u44 44),Z692⟩,⟨(R u1 Z1672 1),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2663,Z6074,Z2663,Z2663⟩,⟨Z3609,(R Z6982 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R Z7154 u44 44),(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),(R Z4814 u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1914 117),(R (R Z5363 u90 90) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2948 57),(R Z6519 u44 44),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4099 u114 114),Z7337,(R u7 Z310 7)⟩,⟨Z1222,(R (R Z4942 u90 90) u106 106),Z1222,Z1222⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R Z5619 u107 107) u114 114),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3211,(R Z6769 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R Z4276 u90 90) u106 106),(R (R Z7526 u28 28) u104 104),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1553,(R (R Z5102 u20 20) u84 84),Z1553,Z1553⟩,⟨(R Z2502 u104 104),(R Z5781 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3437,Z6898,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z725 7),(R Z4595 u107 107),(R Z7741 u28 28),(R u7 Z725 7)⟩,⟨Z1724,(R Z5194 u90 90),Z1724,Z1724⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z6142,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,⟨Z3645,Z7013,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R (R Z7192 u16 16) u28 28),Z141⟩,⟨(R Z1098 u30 30),(R (R Z4849 u76 76) u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1973 u104 104),(R (R (R Z5384 u90 90) u107 107) u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6614 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4142 u20 20) u84 84),Z7387,(R u71 Z330 71)⟩,⟨Z1296,(R Z4992 u106 106),Z1296,Z1296⟩,⟨Z2334,(R Z5665 u106 106),Z2334,Z2334⟩,⟨(R Z3261 u125 125),(R Z6796 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z621,(R Z4383 u106 106),(R Z7578 u28 28),Z621⟩,⟨Z1588,(R (R (R Z5121 u20 20) u84 84) u114 114),Z1588,Z1588⟩,⟨Z2582,(R Z5823 u114 114),Z2582,Z2582⟩,⟨Z3495,Z6926,Z3495,Z3495⟩⟩,⟨⟨Z800,Z4670,(R (R Z7763 u28 28) u44 44),Z800⟩,⟨Z1779,(R Z5241 u114 114),Z1779,Z1779⟩,⟨Z2772,(R Z6214 u104 104),Z2772,Z2772⟩,⟨Z3691,(R Z7038 u16 16),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7096,(R u65 Z22 65)⟩,⟨(R u65 Z849 65),(R (R Z4745 u76 76) u114 114),(R Z7825 u104 104),(R u65 Z849 65)⟩,⟨Z1830,(R Z5292 u114 114),Z1830,Z1830⟩,⟨Z2868,(R Z6386 u44 44),Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4007 u76 76),(R (R Z7252 u28 28) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R Z4888 u76 76),Z1128,Z1128⟩,⟨(R u71 Z2023 71),(R Z5522 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3105,(R Z6699 u44 44),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4184 u20 20) u84 84),(R (R (R Z7449 u16 16) u28 28) u44 44),(R u1 Z392 1)⟩,⟨(R u91 Z1390 91),(R Z5036 u114 114),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2411,Z5700,Z2411,Z2411⟩,⟨Z3341,Z6860,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z4467,(R Z7638 u104 104),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1644,(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),Z1644,Z1644⟩,⟨Z2648,Z5986,Z2648,Z2648⟩,⟨Z3563,(R Z6966 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R (R Z7133 u28 28) u44 44),(R u1 Z38 1)⟩,⟨Z917,(R (R (R Z4766 u20 20) u76 76) u84 84),Z917,Z917⟩,⟨(R Z1867 u104 104),(R Z5344 u90 90),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R u56 Z2904 56) u64 64),Z6471,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨Z293,(R Z4059 u90 90),(R Z7287 u44 44),Z293⟩,⟨(R u71 Z1167 71),(R (R Z4919 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5575 u114 114),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6741,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z452,(R Z4231 u114 114),(R Z7488 u16 16),Z452⟩,⟨(R Z1495 u125 125),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2453 u107 107),(R (R Z5754 u106 106) u107 107),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3386,(R Z6886 u16 16),Z3386,Z3386⟩⟩,⟨⟨Z699,(R Z4559 u106 106),(R Z7700 u104 104),Z699⟩,⟨(R u65 Z1692 65),(R (R Z5170 u20 20) u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u56 Z2667 56),Z6094,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3615,Z6990,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R (R Z7163 u44 44) u104 104),(R u65 Z70 65)⟩,⟨(R u117 Z1056 117),(R (R Z4828 u76 76) u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,(R Z5368 u90 90),Z1928,Z1928⟩,⟨(R u121 Z2953 121),(R Z6542 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4122 u20 20) u84 84),(R Z7355 u28 28),(R u7 Z317 7)⟩,⟨(R Z1232 u120 120),(R Z4947 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2306,Z5630,Z2306,Z2306⟩,⟨(R Z3234 u64 64),Z6777,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z515,(R Z4286 u90 90),Z7539,Z515⟩,⟨Z1563,(R (R (R Z5106 u20 20) u84 84) u107 107),Z1563,Z1563⟩,⟨(R u57 Z2509 57),(R Z5794 u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3445,Z6903,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),(R Z4615 u107 107),(R Z7748 u28 28),(R u71 Z740 71)⟩,⟨Z1735,(R (R Z5198 u90 90) u106 106),Z1735,Z1735⟩,⟨(R u117 Z2748 117),(R Z6151 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3661,Z7019,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z163,Z3884,(R (R Z7197 u16 16) u104 104),Z163⟩,⟨Z1104,(R Z4854 u76 76),Z1104,Z1104⟩,⟨Z1977,(R (R Z5391 u90 90) u114 114),Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z6634 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,(R (R (R Z4152 u20 20) u84 84) u106 106),(R (R Z7401 u16 16) u28 28),Z334⟩,⟨(R (R Z1314 u28 28) u30 30),Z4997,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2344 u125 125),(R Z5671 u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3294 126),(R Z6829 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z629,Z4391,(R Z7590 u28 28),Z629⟩,⟨(R u91 Z1592 91),(R (R Z5127 u20 20) u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2613,Z5837,Z2613,Z2613⟩,⟨Z3503,(R Z6934 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R Z807 u76 76),(R Z4690 u114 114),(R Z7767 u28 28),(R Z807 u76 76)⟩,⟨Z1791,(R Z5252 u114 114),Z1791,Z1791⟩,⟨(R u62 Z2789 62),Z6271,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3710,Z7062,Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35598 ok35598)
