import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s21370 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126450682724392) (lf 57349) (lf 57349)) (node (lf 129205167022243) (lf 1053962167626055770) (lf 129205167022243) (lf 129205167022243)) (lf 14094467220) (lf 3473729)) (node (node (lf 112710479126669) (lf 102261024309300) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512780695877238806) (lf 7674584201973245181964) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 12986944727638820388896) (lf 3424627)) (node (node (lf 100066162565254) (lf 918834387595395126) (lf 100066162565254) (lf 100066162565254)) (node (lf 15369609413) (lf 130853024677926) (lf 15369609413) (lf 15369609413)) (lf 131407411994831) (lf 1053944576715079738)) (node (node (lf 12819095703) (lf 125351037239360) (lf 12819095703) (lf 12819095703)) (lf 44535388921925) (lf 3227907) (lf 819740897712701468))) (node (node (node (lf 7158066364012550996100) (lf 1053944574500093992) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719403) (lf 792721503199559712) (lf 3288719403) (lf 3288719403)) (lf 6510288983) (lf 3391821)) (node (node (lf 1433735) (lf 109959216431156) (lf 1433735) (lf 1433735)) (node (lf 104466155454618) (lf 7969714098252183502870) (lf 104466155454618) (lf 104466155454618)) (lf 1603345245797105732) (lf 3506557)) (node (node (lf 50031738724379) (lf 1035927977907241014) (lf 50031738724379) (lf 50031738724379)) (node (lf 48933166964805) (lf 118760409858116) (lf 48933166964805) (lf 48933166964805)) (lf 1007715) (lf 109960491614280)) (node (node (lf 10805821584) (lf 109959216545864) (lf 10805821584) (lf 10805821584)) (lf 114362968211596) (lf 3162383) (lf 7527109337371195686940))) (node (node (node (lf 11074183301) (lf 112156629106728) (lf 11074183301) (lf 11074183301)) (node (lf 3288719401) (lf 127555160989744) (lf 3288719401) (lf 3288719401)) (lf 122610245001371) (lf 3342685)) (node (node (lf 9731940489) (lf 1053962166686400564) (lf 9731940489) (lf 9731940489)) (node (lf 175926223028272) (lf 91270202834976) (lf 175926223028272) (lf 175926223028272)) (lf 135805726957799) (lf 102263641554996)) (node (node (lf 51129505521691) (lf 102261024538682) (lf 51129505521691) (lf 51129505521691)) (lf 128107132035271) (lf 2023543) (lf 9060679766)) (node (node (lf 55528894275619) (lf 981896877006602316) (lf 55528894275619) (lf 55528894275619)) (lf 14966972615) (lf 3178785) (lf 8043699236229295472668))) (node (node (node (lf 900799099506311300) (lf 128650914381864) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959857203) (lf 7969714090555602108424) (lf 3959857203) (lf 3959857203)) (lf 52232909938767) (lf 3359079)) (node (node (lf 10403111059) (lf 900819985864589366) (lf 10403111059) (lf 10403111059)) (node (lf 15235375299) (lf 96768029491236) (lf 15235375299) (lf 15235375299)) (lf 13355992207350703931434) (lf 8053489675)) (node (node (lf 2214846491) (lf 1053952271081603136) (lf 2214846491) (lf 2214846491)) (lf 1663051) (lf 1007675) (lf 125353654681700)) (node (node (lf 127005875364007) (lf 126450683084886) (lf 127005875364007) (lf 127005875364007)) (lf 114912791167120) (lf 3424565) (lf 1035913683048071196)))) (node (node (node (node (lf 548899) (lf 918834384642424872) (lf 548899) (lf 548899)) (node (lf 1053944578863022218) (lf 126451891093600) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 48934106488855) (lf 3178821)) (node (node (lf 918820095555379338) (lf 112155286831156) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1107989974220161174) (lf 8191029990041315360788) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7181492323) (lf 3424633)) (node (node (lf 5972877333) (lf 1035927976699150390) (lf 5972877333) (lf 5972877333)) (node (lf 8412634141899923931268) (lf 114361021104176) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911023) (lf 112155286831111)) (node (node (lf 6509830175) (lf 125352379449408) (lf 6509830175) (lf 6509830175)) (lf 51132727140421) (lf 3482023) (lf 85767678754844))) (node (node (node (lf 1409392645) (lf 5771886632) (lf 1409392645) (lf 1409392645)) (node (lf 4228243499) (lf 936836691678330912) (lf 4228243499) (lf 4228243499)) (lf 66526963769417) (lf 3178833)) (node (node (lf 1695919) (lf 1026932871938015284) (lf 1695919) (lf 1695919)) (node (lf 1564735) (lf 96767089967126) (lf 1564735) (lf 1564735)) (lf 128108474425541) (lf 100064618266635)) (node (node (lf 102814874558611) (lf 102261024358458) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933166964745) (lf 122059079008326) (lf 48933166964745) (lf 48933166964745)) (lf 679987) (lf 1053952273028038728)) (node (node (lf 6644097059) (lf 1053952271081799752) (lf 6644097059) (lf 6644097059)) (lf 6376005711) (lf 3293455) (lf 918820090991345692))) (node (node (node (lf 73735) (lf 126450683002920) (lf 73735) (lf 73735)) (node (lf 401449) (lf 999907976779907142) (lf 401449) (lf 401449)) (lf 120410617757850) (lf 3342687)) (node (node (lf 10805715081) (lf 128649974775860) (lf 10805715081) (lf 10805715081)) (node (lf 1597507) (lf 7305703374689027883040) (lf 1597507) (lf 1597507)) (lf 9076870068535266394278) (lf 112159246352436)) (node (node (lf 10478164982626875817996) (lf 981886979791339578) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 119311039013061) (lf 7986798679) (lf 1026940571136852058)) (node (node (lf 6778429477) (lf 112158239883340) (lf 6778429477) (lf 6778429477)) (lf 6510223439) (lf 3309863) (lf 918820093944234012))) (node (node (node (lf 106507) (lf 918834384642424884) (lf 106507) (lf 106507)) (node (lf 12282388643) (lf 96766150443016) (lf 12282388643) (lf 12282388643)) (lf 14967070879) (lf 3441003)) (node (node (lf 1220629) (lf 100062001102902) (lf 1220629) (lf 1220629)) (node (lf 55530505183301) (lf 7305703377987562766374) (lf 55530505183301) (lf 55530505183301)) (lf 129207851638955) (lf 100064618610742)) (node (node (lf 4228112411) (lf 1026932871938015296) (lf 4228112411) (lf 4228112411)) (lf 113813212455107) (lf 2023647) (lf 128652189565034)) (node (node (lf 1035927981531652230) (lf 1053967664244621398) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 5839151171) (lf 3359031) (lf 1026906485001322524)))) (node (node (node (node (lf 1597573) (lf 1053942375476805672) (lf 1597573) (lf 1597573)) (node (lf 2885984269) (lf 1053968764695822438) (lf 2885984269) (lf 2885984269)) (lf 52232641372183) (lf 3211591)) (node (node (lf 1187975) (lf 125351036977204) (lf 1187975) (lf 1187975)) (node (lf 1531963) (lf 91269397528596) (lf 1531963) (lf 1531963)) (lf 15369789635) (lf 3539321)) (node (node (lf 2214764553) (lf 8412697182392592056374) (lf 2214764553) (lf 2214764553)) (node (lf 98531217785703672605851654) (lf 7305793455477668479024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 24696963120) (lf 119855827861568)) (node (node (lf 4362346513) (lf 8043699260418551283784) (lf 4362346513) (lf 4362346513)) (lf 12249052440094493458444) (lf 3211529) (lf 1035913683047710748))) (node (node (node (lf 4630814725) (lf 126450682822696) (lf 4630814725) (lf 4630814725)) (node (lf 12819243183) (lf 11006861348) (lf 12819243183) (lf 12819243183)) (lf 1777864) (lf 3342673)) (node (node (lf 2214731789) (lf 119852807929908) (lf 2214731789) (lf 2214731789)) (node (lf 35738356211759) (lf 108861718052886) (lf 35738356211759) (lf 35738356211759)) (lf 1044961022799544484) (lf 85769960259595)) (node (node (lf 120409073868947) (lf 8043681238323460374586) (lf 120409073868947) (lf 120409073868947)) (node (lf 48933703852041) (lf 15570960464) (lf 48933703852041) (lf 48933703852041)) (lf 2023603) (lf 112159514951756)) (node (node (lf 15235063971) (lf 1026932871938097228) (lf 15235063971) (lf 15235063971)) (lf 6375989319) (lf 3162395) (lf 1026906483658850332))) (node (node (node (lf 1122439) (lf 1053962166686400552) (lf 1122439) (lf 1122439)) (node (lf 11879694480) (lf 8191020976244990836744) (lf 11879694480) (lf 11879694480)) (lf 6510321741) (lf 3490145)) (node (node (lf 14027071633) (lf 126451891093556) (lf 14027071633) (lf 14027071633)) (node (lf 13356277955) (lf 118757993938976) (lf 13356277955) (lf 13356277955)) (lf 128108541542600) (lf 119852807651339)) (node (node (lf 88521223397517) (lf 1035930175722487866) (lf 88521223397517) (lf 88521223397517)) (lf 128106595131529) (lf 2023607) (lf 125353654517856)) (node (node (lf 125355399856260) (lf 1035940072535146572) (lf 125355399856260) (lf 125355399856260)) (lf 6510223433) (lf 3522857) (lf 1035913683047989276))) (node (node (node (lf 1155211) (lf 1026920777309929524) (lf 1155211) (lf 1155211)) (node (lf 1387172460461703204) (lf 8781442887394336833544) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 53332555800657) (lf 3375473)) (node (node (lf 10537312389) (lf 900819986804178998) (lf 10537312389) (lf 10537312389)) (node (lf 112713432342723) (lf 104464745218086) (lf 112713432342723) (lf 112713432342723)) (lf 129207784521898) (lf 102263641604154)) (node (node (lf 6375858207) (lf 125351037157440) (lf 6375858207) (lf 6375858207)) (lf 129207314784459) (lf 16577847519) (lf 85766202261532)) (node (node (lf 26940786663433) (lf 128650914381910) (lf 26940786663433) (lf 26940786663433)) (lf 14698569923) (lf 3473723) (lf 100059182432296)))) (node (node (node (node (lf 1335435) (lf 102260353220648) (lf 1335435) (lf 1335435)) (node (lf 164929965735948) (lf 720658411603361814) (lf 164929965735948) (lf 164929965735948)) (lf 103367511405016791359471638) (lf 3457353)) (node (node (lf 1302667) (lf 918844280247222324) (lf 1302667) (lf 1302667)) (node (lf 11585104749883086422042) (lf 118757188632596) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15504007331) (lf 3391869)) (node (node (lf 1261056276323024916) (lf 1035927976699232310) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1035941177416278150) (lf 1071984266475061296) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 958563) (lf 8053587979)) (node (node (lf 87046201075363972919820304) (lf 109957605933128) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 112713566560397) (lf 3195149) (lf 8043600157037493141532))) (node (node (node (lf 13221568645) (lf 981894675969933352) (lf 13221568645) (lf 13221568645)) (node (lf 16040452267) (lf 11409465386) (lf 16040452267) (lf 16040452267)) (lf 104576584825608357357961290) (lf 3359067)) (node (node (lf 5435957257) (lf 128649974693940) (lf 5435957257) (lf 5435957257)) (node (lf 12819325111) (lf 15570485270) (lf 12819325111) (lf 12819325111)) (lf 56631493189671) (lf 9328918568)) (node (node (lf 8043618172539877081226) (lf 918836585008037946) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 119310502125765) (lf 135255098540210) (lf 125351037157387)) (node (node (lf 12013887651) (lf 981896875395989580) (lf 12013887651) (lf 12013887651)) (lf 16040730831) (lf 3391773) (lf 8043681221830785957916))) (node (node (node (lf 1122313) (lf 8053850152) (lf 1122313) (lf 1122313)) (node (lf 11879694480) (lf 7969669054559328321544) (lf 11879694480) (lf 11879694480)) (lf 1826911) (lf 3391845)) (node (node (lf 10134659219) (lf 7527109351664846848054) (lf 10134659219) (lf 10134659219)) (node (lf 13624729795) (lf 8191237162221244547104) (lf 13624729795) (lf 13624729795)) (lf 1925227) (lf 125351036878859)) (node (node (lf 87971467575444) (lf 918844280247222336) (lf 87971467575444) (lf 87971467575444)) (lf 128107668906121) (lf 1693419988264583256) (lf 9060679776)) (node (node (lf 1368103) (lf 1035947767908483158) (lf 1368103) (lf 1368103)) (lf 114912858317001) (lf 3506477) (lf 8412697168098940895260))) (node (node (node (lf 1155085) (lf 102258876825652) (lf 1155085) (lf 1155085)) (node (lf 1499191) (lf 118756383326216) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 3482023)) (node (node (lf 5838921751) (lf 8043699250522946633782) (lf 5838921751) (lf 5838921751)) (node (lf 15369543875) (lf 114360350015526) (lf 15369543875) (lf 15369543875)) (lf 7449927759) (lf 102261024309255)) (node (node (lf 14966595743) (lf 119853210615872) (lf 14966595743) (lf 14966595743)) (lf 8634058124478226456714) (lf 135255903944894) (lf 85768349745180)) (node (node (lf 1333091880732491784) (lf 119854821277786) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14161584277) (lf 3309887) (lf 5771788328))))) (node (node (node (node (node (lf 286725) (lf 8053489704) (lf 286725) (lf 286725)) (node (lf 837765199679471754) (lf 1053967664244621408) (lf 837765199679471754) (lf 837765199679471754)) (lf 14497120404) (lf 3506497)) (node (node (lf 112710479093893) (lf 1053944574500094004) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642841239) (lf 91268860657676) (lf 105015642841239) (lf 105015642841239)) (lf 1859683) (lf 3252619)) (node (node (lf 819742003734659206) (lf 981884780365398070) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13758931077) (lf 96768432144426) (lf 13758931077) (lf 13758931077)) (lf 131407411994799) (lf 102263642062906)) (node (node (lf 14966579351) (lf 128649974775872) (lf 14966579351) (lf 14966579351)) (lf 51132727140427) (lf 3318163) (lf 837755296490618908))) (node (node (node (lf 872488965) (lf 102262634922024) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 792721503602212896) (lf 3288719399) (lf 3288719399)) (lf 66526426882121) (lf 3440973)) (node (node (lf 1695879) (lf 112155958018100) (lf 1695879) (lf 1695879)) (node (lf 104466155389082) (lf 8191075027137100775446) (lf 104466155389082) (lf 104466155389082)) (lf 1603345245797105700) (lf 3539325)) (node (node (lf 85232590831888008332066826) (lf 1053942376416755766) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 40136939708425) (lf 15570862148) (lf 40136939708425) (lf 40136939708425)) (lf 1007699) (lf 981894675969933319)) (node (node (lf 10805805200) (lf 981894676372734024) (lf 10805805200) (lf 10805805200)) (lf 1695823) (lf 3211535) (lf 8043618171436002656284))) (node (node (node (lf 13221666949) (lf 112158239719464) (lf 13221666949) (lf 13221666949)) (node (lf 4362477615) (lf 13959651408) (lf 4362477615) (lf 4362477615)) (lf 122060489244874) (lf 3162463)) (node (node (lf 10805715085) (lf 119854821228596) (lf 10805715085) (lf 10805715085)) (node (lf 175926223028256) (lf 7305658338692754096160) (lf 175926223028256) (lf 175926223028256)) (lf 131407277777095) (lf 9060220980)) (node (node (lf 18143888187405) (lf 1026922976333447226) (lf 18143888187405) (lf 18143888187405)) (lf 128107668906183) (lf 8121147495) (lf 119853210615815)) (node (node (lf 3557105701) (lf 1026932871938179148) (lf 3557105701) (lf 3557105701)) (lf 16040714439) (lf 3277089) (lf 918820092333621276))) (node (node (node (lf 900799099506311300) (lf 837769590141796404) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3557187603) (lf 8191075019440519381000) (lf 3557187603) (lf 3557187603)) (lf 105784551419033653416149022) (lf 3457383)) (node (node (lf 12013723795) (lf 918834384642506806) (lf 12013723795) (lf 12013723795)) (node (lf 8338874188302428700867) (lf 15570599972) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 131407411962059) (lf 9329115188)) (node (node (lf 2214846487) (lf 109959216431168) (lf 2214846487) (lf 2214846487)) (lf 58829979623499) (lf 1007709) (lf 126451891093515)) (node (node (lf 819750800901554310) (lf 128649974775894) (lf 819750800901554310) (lf 819750800901554310)) (lf 114912656949392) (lf 3473717) (lf 1053928081825988636)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981884780365135912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 128650914381920) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 52232641470535) (lf 3195205)) (node (node (lf 918820095354028164) (lf 5771886644) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1107986125593821334) (lf 87970862596116) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7181459523) (lf 3449251)) (node (node (lf 2214780937) (lf 1053942375477067830) (lf 2214780937) (lf 2214780937)) (node (lf 1630279) (lf 118759067680816) (lf 1630279) (lf 1630279)) (lf 1076488969238724782) (lf 112159246352448)) (node (node (lf 4362346525) (lf 1053968763756265536) (lf 4362346525) (lf 4362346525)) (lf 44535388872717) (lf 3514795) (lf 981870486713958428))) (node (node (node (lf 2483134469) (lf 119852807749672) (lf 2483134469) (lf 2483134469)) (node (lf 4228243495) (lf 972865488697360416) (lf 4228243495) (lf 4228243495)) (lf 6510288969) (lf 3211601)) (node (node (lf 7600842271574581133446) (lf 1035940071326974004) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35738356244535) (lf 7305703369191469744150) (lf 35738356244535) (lf 35738356244535)) (lf 128108474179749) (lf 102263641554955)) (node (node (lf 120407060603027) (lf 102262634971194) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933703852101) (lf 15570878534) (lf 48933703852101) (lf 48933703852101)) (lf 111830139851395718072385586) (lf 109960223457352)) (node (node (lf 11208532131) (lf 109959216627784) (lf 11208532131) (lf 11208532131)) (lf 7449747535) (lf 3326223) (lf 85767678853148))) (node (node (node (lf 188423) (lf 8053768232) (lf 188423) (lf 188423)) (node (lf 532529) (lf 972891876573773904) (lf 532529) (lf 532529)) (lf 6510321755) (lf 3375457)) (node (node (lf 11879456905) (lf 8053850164) (lf 11879456905) (lf 11879456905)) (node (lf 4765294659) (lf 107762877497376) (lf 4765294659) (lf 4765294659)) (lf 9076843046387410583718) (lf 9060401204)) (node (node (lf 10478164980977407000588) (lf 8634058113476532584506) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 114912455598217) (lf 7986798647) (lf 119854821228555)) (node (node (lf 55528894275589) (lf 8634103159368411021388) (lf 55528894275589) (lf 55528894275589)) (lf 53331750395977) (lf 3408169) (lf 981870486714236956))) (node (node (node (lf 221195) (lf 100061329932340) (lf 221195) (lf 221195)) (node (lf 12282388627) (lf 7231916385199915925512) (lf 12282388627) (lf 12282388627)) (lf 122610177917086) (lf 3457387)) (node (node (lf 3556941843) (lf 1053942375476887606) (lf 3556941843) (lf 3556941843)) (node (lf 11953832472922519257092) (lf 7969786164642314584102) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 130857656139978) (lf 1026920779659116598)) (node (node (lf 6375596059) (lf 1053954470104891456) (lf 6375596059) (lf 6375596059)) (lf 129206509478091) (lf 2023615) (lf 85765396955164)) (node (node (lf 8486322024707295297670) (lf 125352379449430) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1794259) (lf 3522871) (lf 8634112140179386712092)))) (node (node (node (node (lf 1204359) (lf 100063611633704) (lf 1204359) (lf 1204359)) (node (lf 3288637453) (lf 792710508083281932) (lf 3288637453) (lf 3288637453)) (lf 65426780905495) (lf 3227975)) (node (node (lf 1302673) (lf 126450682822708) (lf 1302673) (lf 1302673)) (node (lf 34638576050203) (lf 96766955749396) (lf 34638576050203) (lf 34638576050203)) (lf 15369789603) (lf 3187075)) (node (node (lf 5972959253) (lf 8634058111277509328950) (lf 5972959253) (lf 5972959253)) (node (lf 927851487757353094) (lf 7674728336952530599984) (lf 927851487757353094) (lf 927851487757353094)) (lf 202317522141232) (lf 9060483136)) (node (node (lf 6509830161) (lf 918844281589432392) (lf 6509830161) (lf 6509830161)) (lf 12249052440094493409292) (lf 3227913) (lf 85769960456220))) (node (node (node (lf 9463472261) (lf 128649974513704) (lf 9463472261) (lf 9463472261)) (node (lf 16040468655) (lf 936838890701586468) (lf 16040468655) (lf 16040468655)) (lf 1794139) (lf 3359063)) (node (node (lf 5435957261) (lf 6443155508) (lf 5435957261) (lf 5435957261)) (node (lf 35738356211743) (lf 114359276273686) (lf 35738356211743) (lf 35738356211743)) (lf 125909249589412) (lf 100064618266664)) (node (node (lf 6862900449933387776138) (lf 900822186498523194) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12101460473106039095364) (lf 122060286967896) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1859795) (lf 112159246712908)) (node (node (lf 11476983971) (lf 1035940071327055948) (lf 11476983971) (lf 11476983971)) (lf 14027448523) (lf 3195163) (lf 1053928081825726492))) (node (node (node (lf 1237127) (lf 119854821228584) (lf 1237127) (lf 1237127)) (node (lf 1450158) (lf 5903633718300100444168) (lf 1450158) (lf 1450158)) (lf 6510321693) (lf 3514795)) (node (node (lf 14027202705) (lf 128650914381876) (lf 14027202705) (lf 14027202705)) (node (lf 13624713411) (lf 122056528871456) (lf 13624713411) (lf 13624713411)) (lf 15638249700) (lf 9060483124)) (node (node (lf 86322065875085) (lf 102262635233338) (lf 86322065875085) (lf 86322065875085)) (lf 128107668971721) (lf 16577781943) (lf 126452897726560)) (node (node (lf 125355399856260) (lf 1053954471044661324) (lf 125355399856260) (lf 125355399856260)) (lf 5436416017) (lf 3391789) (lf 1053928081825906716))) (node (node (node (lf 1269899) (lf 1035927976698888244) (lf 1269899) (lf 1269899)) (node (lf 1387172460461703188) (lf 107761266884616) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 53332555800609) (lf 3408241)) (node (node (lf 85771907383428) (lf 8043681236124437119030) (lf 85771907383428) (lf 85771907383428)) (node (lf 13490495683) (lf 107763280150566) (lf 13490495683) (lf 13490495683)) (lf 1957999) (lf 900822189115768890)) (node (node (lf 10805829787) (lf 126450683002944) (lf 10805829787) (lf 10805829787)) (lf 129207314768067) (lf 16577847487) (lf 900805692213231644)) (node (node (lf 26940786647049) (lf 1026940568519573594) (lf 26940786647049) (lf 26940786647049)) (lf 14698569875) (lf 3211583) (lf 102258474123304)))) (node (node (node (node (lf 1335443) (lf 102261024309288) (lf 1335443) (lf 1335443)) (node (lf 164929563033612) (lf 10067337238) (lf 164929563033612) (lf 164929563033612)) (lf 1777753) (lf 3162443)) (node (node (lf 1433739) (lf 109956934729780) (lf 1433739) (lf 1433739)) (node (lf 105015911211163) (lf 6125039690877872898070) (lf 105015911211163) (lf 105015911211163)) (lf 15772442819) (lf 3416479)) (node (node (lf 1261056275651919880) (lf 1053942375477149750) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1035941177349128326) (lf 114361960628286) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1007735) (lf 109956934729735)) (node (node (lf 88521290514576) (lf 1026930672914841672) (lf 88521290514576) (lf 88521290514576)) (lf 114362968260804) (lf 3244301) (lf 819740900531290140))) (node (node (node (lf 10000375941) (lf 109957605818408) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 11812118576) (lf 12819226791) (lf 12819226791)) (lf 104576584825608357357961242) (lf 3391835)) (node (node (lf 3288604689) (lf 8053768244) (lf 3288604689) (lf 3288604689)) (node (lf 12819325103) (lf 8781587010278994346006) (lf 12819325103) (lf 12819325103)) (lf 61029808136231) (lf 125351036780555)) (node (node (lf 1286173) (lf 8412634134196832010298) (lf 1286173) (lf 1286173)) (lf 128106595147973) (lf 991349) (lf 126452897726550)) (node (node (lf 15235113123) (lf 8412697194487219961932) (lf 15235113123) (lf 15235113123)) (lf 13893198023) (lf 3440925) (lf 900805693824106524))) (node (node (node (lf 4899282953) (lf 125352379449384) (lf 4899282953) (lf 4899282953)) (node (lf 1450128) (lf 8191029983444245594120) (lf 1450128) (lf 1450128)) (lf 53332690034775) (lf 3424613)) (node (node (lf 10403094675) (lf 837769592020877366) (lf 10403094675) (lf 10403094675)) (node (lf 14161600707) (lf 8191246169420499304480) (lf 14161600707) (lf 14161600707)) (lf 61030076604459) (lf 128651921014836)) (node (node (lf 87971467575436) (lf 109956934729792) (lf 87971467575436) (lf 87971467575436)) (lf 7969930299079227113608) (lf 206716307144792) (lf 8053850123)) (node (node (lf 56628540153895) (lf 1053962166686400598) (lf 56628540153895) (lf 56628540153895)) (lf 114912724066449) (lf 3522861) (lf 8634058096983858167836))) (node (node (node (lf 5167620109) (lf 900822184887795764) (lf 5167620109) (lf 5167620109)) (node (lf 34638307581975) (lf 122054918258696) (lf 34638307581975) (lf 34638307581975)) (lf 12986944728738600517664) (lf 3539313)) (node (node (lf 819742003734659206) (lf 918834385984782390) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 13758963909) (lf 118758396592166) (lf 13758963909) (lf 13758963909)) (lf 7449927727) (lf 102263641866298)) (node (node (lf 10671579287) (lf 1026940568519524416) (lf 10671579287) (lf 10671579287)) (lf 8634058123378647646346) (lf 3162371) (lf 1026906483658653724)) (node (node (lf 1400875) (lf 8634103167064992415834) (lf 1400875) (lf 1400875)) (lf 14564237461) (lf 3350935) (lf 119852807651368))))) (node (node (node (node (node (lf 548869) (lf 100059853537320) (lf 548869) (lf 548869)) (node (lf 1053937981793255562) (lf 125352379449440) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 52232775721031) (lf 3522881)) (node (node (lf 702640716170477700) (lf 102262634922036) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 855784546461073558) (lf 96766418878476) (lf 855784546461073558) (lf 855784546461073558)) (lf 6913040483) (lf 3375481)) (node (node (lf 2214780949) (lf 100062001283126) (lf 2214780949) (lf 2214780949)) (node (lf 125907840311429) (lf 107763951239216) (lf 125907840311429) (lf 125907840311429)) (lf 16040943823) (lf 102262634921995)) (node (node (lf 14966841503) (lf 8053850176) (lf 14966841503) (lf 14966841503)) (lf 44535388921869) (lf 3350935) (lf 85766202359836))) (node (node (node (lf 2483101701) (lf 109955995140136) (lf 2483101701) (lf 2483101701)) (node (lf 4228259887) (lf 10738376736) (lf 4228259887) (lf 4228259887)) (lf 5973401673) (lf 3457357)) (node (node (lf 1433759) (lf 981896874993221684) (lf 1433759) (lf 1433759)) (node (lf 102816283967642) (lf 6494001593950499291158) (lf 102816283967642) (lf 102816283967642)) (lf 13134604253569890156580) (lf 3383707)) (node (node (lf 85232590957989897477251082) (lf 102260353269818) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 48933703852103) (lf 114362497499206) (lf 48933703852103) (lf 48933703852103)) (lf 1007667) (lf 981894675969933323)) (node (node (lf 2617548835) (lf 8634058121173113978952) (lf 2617548835) (lf 2617548835)) (lf 5436465227) (lf 3244303) (lf 837755299040804892))) (node (node (node (lf 13221798021) (lf 6443155496) (lf 13221798021) (lf 13221798021)) (node (lf 4362477615) (lf 14496522328) (lf 4362477615) (lf 4362477615)) (lf 122060489244826) (lf 3277151)) (node (node (lf 11879456909) (lf 125351037239348) (lf 11879456909) (lf 11879456909)) (node (lf 1441187619047604256) (lf 8191102054232423186464) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 131407277777063) (lf 4295393291)) (node (node (lf 51129505521677) (lf 1035930175722405946) (lf 51129505521677) (lf 51129505521677)) (lf 119310502125705) (lf 8121147479) (lf 119856096346202)) (node (node (lf 6778331173) (lf 1035940071327137868) (lf 6778331173) (lf 6778331173)) (lf 16040845519) (lf 3162407) (lf 8412634117704157593628))) (node (node (node (lf 109960357789828) (lf 100059853537332) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959873587) (lf 90169080578056) (lf 3959873587) (lf 3959873587)) (lf 12913153249393756454942) (lf 3359083)) (node (node (lf 14161207443) (lf 100061330014262) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 93469628776486) (lf 1613893) (lf 1613893)) (lf 131407411962027) (lf 100064618348598)) (node (node (lf 4228128799) (lf 981896874993221696) (lf 4228128799) (lf 4228128799)) (lf 99739700883462732043010058) (lf 208915397509212) (lf 126453166309478)) (node (node (lf 1035923583015338118) (lf 8053850198) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1728595) (lf 3506485) (lf 85769960816668)))) (node (node (node (node (lf 1204357) (lf 100062001020968) (lf 1204357) (lf 1204357)) (node (lf 3288686629) (lf 1035953266674679908) (lf 3288686629) (lf 3288686629)) (lf 47834326425623) (lf 3227973)) (node (node (lf 81605370723245044590002182) (lf 119852807749684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107989974220062870) (lf 7305631310497920057364) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15504023779) (lf 3473785)) (node (node (lf 5972959255) (lf 100063611895862) (lf 5972959255) (lf 5972959255)) (node (lf 56630687899719) (lf 122057602613296) (lf 56630687899719) (lf 56630687899719)) (lf 7449747505) (lf 5771886603)) (node (node (lf 6509830173) (lf 126451891093568) (lf 6509830173) (lf 6509830173)) (lf 51132727140365) (lf 3547567) (lf 85768349843484))) (node (node (node (lf 4630618117) (lf 6442975272) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 792723702222815268) (lf 7449600047) (lf 7449600047)) (lf 8120967257) (lf 3244369)) (node (node (lf 1187857) (lf 1053954470104891444) (lf 1187857) (lf 1187857)) (node (lf 35738356244527) (lf 8781442895090918227990) (lf 35738356244527) (lf 35738356244527)) (lf 127558718603460) (lf 9060679691)) (node (node (lf 120409073885339) (lf 7527172404258653405242) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535120437257) (lf 118760812511306) (lf 44535120437257) (lf 44535120437257)) (lf 2023651) (lf 109960491892808)) (node (node (lf 11476967587) (lf 1053952272021405768) (lf 11476967587) (lf 11476967587)) (lf 5302214727) (lf 3408153) (lf 981870486714056732))) (node (node (node (lf 319495) (lf 119853210615848) (lf 319495) (lf 319495)) (node (lf 4362477609) (lf 1071978764957499486) (lf 4362477609) (lf 4362477609)) (lf 6241869901) (lf 3408225)) (node (node (lf 14026940553) (lf 1053967664244621364) (lf 14026940553) (lf 14026940553)) (node (lf 5033730115) (lf 108862389141536) (lf 5033730115) (lf 5033730115)) (lf 9076870067985174806694) (lf 5771788299)) (node (node (lf 10478164982626875768844) (lf 981886981401952314) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 128107668906181) (lf 7986667575) (lf 119856096542810)) (node (node (lf 11074289796) (lf 1026932873280389196) (lf 11074289796) (lf 11074289796)) (lf 5436448841) (lf 3424553) (lf 85768350122012))) (node (node (node (lf 352267) (lf 981884780365135924) (lf 352267) (lf 352267)) (node (lf 12550824099) (lf 7305703361494888349704) (lf 12550824099) (lf 12550824099)) (lf 53332690018385) (lf 3285391)) (node (node (lf 3557007381) (lf 100063611715638) (lf 3557007381) (lf 3557007381)) (node (lf 97926681079912863791333380) (lf 1044931881713664038) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 130857656139946) (lf 100064618807350)) (node (node (lf 4228112407) (lf 112158239719488) (lf 4228112407) (lf 4228112407)) (lf 120410282221763) (lf 1958079) (lf 819740897712603164)) (node (node (lf 26940786663461) (lf 1053968763756265558) (lf 26940786663461) (lf 26940786663461)) (lf 1728707) (lf 3359035) (lf 1035913684256079900)))) (node (node (node (node (lf 1335431) (lf 102258876825640) (lf 1335431) (lf 1335431)) (node (lf 1351106279309082636) (lf 792710508485935116) (lf 1351106279309082636) (lf 1351106279309082636)) (lf 103367511432038939215151174) (lf 3293511)) (node (node (lf 1433745) (lf 128649974513716) (lf 1433745) (lf 1433745)) (node (lf 11585104751532957909034) (lf 108861583835156) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 15772475619) (lf 3219847)) (node (node (lf 5972860937) (lf 981884782378696758) (lf 5972860937) (lf 5972860937)) (node (lf 8486430125394151096454) (lf 7674737344151785357360) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 24696717360) (lf 126450682822667)) (node (node (lf 6510092321) (lf 8633995070778330677320) (lf 6510092321) (lf 6510092321)) (lf 114912724082885) (lf 3326217) (lf 819740898383806492))) (node (node (node (lf 10000343173) (lf 8053588008) (lf 10000343173) (lf 10000343173)) (node (lf 11745452199) (lf 999890384593862694) (lf 11745452199) (lf 11745452199)) (lf 51133398212635) (lf 3424599)) (node (node (lf 2214731785) (lf 125351037157428) (lf 2214731785) (lf 2214731785)) (node (lf 11732417495893935505438) (lf 118757322850326) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 127558718357668) (lf 4295294987)) (node (node (lf 8043492070650799079562) (lf 900822188109135930) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12101460473106039095304) (lf 15571026008) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1859763) (lf 9060483158)) (node (node (lf 12013854883) (lf 1053954470104973388) (lf 12013854883) (lf 12013854883)) (lf 14027448519) (lf 3244315) (lf 85769960554524))) (node (node (node (lf 1368199) (lf 125351037239336) (lf 1368199) (lf 1368199)) (node (lf 11879694480) (lf 82472499068936) (lf 11879694480) (lf 11879694480)) (lf 6241755165) (lf 3539297)) (node (node (lf 1204243) (lf 837769590544482358) (lf 1204243) (lf 1204243)) (node (lf 14161584323) (lf 15570567200) (lf 14161584323) (lf 14161584323)) (lf 15638249672) (lf 9328918580)) (node (node (lf 88521223348365) (lf 1035930176930496570) (lf 88521223348365) (lf 88521223348365)) (lf 119311039013001) (lf 1693419988264583256) (lf 126450683084811)) (node (node (lf 125355399856260) (lf 119853210615894) (lf 125355399856260) (lf 125355399856260)) (lf 6510223377) (lf 3440941) (lf 85769960734748))) (node (node (node (lf 1400971) (lf 1053942375476805684) (lf 1400971) (lf 1400971)) (node (lf 11363716796102272647188) (lf 108860778528776) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 53332555735073) (lf 3441009)) (node (node (lf 5838659603) (lf 900819987475267638) (lf 5838659603) (lf 5838659603)) (node (lf 13758931139) (lf 108862791794726) (lf 13758931139) (lf 13758931139)) (lf 7449960551) (lf 918836587625283642)) (node (node (lf 10805829783) (lf 128649974693952) (lf 10805829783) (lf 10805829783)) (lf 8043708269824413548682) (lf 16577716415) (lf 918820090991149084)) (node (node (lf 1333091880732508196) (lf 1035947767908532314) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 14564352197) (lf 3244351) (lf 4295393320)))) (node (node (node (node (lf 1597587) (lf 1026922976333217832) (lf 1597587) (lf 1597587)) (node (lf 164929965686796) (lf 936831193717538838) (lf 164929965686796) (lf 164929965686796)) (lf 53332287348809) (lf 3195211)) (node (node (lf 1695883) (lf 981894675969933364) (lf 1695883) (lf 1695883)) (node (lf 102816351084699) (lf 87970996813846) (lf 102816351084699) (lf 102816351084699)) (lf 15772442787) (lf 3441021)) (node (node (lf 1261056276323008520) (lf 100063611977782) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 1646665) (lf 108864805060676) (lf 1646665) (lf 1646665)) (lf 974947) (lf 109960223178824)) (node (node (lf 10805821596) (lf 1035937872303800392) (lf 10805821596) (lf 10805821596)) (lf 114362968260748) (lf 3260685) (lf 8412535038512355262492))) (node (node (node (lf 11074117765) (lf 109959216431144) (lf 11074117765) (lf 11074117765)) (node (lf 16040452263) (lf 11812167728) (lf 16040452263) (lf 16040452263)) (lf 104576584816600607743361050) (lf 3440987)) (node (node (lf 5436088337) (lf 119853210615860) (lf 5436088337) (lf 5436088337)) (node (lf 12819325087) (lf 91269800181786) (lf 12819325087) (lf 12819325087)) (lf 13208400242012121219110) (lf 8053391371)) (node (node (lf 18143888236565) (lf 918836586618650682) (lf 18143888236565) (lf 18143888236565)) (lf 110514274869385) (lf 958565) (lf 126450683002891)) (node (node (lf 8338730055520019054755) (lf 8486484170782192386124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14966972619) (lf 3490077) (lf 8633977032190565351452))) (node (node (node (lf 79791760605864921497911300) (lf 1053968763756265512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 87970057289736) (lf 1466419) (lf 1466419)) (lf 53332690001999) (lf 3457381)) (node (node (lf 12013707411) (lf 837769592691966006) (lf 12013707411) (lf 12013707411)) (node (lf 15235342531) (lf 91270471270436) (lf 15235342531) (lf 15235342531)) (lf 13355992209000575549514) (lf 128652189450292)) (node (node (lf 86321998758028) (lf 981894675969933376) (lf 86321998758028) (lf 86321998758028)) (lf 8560226109437932765320) (lf 1007723) (lf 9329115232)) (node (node (lf 88859811084653856798556166) (lf 119854821228630) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912791199944) (lf 3375413) (lf 981870488727535644))) (node (node (node (lf 81000833945388945089052676) (lf 102260353220660) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512784544503578662) (lf 15570370568) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 12986944728738600452128) (lf 3359091)) (node (node (lf 86871553228934) (lf 8412634131997808754742) (lf 86871553228934) (lf 86871553228934)) (node (lf 125907840344261) (lf 122056931524646) (lf 125907840344261) (lf 125907840344261)) (lf 13503516619794991923246) (lf 102261024309259)) (node (node (lf 12819095707) (lf 1053962166686400576) (lf 12819095707) (lf 12819095707)) (lf 8634058124478159274122) (lf 3187075) (lf 1053928081825529884)) (node (node (lf 7181131819) (lf 1026940569861783642) (lf 7181131819) (lf 7181131819)) (lf 14497235140) (lf 3408193) (lf 6442876968))))) (node (node (node (node (node (lf 548871) (lf 900819985864507432) (lf 548871) (lf 548871)) (node (lf 1053944579064422538) (lf 1053968763756265568) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 52232775720983) (lf 3547567)) (node (node (lf 918813498284261508) (lf 109955995140148) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107989974220161190) (lf 82473304375316) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7181475939) (lf 3408249)) (node (node (lf 1543675913) (lf 1026920777310191670) (lf 1543675913) (lf 1543675913)) (node (lf 15369543813) (lf 108863462883376) (lf 15369543813) (lf 15369543813)) (lf 16040943791) (lf 109960223064128)) (node (node (lf 1318945) (lf 1053967664244621376) (lf 1318945) (lf 1318945)) (lf 42336231399437) (lf 3449251) (lf 918820090991247388))) (node (node (node (lf 4630585349) (lf 112155286831144) (lf 4630585349) (lf 4630585349)) (node (lf 7449485359) (lf 10738425888) (lf 7449485359) (lf 7449485359)) (lf 8120901719) (lf 3490125)) (node (node (lf 1695903) (lf 112156629106740) (lf 1695903) (lf 1695903)) (node (lf 855786745484361882) (lf 91269531746326) (lf 855786745484361882) (lf 855786745484361882)) (lf 1603345245796859940) (lf 9060122635)) (node (node (lf 102815008792731) (lf 981886979388473402) (lf 102815008792731) (lf 102815008792731)) (node (lf 44535120453641) (lf 118760544075846) (lf 44535120453641) (lf 44535120453641)) (lf 811059) (lf 109960223260744)) (node (node (lf 3422871587) (lf 981894677983346760) (lf 3422871587) (lf 3422871587)) (lf 5436465223) (lf 3260687) (lf 900805692213428252))) (node (node (node (lf 1105927) (lf 125351037157416) (lf 1105927) (lf 1105927)) (node (lf 4362477609) (lf 936857581996605510) (lf 4362477609) (lf 4362477609)) (lf 122060489179290) (lf 3318163)) (node (node (lf 14026940557) (lf 126450683084852) (lf 14026940557) (lf 14026940557)) (node (lf 175926222913568) (lf 96767761055776) (lf 175926222913568) (lf 175926222913568)) (lf 135805324288199) (lf 109960223064116)) (node (node (lf 10478164982626875818004) (lf 102262635151418) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 128106595147913) (lf 8121147447) (lf 1026940570868416602)) (node (node (lf 55528894308389) (lf 1053954470105055308) (lf 55528894308389) (lf 55528894308389)) (lf 1712209) (lf 3211559) (lf 8633995046589074866204))) (node (node (node (lf 109960827576454) (lf 900819985864507444) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550856883) (lf 91268592222216) (lf 12550856883) (lf 12550856883)) (lf 14967070927) (lf 3391851)) (node (node (lf 12013756563) (lf 981884780365217846) (lf 12013756563) (lf 12013756563)) (node (lf 55530505150531) (lf 96768163708966) (lf 55530505150531) (lf 55530505150531)) (lf 131407411765419) (lf 100064618528822)) (node (node (lf 6375612447) (lf 112156629106752) (lf 6375612447) (lf 6375612447)) (lf 99740291179273090748661770) (lf 2023663) (lf 128651921129578)) (node (node (lf 1035927981061849222) (lf 1035953265466703958) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6107619411) (lf 3522869) (lf 8634103132980131954716)))) (node (node (node (node (lf 1335429) (lf 1035927976698888232) (lf 1335429) (lf 1335429)) (node (lf 3288686605) (lf 1053967665184194660) (lf 3288686605) (lf 3288686605)) (lf 65427317907527) (lf 3162439)) (node (node (lf 1187979) (lf 6442975284) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 8191075026037589147668) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15772459235) (lf 3506553)) (node (node (lf 5972877321) (lf 981884780768084022) (lf 5972877321) (lf 5972877321)) (node (lf 98530627489893313900199942) (lf 15570698288) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 24696963152) (lf 9328836672)) (node (node (lf 53330676293661) (lf 128650914381888) (lf 53330676293661) (lf 53330676293661)) (lf 12249052440094493458500) (lf 3178761) (lf 1026906483658752028))) (node (node (node (lf 2483200005) (lf 125351036977192) (lf 2483200005) (lf 2483200005)) (node (lf 11879702699) (lf 792723702625468452) (lf 11879702699) (lf 11879702699)) (lf 8120901705) (lf 3260753)) (node (node (lf 1140957193) (lf 112158239719476) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244511) (lf 107762206408726) (lf 35738356244511) (lf 35738356244511)) (lf 127558718603428) (lf 1053928083772227612)) (node (node (lf 120409073901723) (lf 900822185827434554) (lf 120409073901723) (lf 120409073901723)) (node (lf 48933166948361) (lf 118761215164496) (lf 48933166948361) (lf 48933166948361)) (lf 2023635) (lf 981896878281670732)) (node (node (lf 12013838499) (lf 112156629188684) (lf 12013838499) (lf 12013838499)) (lf 6375989323) (lf 3490073) (lf 85768349941788))) (node (node (node (lf 581639) (lf 1035947767908483112) (lf 581639) (lf 581639)) (node (lf 4362477585) (lf 81372987424776) (lf 4362477585) (lf 4362477585)) (lf 6241869853) (lf 3440993)) (node (node (lf 11879587985) (lf 125352379449396) (lf 11879587985) (lf 11879587985)) (node (lf 5033746499) (lf 114359947362336) (lf 5033746499) (lf 5033746499)) (lf 128108608659657) (lf 119852807651335)) (node (node (lf 88521223397525) (lf 1026922976333529146) (lf 88521223397525) (lf 88521223397525)) (lf 119310502109321) (lf 2023655) (lf 125353386082400)) (node (node (lf 15302172834) (lf 8634112166567665778764) (lf 15302172834) (lf 15302172834)) (lf 6510223437) (lf 3457321) (lf 1026906483659030556))) (node (node (node (lf 614411) (lf 100062001020980) (lf 614411) (lf 614411)) (node (lf 12550824083) (lf 7674638242969750470664) (lf 12550824083) (lf 12550824083)) (lf 53332689952801) (lf 3342703)) (node (node (lf 10537312403) (lf 7527172402059630149686) (lf 10537312403) (lf 10537312403)) (node (lf 11953940559313576148996) (lf 8781442903887011250214) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 130857655943338) (lf 100063611633675)) (node (node (lf 6375596055) (lf 6443155520) (lf 6375596055) (lf 6375596055)) (lf 129206375243971) (lf 1827007) (lf 837755296490520604)) (node (node (lf 22542605918217) (lf 126451891093590) (lf 22542605918217) (lf 22542605918217)) (lf 1728659) (lf 3391803) (lf 1053928082765594652)))) (node (node (node (node (lf 1597575) (lf 918836583665713192) (lf 1597575) (lf 1597575)) (node (lf 164929965735972) (lf 936825696562053132) (lf 164929965735972) (lf 164929965735972)) (lf 103367511432038939215151126) (lf 3342663)) (node (node (lf 1695889) (lf 8053588020) (lf 1695889) (lf 1695889)) (node (lf 11585104751532957909018) (lf 114359142055956) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15504007363) (lf 3375485)) (node (node (lf 5972959241) (lf 1026920777310273590) (lf 5972959241) (lf 5972959241)) (node (lf 1035937878814244998) (lf 1044943977012838448) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 974965) (lf 9060679744)) (node (node (lf 53330676293649) (lf 918844283200045128) (lf 53330676293649) (lf 53330676293649)) (lf 114912724082829) (lf 3178765) (lf 7527091322972686172188))) (node (node (node (lf 11074084997) (lf 109956934729768) (lf 11074084997) (lf 11074084997)) (node (lf 12819226795) (lf 792727000757698602) (lf 12819226795) (lf 12819226795)) (lf 52232909840411) (lf 3490135)) (node (node (lf 3288473609) (lf 126450683002932) (lf 3288473609) (lf 3288473609)) (node (lf 11732412989545260630046) (lf 122055857782806) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1892455) (lf 9060483112)) (node (node (lf 8043618172539944263818) (lf 8043699252721969889338) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12101460473106039078920) (lf 1044949476047454278) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 1728691) (lf 125353386082390)) (node (node (lf 15235080355) (lf 112158239801420) (lf 15235080355) (lf 15235080355)) (lf 14966989007) (lf 3277083) (lf 7527172387765978988572))) (node (node (node (lf 1630343) (lf 128649974775848) (lf 1630343) (lf 1630343)) (node (lf 11879694480) (lf 7674521149379438624776) (lf 11879694480) (lf 11879694480)) (lf 12839366271999406604316) (lf 3375461)) (node (node (lf 1812127763) (lf 7379535399074901999670) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 7305793446681575456800) (lf 15235326147) (lf 15235326147)) (lf 15638233288) (lf 125351036878855)) (node (node (lf 720662262378037388) (lf 1053944575440011322) (lf 720662262378037388) (lf 720662262378037388)) (lf 128107132035209) (lf 206716307161204) (lf 128651921014880)) (node (node (lf 15302172804) (lf 1026940568519524438) (lf 15302172804) (lf 15302172804)) (lf 101553310987325458780586000) (lf 3457325) (lf 981870487116922908))) (node (node (node (lf 1663115) (lf 100063611633716) (lf 1663115) (lf 1663115)) (node (lf 1387172460461588500) (lf 114358336749576) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 53332287299617) (lf 3457393)) (node (node (lf 5838725143) (lf 918834385313693750) (lf 5838725143) (lf 5838725143)) (node (lf 125907840311491) (lf 111061815083046) (lf 125907840311491) (lf 125907840311491)) (lf 7449960495) (lf 102263641784378)) (node (node (lf 12819112095) (lf 8053768256) (lf 12819112095) (lf 12819112095)) (lf 8634004080183119200394) (lf 16040845503) (lf 981870486713860124)) (node (node (lf 1333088032240467976) (lf 1053962166686449754) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 14564352149) (lf 3277119) (lf 112155286732840)))) (node (node (node (node (lf 1597603) (lf 1035930175722176552) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 972859991139221526) (lf 1433647) (lf 1433647)) (lf 66526963769431) (lf 3244363)) (node (node (lf 1302663) (lf 109957605818420) (lf 1302663) (lf 1302663)) (node (lf 104466155454634) (lf 7305631311597431685142) (lf 104466155454634) (lf 104466155454634)) (lf 1876069) (lf 3473789)) (node (node (lf 1269787) (lf 1026920778652483638) (lf 1269787) (lf 1269787)) (node (lf 44535120453701) (lf 114362363281476) (lf 44535120453701) (lf 44535120453701)) (lf 974899) (lf 109956934729739)) (node (node (lf 88521290514576) (lf 1053952271081717832) (lf 88521290514576) (lf 88521290514576)) (lf 112713499443340) (lf 3326221) (lf 819740902141902876))) (node (node (node (lf 13221601413) (lf 981896874993221672) (lf 13221601413) (lf 13221601413)) (node (lf 1450033) (lf 936845487771353136) (lf 1450033) (lf 1450033)) (lf 122610245066955) (lf 3490139)) (node (node (lf 5436219409) (lf 1026940568519524404) (lf 5436219409) (lf 5436219409)) (node (lf 35738356162593) (lf 90170691190816) (lf 35738356162593) (lf 35738356162593)) (lf 128108608643271) (lf 100064618266676)) (node (node (lf 18143888236557) (lf 981886979388653626) (lf 18143888236557) (lf 18143888236557)) (lf 119311039013063) (lf 958517) (lf 126453166162006)) (node (node (lf 1351717) (lf 8634058123372137234508) (lf 1351717) (lf 1351717)) (lf 16040714443) (lf 3522845) (lf 900805695434719260))) (node (node (node (lf 79174032212100) (lf 126451891093544) (lf 79174032212100) (lf 79174032212100)) (node (lf 3691421747) (lf 7305631303900850290696) (lf 3691421747) (lf 3691421747)) (lf 53332690001951) (lf 3539301)) (node (node (lf 14161191059) (lf 8633913996089433210934) (lf 14161191059) (lf 14161191059)) (node (lf 14161633475) (lf 7674593222366639472676) (lf 14161633475) (lf 14161633475)) (lf 13355992209000575549482) (lf 9060679732)) (node (node (lf 87971467526284) (lf 109957605818432) (lf 87971467526284) (lf 87971467526284)) (lf 8560262142083443753096) (lf 1007707) (lf 125353386246244)) (node (node (lf 127005875298467) (lf 125351037239382) (lf 127005875298467) (lf 127005875298467)) (lf 114912791199888) (lf 3391797) (lf 1026906483659112476))) (node (node (node (lf 112709673787525) (lf 981886979388424244) (lf 112709673787525) (lf 112709673787525)) (node (lf 11437512784544503578646) (lf 7674566187574735667212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 12986944728738332016672) (lf 3391859)) (node (node (lf 100065692762246) (lf 8633995060882726027318) (lf 100065692762246) (lf 100065692762246)) (node (lf 15369576645) (lf 15570616358) (lf 15369576645) (lf 15369576645)) (lf 16040943847) (lf 102263910301754)) (node (node (lf 14966579355) (lf 119854821228608) (lf 14966579355) (lf 14966579355)) (lf 1679437) (lf 3195139) (lf 85769960357916)) (node (node (lf 129205167055019) (lf 1035947769116541018) (lf 129205167055019) (lf 129205167055019)) (lf 14497235092) (lf 3440961) (lf 125351036878888))))))
set_option maxRecDepth 524288 in
private def p21370 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x196e1e78b4284eb14fc13a42738a7e09ca13bc53f04ed09c629f82708aaf14ec2ab42998ac20a6214bc561052d156e29d855a894f14f425344a18a7a1282251c53d0945017e029805e8b5f1a2c2d746358d1618d22e6c68b0b99194e345865a8c431a6c33e461b8d3618822e9c69b0ba516e634d85b880171a0c00545a18d2616822bdc6930af5181e349861a8c0b181c30245e78c0e179a2edc6070bb5174630385d08b7f181c2df46518ca6194231fc6530c7d18de32986368c4f194c31345bd8ca616f2332c6790cd5198e33c86628c4b19e431246198cf2186232ec6790cb914ae352852a8cc31a9433245fb8d4a198222bc5fb08ad19b62fd866e8c9317ec32446318bf618c2322c66d0c89170e33685c28aff1a542bf460b8d2a182a2b2c6a30ac91a6635085648cfb1a642b246418d3e15922c0c69d0ac914ae33e852a88af190422b400b8b02002a2bfc57f001515ee2bd800a976f14fc5db443b8abe10ea5c4c07517112e1e03a8b8696eb01045ba4b7b80ea2dea1bac07706e9022e038808a810f01c404341e380aa078a1bbc07706ed0dee03b837a83d701540f541e780aa079a0f2c05503c907a602a81e8841701d4105420380ea080a102c0750409081e03a820696b301d45ac420980ea082218ac0570629040e029810280cf0144033408980e2022207ec05301f9018e0288062826b01cc09a413380e604ca18bc057062d0c6602b831896d30b645b44b4780aa2d1a07dc05301f5300624d802097ff178c2ebc6790bad04060298100810b01c4042464780660304321446188c217de2fb82b68637015c18d45f98c8e17e25bcc03716f116c634985b097fb071c5ab4bfb82ea02aa5adc07516b52fe6028803700c5169e1e084cc811b169c0464bf7876e02aa5fac23304b12fce5d8858e97e30124037858317c52fbe33d86070c0a0b1a5f6cb730999187634a861c86f301dc1bc437d80ee0df25f5c32d07ad2fa6054825497cf0afc3d34be3874a01241678be297cb01245f1c327062116ae2d5808c85ef0bdc25945a18b4202320ebc1d703b9183e30786930c120baa2fbc5f7011919fe34d867f0a552f8602080f28bef169c33685f697bf029412c4bdd81b22f6a07fc05301fd2f6e029818301f92f6602980d917b11836341860c97b305d407e46178bf6185a5ebc03d17ab06b40e645a38b4602325e9cbcb058d10ee22583e708b610ea128c0a504a12f462e7868c979f091c16345ef8d3617ba5e6c6310bf6167a5e5c6890bfd2f262ab8bc78aca1a1c34d8698978b0c042594bc38bc6173e33c85ce9783024c04f805e977f014c06c80fe977b0f8c23d463b8d3618ea5ddc24d05811a2634586888b5316a40464bb98a7e09841394bb784c209c25d6c0c317592ece1dc80aa8b0b03042c24b77806e2dda2c9c6830b2517b635285ec975f03440d04b5d8a7e09c45d085568b331a542cc46158a5615945ae867c8b9314ac5d786568b8b058409f808d00fa168434985968b0b01c401980848b07185c04685850b5515f62e285c90afa160c2c78615176516962d2808c97672ecc02e46138d06184a02fc03500bd2ed61d980aa976700141884bad80e205545d645b78cda16da2d9c6950b652ec6349860e826f01cc09b42518126094207dc0d901f52ebe352867c8ccf1a6c33341d78b9202342c185a8839f073c00781d6827301cc0708138975b00ec042406580a2019233bc055047606ac0f245898b1219da5d5c05705a20c5a5d4c011174f007c0e6434b80720d2a34bc6970ac92e4e1e3839a8bd701cc09c458d8b1a17aa0dbcb930bd906d60da81b70a712e9604083a0974704840a34b91972217b25d0c6870bbf1a6c2ef4b9f87d62e7617d83fc8b0f1a242c385ff05812e6e2a4830d08292e561f583fe88fb159423e8b950d312e660d88020972f065416145e98d4a17a25cac69b0c992e4e35285dc96d709cc2f0c56516d61782340c0f904fd16be340852a8b17162c2d746398d4a18e25c8c6a50d0918ce3528632971f0a84151826d04092e362dd8b8b8d1617825c4c1bb04720812127c54d084203e420b4191849e06441634b87846a08125c2c30107352e0e1b8839a9703155423c83e38d121a2c32743dd87ba025c1f14b7f835e06b41524b7d85420a9403a81ad046e08125bdc1ad04052de602880cb00bd2dde028835900c92dd606e80f296cb0b645b24b7380ee0eec16c837c96e3024c04b846a8627015c18944bf897e131c29c409d813a028c0104b6f8a7a129c5b6c5650cb62dae345869c836306bc0d8853896d3015c1dd831280c30144068835500c1190e028805e83471a4c321419d8346024c0ce4b67819e095a5b2c07707760dd21a5c051019a0d2c0304b638aca0b0434c869b0bf915662a3842d0ab12d86226855f06c62d7e21c85650c722d76352869696b708e41034b598366080a5abc53b0aae128c5aac6870cb31a6c32c4b53842e2d462b285d70cf21a7a21ec55f089a0d8c21e4b4f8a7615142138558969b14ec2a3855896970fb41f780209693092c28a42958ac209941558294968f06cc11a81ea968b112c2af845b07ce10e25a1c451071d2d065a0841f0846257a5a0c95b085225ba59fcb3f11e210a44824b3f883e108c47a4b3d92ee261420e89629677092c10b45558a76155259cc3cd07a22722199c30d0665) (ReplayFast.packedGroup 6 0x121467285569a8f0f7c1ad41d7834a075a63ecc7d0901351622081349a870b1c2408d418ca2180a69fc0e9080506a60d48d2381d2182a58ecbcb0ab52a5e12582c694eb050c058807c866312b4194c533080106a618e80a301220f840d4832900ae014453a8a73063e29da0d4c1a9152e0cb4198805716492a5e198832900ae2c7254ac68d0ab50cc61938329063a015c691432f8bce09da194c1a90662015c02883fb149e2a541938a9686430c8453a832f16390c86194832114e534f62a285549a77155c69ccba104e50cc60d480571a720cc41948327165d0cc65938331164934e602b805114ea29e41928a7683af07b40eb4c9f993e32fa69bc12d04ce0a82680c5511a0133166628bb89a6b071c3694d338a3e09ca111c6870bbe32fa0d4c31d0445069e0d481a70a5534c625c8d2f8aaa14ac3424d2d891a12ba695c4d709aa123425945c580d61712694c4850941349e2ef82769a4b027c04881a09a47088c5928b1f86462c7a690c37109d5347e16783649a3b1a1c68dc5df04e12fce0e484a68c17027c04881a11a0d002668c8a74800700240018bf28b23182c2c84d0780a601446834d19864e0cb458e46b384f61aca5f5c25f17d5345e2ef85fd179d34566378d13998609c2688c2cb05d5343e687873508561c72687c421084a1c9a686c6e90ea6076c35b4d0b94f2043452a4d079516341c527805300a234260828a549a0f014c545805114b92a2e545810b02222a1a545ca8b14b7041c54e4a5180a6014452d8a63020a2942682c12d02b1340e2ef82728e0f1c9c0ca87069a03015402982b904ce0a3a558c05700a601445588a7502162b3267fc1f103de2b8267ec05700aa12342654223814602441f041d78446075a2bec57d03b933ee0bd80fc99f30b2c190830e99ef1f3c20f87de99eb0f5c352862c80c700cc0314c038072300a18ac3c3062933ce0538097034133c6169837499df0b8429c40638182018a676c307008212ca675c19519d330f42ad4ce7877e138c170837699cb1a1c32c84a099c700d40324ce1890e128266fccdf0cba128c28e85270aae2e8413a4cdf8bc61a3413a8cdd8a3e155a632cc6509d5336e1b8839e999f1234667439380f6190431283928d071144341865a99b313d424484dc99af00fc04545e18a7e178266aca6715e60c8c57a4cd395ca2bdc26d8b0099a303a413a4ccf899e12b230ac54b09121852666c07700e6111a665c0f9156d332663e847a998f09cc662c5e70d221552661c65d0bc5330612f80ed04e532fe12f8272997b070c65dc25f16b932e65c58bb68bc317845db4cb78d0e177c5db4cb58a8e2f2629d8bc89967121c2514cb181d20572340c54d0d0132be03b807305b932b6038807302b532ae32085890a1d32a6320865d0941329e32085890a2532962b086208b1b151c2c64c9f8bce327a2c6c27f0aaa16343484ca384c22daa650c5890c81327e34885568b07160c18741bb846a06cc0f241b9837206ec29c4c9d84da326e29c81bb0549326631d864d08f5325e0d581e4992b034c1ef457b809a06942bd4c9380de0ebc2d04179819e05e40554c9187860c62647c4a7191b2d542ab4c8b890e1292644cbc71699321e1258b62990b19a426f4c838a2232062c4868c98ff10dc1b24c7d8ca21a6263dc57f0b2131e624b8c778aa614e263ac17b01c2040a631c3bb18c531ce154825b83f60a7a129c25b012a094a638cb8b0bfd31be24284a298db17ec32b4c6b81b604ca2dcc5b90c9931a617d840298cf0fac1fe4c6584722dea631c2d90629318632085890a29317e12f85e704e13176225847a98b70fac2004c5987d60c042004c5785fe100a270c66509c1315624784ea98a70dc42214c518c9a11e2627c12d0889313617e83a09897182c3154c49832a1202623c2e50941311607884008e7b124c24880208e2b1c5439e86870ec7174c3aac06900da30ea39ec7630e7a15143aa841f0aa9310e1f58442988304b461fc3eb088930f65e582c29877092c10c4c3984960b1261bc5bb0b7e1a2461ac5650a361552619c261053130c60d682048cd31a243344c2f978e1552616c18f029130ae24384e0985301c406180aa984f00340e6433985a20ce41894c2585260ada5f9c31117e601725fbc17901a22fda611c49509d530862c7805c983f0d540334c01830203f224ec49d18013076219846a85bb0fac22442db85ba0b6c29c4c1b82ea03f260cc3a90b41305e00d80f2982b00343214c13891e12b2608c44b0b012fee0298bfa846308c45b34c0f88ee0f5a606c2cb061d302e165857e98130f0418c4c07891e13c2602c38b00f9300e1a7806497e30ed41894beb84e2177c2fe82c097cb130c18d4bc185a20c4a5a1c60b06fe0bb25a0c60b05dd2cf65bf81cc8d4b164c02e46a387860b4418a46a18a56177234fc2cb06210b5e31483d685ab0b5c16a85388d3b05ac2d0469b81921a5601a86428d271a6432884788d1703645e080fc8d07189c34c428d81b203f2142c2850a620a320ebc04d03ad171605885c48cfb0eb45f8457d809e15f233cc0b917d519be5a08b3c8cd70e9c5f2405d80920172270c55d09c1137e2ae84de89bb157426e44398abe10e2252c53d0949048e03581228623013c188436780de0d9a187c04f061d0496035812483bb01340ee436580de0d9203ec06900f9)) (q (ReplayFast.packedGroup 6 0x14bc29984b3007a02145a58b7f035605442668b0d1bfe155c343863b049625d2503ca071c49346e5ab86870a4e346a712ca030392337c0748c8f05ca3892647c1c9191e2fcc723c51f1a253896201841b13c6363c2a2852716ad281e4fb855f140e0dec4e382df05a611346994a079306092c1808e250742281c03c83bf06fa0b7c17083fd0966106c0df855b043a174c3434e25878e0e5420d8d4c940f0c044fb83a1140e0df41708e470965281e180855f015237ec7238bc50a6612346998a07089e150c71287e29c8f01e44c1824b037e08742ea8b8b1b36376c48d4e4581d2106c6c3cd870ab537f6228844b137d35a634b86391bf9051e0c681468b7735a42dd85bf17161594292827492d7114c7218d69029601ec4b54e438a7e16ec2df8b8b0aca14941394d6988a635a2720c41f0852267a2dcc4530b71387e0e48e1e9c7f114422589ba9c7b38f4226844b139138f64fc8451138112662a984990a7138ee4fe844b140938e671c89f9089e1f9271cc44b08a61f7271bc8a7089a22f270dc5431c3538d65c3829e9c4f14cc2978e269c67020c18183a09c6301dc622802105a60e840a98400846f0a941508237040922fe45f844b118938be717878d089e22f2717c44b08a61e2a6bac53b1ae9244648b844b122138b67158967089a25e2715c44b08a2259270dc4291c36128a714c5df1ab11ebe3d6844b0f5d389e0ef84cc9b8337046e24d038aaa100434380e91a0538961fe8401083603a40a98555054a1a1c12e8d029c4714ec6174e2185520a8a699c53b0b022e2c1fe8401083603a46998dd69797063c5e54e1f8b0238765c5865304ea35742524e1b96aa155270cc3eb07fa2e541698043061130b603d8c2c8fc311443f04d759bae160428f8d749c2f14b42a08bc50aaa06fc6c34e1583862152709c1c50ff935761728d5c9c2338443e484510fc9384622a845313913836706845108a61f123d4c7a912ce11543d747a988a2114c3d44e0f88aa1de2706c9c308aa1f7a705ce0b114e11543c64e0b88a2114c3c34e0987d6381e02280410801317e29f8c5e9c0b2e2c6ed4dfb9bf60812701c0fd051d161e2c38556991b32346704e01848e2faa6ffc5430a8a27b26feca0b13e22d145004dcd9b9a15526fdc4931b0937de2f38df69a5f097c6974df9838a2d5a6fbc51f04e137d65c58d589be7097414f45fb8bf61a126f8c4850a862d5a6f7c25f0a9614aa439c54310e537b60ca8c7c9bd714d45be4de980f208726f3cddd123937960e48dcf9b9e2d326f1c1c91a3b097c68e85549bc3150c2ab4ddf807a022a6eec1c91bb7097c1384cef85be33ba197c32f0ac9317e62f85649987330c13a4dd987e604c42224dd78a7e30ba6eac2d907760dda6e9c1a90e4d37462ae848716db2db42514dcf84be34721cac39507660ff41f683eb06f93736343863b1689372e4fb89db883e276a6e4c3530861371e6c385549b8b01dc5a583fd07fe0b4c6e1c0ef0041370603b82d307f60084094815c97432e842ad4dbf88b633226dec0f90b1936ee1be83b3074136e60c68c7c9b6f06343d84dad9b6e36b421689a89b6f26b4505841d13e1159e1df856719de0df24bac97d168a25d26dac55f140131161818c449b67036c0794db18a7614f44674daf831e0f442404dad8852108c4f14dab855635da395c1a90e551ca60d487289b4f0bec6d34d2b9a5612d26d4c53b0a7e1b7a6d3c0f30801359e2a28d669a8335041634c518c7631426d2c0e904e5368e1e8850e9b3f0f1c6a64017802e367a5e9cbd30aa919c633086709b43151c2ab4d9f81460df26cec2e106f9366e15c85510af136662a7848d0999328e2b0853f1945365e2a784cc8cd3150c3348cd89b2b0bf46674d93837e12ca6c8c6510901363e68e855a9b1b1a242ad4d8b8c4216043438b8b1a66155a6c4cb8b04ed2c365848ac708de2c3258ecb1d058d361e6938686986731c41634bcb858e2f2c2ab464b8c72192a1f1c48107c6156a0dbcc33036e2eda6c2c1ad0965360e1e383a09b0302840104d7f85fa12ca6bec045074135ee2f382728447088c5a64d799a722d326bbcc3d169935d65c582729ae705cc0554d718b022e2c65f4d6f860a0e826b6c5ef05291b1e0d486c69ad7146c3104d69831e051a2dcc18f090216e40a34bc7978e156a441c5610aba220a6b3c41f185d358e0c78c7c99eb02e467a439388aa0e4a675c42d19d530de29d8c36984b08a4612467d817219f252dc11114b530160598c0498970e946254a75805229d267dc0e119f5156629d8558971313945c44b59846a2d626b0cd611ac6021a6b2c55f0ac90de61bc837707d60b4c2004d63801e004410280a906ed358604a8097040a007c1bb4d5f879e11e23aac7550ac9357607484008eab176c3aa4d5b8a7e158432046238aaa1a243114d5981d209da6abc6890aad35565a882189aa7071c25141d3803600340e94d518356079a334c6690aa9353e24784ae9a9b1454640855a9a97031c044457d877e08e4273850a8007000c2be41d1835a07426a4c17f18d52e8e2278ba285ab14e416a8cf989320082625c2cd07020d9218ac4c306292e1e0d98b868ef7126c1b784ea8c1f183c0e181c50f1d183e3bd81c90ed50bae195838b005a0e9c16582eb0c1e33e2175c32b071600b4059842105d6312c1eb4ce58a86) (q (ReplayFast.packedGroup 6 0x92c16049f182a21d743ac891d130a092c4f8825f178a09cc0df8b7f8bc6175c2c4821d169201e46c147158a5e14dc38a8a179b8615e238ac71502a20aa4474c53f13f2261471e855f190d1c562978dc90a6e14cc0a88bc5037e2df44f2891d130a31d41258beb01f20aa4554857904662e9a0a8c15107d632bc620812d07fa100423384490e52106c07480ef01e20f041bb801f046e097466384dd8a8a151c48243c1825a0db42b4856f193a36045c7436985c600820a8c4dd02a20ff4200841b01de2f6c0eb8d7902a2100426e83fd01e203a420d856f06d22dfc1cf853502a60a820ebc2670572154471a828e82a313741f281511be609f40eb841b1bd5075e0eb8d8484fb14dc14f8dd90541075e2ae853f055206142bb846b11d20e8c1e08b730b1a151c50b8163185e155471686870d0a1a442ef867f0bd21814138848904fa0b040ec80bb1b321c540eb4df38a6e14cc5e2856f16fa0a7c6ecc17f1bf602a4235415187de14dc29782b90e520a7c0bf815089bb13746ec83fd08362e246bccd850aba100407483fd083637fc5b98d790fcd2e261338d9b0572154414f8b890a71376626e8dc91bb237ae20180e91bd623a46f6c25f0a8e34ea6f5c9e3084e36126eccdc90a660f9426e853f083636142ae88e916e6151c2aa8c2f0d0e10c42ef867f04e212240df84b1099e27d422689c49b9314dc6cd82b91b870a7c11c8ba69b0b14fc4e389f71236157c2268c8897e714dc29982b91b0a0a7a50bc5471aee38b461748e9921e1f9c47d8a1711d12e9e29b8dfb053d2dce29f851f04be1f9c61749b5938e27dc4d489e3089a157c5f944dd89ba24661fe8401188a10c42b3c369170a0e7c1a9815313690da66fe8369178a2e9c1be44dd8a6614dc5e284ad16fa13745c2839f02a6372420144dd8a6e14cc5e28b7d00e606fc1f783ed06c22dcc00b856702960df41d983bf1c660e8401081530356100c6cc841b0ab61a1c3338d8f0a4e097c26e84f5123137061e784510d25369e18082d306ed369629f8e3d1392323c4d54c5188b631445a24d9f81d235d26b5c42b1bd935761e889909963106c20147eb87ca14a43f54c8f8c820d8c31283cd071d2fce2a284231bad2f2e12e8270942f157429f86970c72092c6ff8b6307ca14dc154843d140f047c15049f18a66124c2488dc30801273e0e18270936b12b46f584b4932b37cc138498b814a06145c74987839a12c24b5c1fb1c4125860748cc68fd7369420047e7921e113447d47d3836207323e3c5d50bfe0b0416382a9030e0a7c0af81fb00f20862162c24b0baa0b1410e853704da01e420083071b810b1612585d50bfe2cec10e81fb00f20a7c0af82a9030e0b123dec53f0b0219045c585d704ea086c03c8cb08acf099c6cd83bf0ace0b7c1be472984ce0ae415046af84ce0ae414f45bb8386376a2dcc5471bad0e4e31085fd058d0cce721814c85ab0f3c03d839082a32e1c701414b82a20fac222811f02960ccc2dd82d501da16e216ac5bb07d63104222839305a60b9408f8dd900ee0d8416a8bf30a42146c4b580e9172a106c2aa86870cb2186c250865b13950b5618182fb0e52008413682d50d5e261c4b0898b0392121470d46af84961aba16ac54f05a91abe0c784530a7e0b1c5e58d6b0bf916ee1f58c41088a0e4c17287e7191e1fba1c9c11f080203a41c98453028f390c22981468b73114c29f8a0f131e07242dd43938fce072466f87ee866705440a583eb088a04bc6ec8c4106c20e4c172830105a60bfc1838dd506ee0f7404e80a9012e09b42498257033e14e42a0854f0b720ccc4c789ad13e22844125818f061a2b22199ce410aaa1a1c346861b0c32196c4ca89b5139e0f4419945b98f8e1ecc3de87d30fd60f3c125830d16290e4e62083eb088a047c20083fd01d2106c1c98d69140e1abc4c789d3079e16e2503cdff0fdd0e4e1f583fd083610040748c41088a047c6ec807706da0e4c357898f0b720f1c1e883a1135a00ec6d346af88a637fa1c9c0e90d5e1fbc3d9824b140d052e1f5814b1416280c0e48c8f1aba337a0a5cc410fc614fc0a582e506020bfc4e38cd707ba26a403d83cd142e0e4a0a5c983049631043f183eb088a047c20080e91b3e271c22a807b1c86052a6cfc3eb07fa106c20080e90eae376403b836d1416281e50380210076367c1d04db5842609da5f9cd690a7e1604329868317e6272a6b4c45308a21f1a503c30109262dfa0a8c151140d18f631e8635049d281e5058361140e36d429f8d689c2f18d431e4a07889628020a8ca0702a2385c1728e490896157c169837b05f639047184e49991e27ea70bce1708020ff4074841b1c92112c6ba4e4993f6072466f4369880201dc054809706d20ecc1d0803b010a03bc0a9809d193a15ac5c74e178a5e0fb41be83bf1b3615e41548e170abe112c2168e318a7e2f1a712c5451bad385e4be89fb1226092c0e48bea9bfb0c0420080170a6a124c170823706fa036c05383b31c6204d20a8ca0702a20dec6fe82df05a637fe20083fd01d2106c6bacd750a3614946634b7f92ea12ca0a8c30102a20df416f82e108020ff425980e9083625d60df8d8682a30c041d983a106d2025c00b807702a210041fe80e90076106c70b808501de054c64e802082a30c041d983a10152025c12b83bf140e005c5b9807706c2) (ReplayFast.packedGroup 6 0x26fa6b0cc9d1abf00fc0ae4d5d87ce116c1274d3984961442699c3bd06ed343e0e1885299d7097c5b54ccb891a12c2656c195058d32760ac815d0186021a647c55f0aba27da63bc48d18ed32162928270978f092c2c34b7d990a155a5b9c0831add2d860088083060a23a255dc24918c1262e12482168dab02644c54623830a0a7a2b3c0d117490dee07e828482971b543698b60802f005c18082ff06f60b940a5862303ae2aec0a8856711a6228445788c311762ce464e4623917a22cc45388c91c6e232c44f83630a8a108c1e68623071d2c361e783d111312aee55d8429083a22ea55dc8a1130f107c44d48a39186107c45843c181de100200bc14b002e0fac6578c41025a119c23483fd08021164224872901f62cbc07780f108620f041bb801f092208dc12e827d055215dc38a898706a6133c45188d310ee22bc45d88d109ea0f3c07c8aba9147105c43384510aaa1a3c3288d5e90cf228c6de88688e2b22cc4658dbd10dd159e0a885291c46151c29d886910ca219c1e78d6a802f005c38a814b165e159c0a88b0d0e2a052c20b81510a52388a2b3c5290acd2cbe4af88cb084222ea586c8d3118622bc6bb88ba942f122427a84de8acf38dc46584dd1c4514a62af855d1181105e2a3854510d50b166f483a0802f2c342b3852919621c54586814b07ca14cc1f78df30a522f1425680ff142e100c0df835305520e6c1b08017058a2dcc20b8877199622ea20bcb2f0a8a155434386850c7618cc5a2841701f221b25b9cb731186116c45d4b73965e116c675888c965f33ac44542c58296232c26e888f0aaa1a241624b0d961a2cb621883fc961b14a4522c4310805259e12487fc92bf10b421388b291ef3604150817702b1229629d8bc68a5314cc29b83ed178a2df40a988e882a3114422588a48297052c0a8837b87d6310409684671b4e11220a8c37b02a2052c18082ff03ae14a2471c2a1054601d40c2452988620f7433788e312da0f3c597437b82a2052c18082ff05ca0dea21ec07300ea0a8a1bdc53f1c5a35944c1897912ce323c4af415182960c1c17f82f90602054461a853f0862075c1bd8d0f1b5a06142ae842d1c7a159434b86050bce18e4522852907fe0f9447b8a070879291621089dc91ef0aa45d3437b83ae10c461a837b07ba14fc5968b2f148a2c342b286050bce23dc395818516c2006c07f8b730a5303a4139852904be35c25b9cab503ae0ffc1f28d71174e0aa413d829f170e2bea47bc8f71bad2c36228844b1ab923de2a38545121623dc1b1890282a330d40a582f906020c1c17f82e51ba606140a881d70aba2c344cc84dd16e61554663868901d226d261ac08f013206846564b61830a0084094823683af1ca409481d69333109c217899883af1ca40eb812701f92c366d289f8936b092c3e3418584da09bc0104151936a282a0a5c15102960fac6578c41025a119c23483fd0802112407480ef01e20f041bb801f046e09740c2827c923311446af418588361ca40c28d391232263c4b6855d14b711445b549198aaa151c2a288e484fb2e3c15180951ac206840ad4185855218520a5c14b123234ca0a5c9190296116438a815107ca0fbc13e82a9030a11ac081809714b6238c29f898f12fe2d844b64a5b8a7e296c074861504be2c3252dc403083630d46c781a102be021c019819514b530d6292825f11f230d248cc14b0ade09f448c4b6b8a7e2daa30ac2730bbe18520a5cd85029634ce38a8151080203a41fe841b1a66363e29f82731b1e179c5c5851b0d22160471e8b4d11f134ce29f85250a52097c47c8d331ae1363e29f8273198e2e2c71e8d790b0136160a589189b070f445a44567880203c42b383fc94b7296c52e4b0d91f22fcc31086158bfa2e5a0a5ca170552052c29983e50e2a054429f8b0d1ae238f429f8d790b022e2c31085fd04be09cc13880e9037e100c2588431099e2e9c4c7861513192c3638a814b02a22c34471c42d11c52c3650b82a9085a2c326c0c15902ba030c0d048e38a7e38ac47185471aca30ba471ce2b11ce238c47288eb1aef0f3c64e4b0d8a662c340ca8d76942f14dc2978a16961b23e4586443d887a10ec4db4d798abe15745004d71922a2434480892308b62d826b2c55f0aba25f264ec36318a130d629f8c8697e7157c2ae891297131a4461a4b0d8a7e12cc0df89f18ab61a246c785250b0123e6228844b11f1052e1f685370a661c540a88bc5095a2df447481530296100a474cdbb073d052e5be8127023e06fc29f841b086236541a98ba507360e8412981a106c2052c5eb8b0d0aba0a7c15488e913e2097c13885e30bce19942b2844b19b227fa4f8c813049a23b2474c55b0d0e177c31d8ddb19d6239c21d88e48e2b099c15c85510e520a7c0938715040a2fcc0dc47158572099c14f80a9047211ac6cd415182a21c541f58caf188204b4233846907fa1004224872901f603a407780f106c20f046ea8377003e08dc12e872904e6178c2f286650b16106c505891d130a27942188cd9049603e45048aa90236133c64a805906b91c560a8871511d2100407480ef01e22f6c0eb89f108b214fc5c4825f04e6179c4fc8e3d1ac92e2648d890f11f62d841f3890491d31c5413e82a91be60544474471582a21c542008b8901d203c44f8840101d22e2429f89f9123a38f42af8d70974f)))) (q (q (ReplayFast.packedGroup 6 0x53c2ae814b002e0a4436b86d9112222fc27b87fe83ab053c2ae814b002e0fac0968c9b189e32bc394844904ba14c4233837901d2075413985e70d222dac228824f06da156447e424f8ab21baa0eac12d0e52326c0a7814b002e10b467c887108a222a20a7c017029627ac0ea8537002e052c467855d029e38ec12e8b6b01d20ffc20d853f0d2e18e44fe845b0876332408f818702b107560a580170aba053c71d89fd119e157429f86970c72262450389ea829f005c0a588cf0ebe1d841f5812d1936313c224825d0a62119c1bc836d01d2296c4e6414b829e097413381d502962324505891b039209c42f386911b41052e0a7825d0a6e09f420d83ff07fa03a41728665029e14dc13e841b07fe03c41fe824f03aa09b40a5842f05e6227a13ec27d049e121c0e4865c84fb053c0ea827d049e099c12e886f0a8e22f4243855d0a7a1554343867f07ce22ca13ec24f03aa053c133825d0a6e04b4627844908ce13741bc80e9198e053c133812d0a6e313c22486d5195e075412e8cf90e2a0aa413e424f83aa1a8446541d5829e09bc1368537049e075420d83ff07fa03c421687690ece008421582f313590756127814f04ce1b6c0ea84a50dba112c6f289128dbb053c36d81d504ba14f45c485e7039209c2252c26704ba14dc0968c4f08920ef41bc80e9198e15142a3890a83ab1b6c127814f0a6e07546bc8a01089612920eac24f03921d9c3b4814f04da14c429b8017025a313c224836d08ce0de44e980f108a2075451884a48db7093c0a788d304ce21d413785310a6e14f436d85291182112c64446db91a61b6c36e8875189e0db423488b9115a040c2288c8901f2286a332c1c91986322a329c41b16aa0ffa127c665049e121c2ae814f04ce097429b86530f8e112c29e8e1e8ca71994127814f04ce219c22588a3111a194c43648678cca093c0a78267120610b455f4665829e097429b812d189e1124233836106f203a443382730bc6199461581fb0ade0a8a433c14f04ce14dc0968c4f089211a4657824f04ba105c4af8b2f08a233e413e82a910cd33e629b812d189e09bc1338469020632bc298836d01421afc36186cb1b7e03e41258aa8965f093c3dec55d1c45093e12786a1829e09746894379880205741cc8378849f15740a782670a6214f437186df049e225c4618c4108b20db44578451165e35920a7c7bd029e1a840e48a0b03ae278c2a2891b084e34725aac0e916d5128e72384a28d431ef40e486a1090e053c0eb84dd16ad125e24b8cf88d43053c64d89f90f7a121c2ae89e507ce075c35047bd96aa257c3de4b55829e23243de814f116615145aa4c2f85ea10023dec8cb029f053c21687bc940f281c21d47bd985e1ef40a7844b0a7a38d26d3ce170875354e2438df8985f053c21681d70f7a053c55fc4170896157c617465d8cba128a3dec1d70f79240e4518e308f7b1ef40a78c9b0f8f240c0e487c7090e2d5a3e3c9031226372c6f147bd829e326c451888d10da38c4329cb4d0d1a1a442c486050c6f092c5a48475058d129629e81c90b02194c5c5827704e203a429384a50801053e0eb814e8b5f0b94201414f829e093c31b811f0b5d18de0e4844b0abe10cc29e85811c0a370a2d7c14f049e112c2af82a503f618dc0e485ae8c6f1ef449145af889636b2127c44b0a7a234c43b88bb1b4e116c1f38637049d08de0ca80f91539053e0a782370e5204b44618a0112fe214c24382470f8e194c6a94237846e04b44618d79140225fc429891513ba2afc24382470b5e1f1a11bc2a1046e0aa4461897f10a6245455f8e00829f075c0a78abf193704b411b4abf8392230a0a7c017039e326c0a7812d157e39060ca897e993703a415082a9046e230c4bf8c9b122908de15083eb188215d411b49038a8a151c48148718a76157464488711c4a241a4c4c9890aba0aa45b1824710b52f365e683d69c6314f47188e35839227c2718c529191221b254ac6070b2d197632e8a949c271a243e34de788b213cc2bc4b559c262d52697c5471a5d1a8629e891d0d42379a5aac55516aa32ca617c53d185d370e491890d1b8624526dfc257018a033c0ad436d825a0fac6df8449188a0db2715c2491c43016c0fc4e138392384a70ec841089a2132350c54d04be1a8270dc08302bd16be12f853d0b5e0f9470e47bd8392097c3de45af84be15342d74e17823e056264cc44b084232645a24e03879e31f26c0c24b19592e3e2fe8a96894b0b94252417782b236040528177171d37fe24384de9937097c30a4237993608da1b6c36d030937f662282f5030937ee3f5867e9be706546194deb8a7e18842fe8cac9a2707246898cb29bd316045c586531bb309c429384a29bab0f440ca824b17df2fbc28a4dd384962d245f482c09ba3157c2ae89fa8b5b177c2d64dc98912152c27a81db0979370e21d863f1b4d36fe11b82a507d606e26dec44b1b7d36ee1df8cef06f90b7609682dc871f0d8c1c7463d87ce116c31e843a9b5b14f46e84da78aba1a6264ac3d11a992fa62c486008bef32540698be889ef14ec31086730bfa092c5e48bcf18c214445b1854702ca0eac05e84f70bed36961268d4c9b1f039407f4d859c2e2d125c9c3611725320664085149aef092c124882a9ae309242884d6f879e35ae1248d4c994f092c6534d65832a33224dfc55f0aba) (q (ReplayFast.packedGroup 6 0x1b7a206c0a10842182a157c545198908de20d8cc501d2316a0d3c2371b5206a4050809f0122015c02a805300a2011c157847f0dda1ab468087170342120c381819501d20fec2b08a7b1546298c5628adb15b22ee40f880b7081a03d42098027059617740d381f488ff0abc05084211a7a151423f80a1013e024437281a10cb911fe34385df014206a404f809100ae01540288d0103421acc07483fb198a1bc43558195017e09cc13b8bd314c62b1456d8ad904c609660f982cb04b10abe05084211b52027c048805700aa014c02880470dbe1a9c35f8d3d0a8a3404342868f0d221b0c0d086c10ca218140ca86b30ac22f4c1618aa308fe298c5628adb07f6089405b82af081a03d41d38ad90b46069c0138c0a8d67014c52886b3151e042c54446b3820e044455144838142027c048805303421c5c5288195151e041c551423780ae014c55b8b3308122ca20cbc1970906065c3a084210141065e0cb87170d66154437680a1013e024402982368d67065c3a04237834208da305c05700a62c9c2088ab4832f065c36185410aa21b9412f89610c15065e2a88541014215543488605013e024402a805300a206545cb81a1058e29745608a9d03e21aca05fc6910c0a1a3c328819708fe02fc163437b85520dea32ec19515a515ee02986c3046e1afa288c4e706ed132e22886f48907153c050841f0e7606a438e852f0146024402b805108362e746a381a90e3a0b9417f8ce50e6d0f7e130829684b300942bd8c2083eb31ec02e40a18d6e096436981a90e4e1d641ef81f5099e1d3c0e380a10eae121c6598bfd0cbe151c2f386e9176e340437d40a184b213fc05043df8a9e09620fac7590da6096402b8055099633f424184950e9e1d5c0e381f50cb909663ac8753014213cc2a185570d1a1624389824d0a21028602a8057014236646cb84950eae1d3c3ac81f516262afc37441f583521c9c29980a30122015c028841b0e6a2e742a283df191a0b941ad40a18e26024405082590ea607d43ac85430aae1a443028a7083eb1d643a980910142096402a8713049a2bbc27a875700ae2ba40298aa503ea102439a41f58e261d4c2a185570d22181434685cf03521c9c04880a104b209345768055162a1d3c2478a7115d607d41a68d9294e3093402b805300a229c45368aab1a4a042c5644a7180a6014425d8aad14e2042c1634aed80ae015458c8b1709762bb258ac05700a2127c67284d31b4a0b941e3835c96271c4c12680910142096424f805504f22c4c3ab8b151a1a134c5764b1580ae015424a8d969627151c2438bfd0da52afe02b805500a6154c55f84cd0a6a0a3c154855b0d2218145dd8712957f13fc3ab84871a6a1972550c2ff199d2a660b48c24951714fc6d84a7b98662ee2537c6210b0217f45c58db5058d2996226858094c30f1c5a44a5b9902155a52cc0d1176528c65d18b8d1771286e61e8556941f03b46634a07846605e2501ca9914f2041c55a49fb807201924f4c4ed16b213324ebc07100ee0e7a4e6c0c1010d05460a88e368e43109c21787208ec306143b049b588a20db23b0c761004126660b985ea84d709ac2f54991804204a4471498988a21fda489c1fd042d24465458a5d1a12293a481c301074123de10682c091c3112c62848cd85f20fb420048c19182252422689389183112c228893687970f2c2288c7c89ef04ac27b48bf845e08cc27646d9891e12bc36c8045095922b60168c04914706b410448758036309a438c87114b204445504871820a041c53042df85be0dd2433c28b18020a1a3e3c3eb16591da65378b1306462c5204ec3f3025602743b3cd3308910276221844506ee04ac04e476181de04a447b475f8aa6199429c4751832a2f3a0f6c1ed14ca33fc56e4749885a26623a3c1c303e91c560e18bb68dd70a2c36ec0e50a711b6e44281fd11a51b6624784f117aa12ba332c2690db107b60f686648db309ac01046d7847a079236aca7b156e042c56941ed83e607b453346a183e22bfa33fcb4b004203bc1ff466595ce33fc534465384d60a1a2e4c26104be23722acc85903b6282227bc3f3088912961558bea86f30f441e78990857b256c07c88e084fb04b422441d787da0bd41fe41d5839223420bbc0f91569053e2e48c6e82970af409382a0802f005c0a5814f140a093c0a5814f002e07543a8874f03ae14dc5028267122e151c12e88c5198e03a4200827d138611340bb89f284fb14dc6fe417783ae005c0a5814f140a099c48b854704ba231466380e90ea204b40bb41d7829e005c0a581d70296053c00b89df140a1514462825f198e15540748689136a26020eac14b029e005c0ea824f1409075e0eb8916849f109c4ef41d58296005c0a78a030aba28144628e2513bd053e0a58017029e283c13e824f089607544fd427d883e27a2127c0170296053c4f480170296053c5078545119a07546e88dd683ab005c0a5814f141e23342528c9a829f053c0a5801703aa093c133825d0a6e09f445f8e3f1222112c62285470e921d1c4eb8185083e0bd4681427d8aba09f41b68379120d09f613e88b4849f075c127437984be194c2dc424f849e053c00b814b03aa0de4488844b0a8e097c4bd89d7083e092c6638b4d01d2384a1bcc14f002e052c29d855d0c421a1c1b68559120d0db629d8d6684fb107c438424f83aa) (ReplayFast.packedGroup 6 0x234c2a288c9083e155434886051b022252555c2ab15552abe2c48b48955b2ef469e41bd83be06f2555c2650d012a966418556954712345e24a9f83923452234c469088e110c0be852f0af12a7603d845516a2087254dc55110cd2a3e0968c9c823303e408c423b840206f20dac289051608ec0da4a8d95822a9c0858a6683d708ec0f54a8988a20f3c6304a7b838e29ea543c5890bc529ee29f8de894e3072432c85df1bb11d4e3a985330311298e20f8d3c94bf0d4c1ee436981e20fec1b446bf8896107435f474f87d60dc422f8400898b123c3a9872719b606b401e874e82ef13140bb4a5785b60c4a2c8c0c301110bbe2c882ee875f0ebc63f4a55808200f40ae45218b02148425045ad895a304c24888e8826b036c09a411981da04642d68cbe80cb007c101820904721dea01bc03700c9294e39e84b094a30f3c2874a4f8a7e2d8a0fbc55717a207da50dc52116ad28660c580ed14f5283e2a289d493b315142a189d88023007400880f2940f116c64c426b84ce09aa501ca03140e2a1c08a8a54940f043c0848a4e8daf1b5c27649cd892a123c26846ed99f60a2214bc2970dd9258612f8a0e842b0854438cbff04e1216e27a850e8f5f13cc023475981d233123abc1f3066d1d4e1b884f08e9f021404a80c7170608123a2c39b073e1d060638084850f14d429682868e770ea40b885a08e5702ec3954737817a306239ac36b18451cce013832d01711cc619380b8836b06d40f2472f8072190a395c2270b490c561a3831500220192383c3570e0d1a7e1d3831f0d3d1c9e24784b286770b4419d471d82ce324a105c4e704151c5e04b83128e2715c429c42a7970e0a9a1a0c34117e11c461348e2709311c2e26181a68e0f033403347038c620f5a380c31f18191bee24a84e709911bde0c081028deb033c5fd46f3874a0b341b346dd81c61b72378c165044a168205cc0b900b90cee19d83148dd7157437546ed95a229740878a9c8dd7157c2b0894a8dd3114c6a146e78dce06540c687708dcf20b40c587788dcb039c09946df8fea0724417447b832a350423d46d388a2380a365c5610aba1c02240c3cf09011b265a68b9105291b1e0768d748d870c044eb46c18d821cc4225872e8d8311342288744872714ec1c946bf88b61a4a35bc4531ac5128e24684a286530c041948bc48d67157422a86208d5b3384646865f0a3e35ea355c7af08a6113c4bc46a988a211543d2407580ea01dc60346a788a61882352c36b073519762a38cba8c2b1ff40e288c48c17072470a44a7894e197c2f38c8516dd18265d886088beb151c50d45e584c20a660fe82988b1b122427a8b7c8af72f0c3a344cb892a13fc27644a383521332241c1bf167511f6074847c88ff0a1c14581810dd603f223ecbb908362e8222fc4491a92110a0b9c1c902e511760e3817288271234207c3010959103618083fc88170f1450343bb8a9e13fc264437b88de066205bc049016e08840464015803e006400a800f0c450d262a2845b170100ce01989cc85c302bc02e42c382ca02f42d5420b8472082a15ac3b506310abe42d81c910050ab60e181c5119d0a5e685811702162ad213ac0d7024509660dc8202847b0ef4678423786c2110a11ac265052d060e0c1810083df00ac03e41e3819a307a0d4c1b3046a078a0d3c3bb05b20c6a0cbc38d0439064e1928c0e809b012c026828083130dc42244177847a07a20b9c1730a3a128a0b9cd1b0aad03d622d8c5c817f14fc69740a388a63322050c533088a11241708d32813f0ef41ba409196960ff202bc5611b7101560ff801680a705cc03980d1176901461d682cf061d011e24784ec80270f3c23e400380061b2c3a080a1085a156c34385df1a462ee437b8d0104461b9a001c01300060284029842102ed004e00180f9083609e40d480a1013e024402a805300a20684683857b153a295455380e907f6097c0ca818903262abc38b8027169e163415786870456177c15a82750bea07bc352400383520284051809f0122015402980510006116423581a1008e106c00986bf0d521b943768d07156206545a7854501d20fec54e8a5d158202fc5e98dc7159603d412c4013813e028c001846b08b2028404881a1008e0fac2188d0100261b0c38b86f10a8a158411b82fb136a1c2a009c09f00aa004c0ca80570dbe2d3c348860506f60b0a02bc195083636a404f80550026015c381856104c2065c20080e906f618520cbc2fb0e6611446644057969e1a44302837b172d011e0298051084221c41f580471a02015c36386df0d822e742b089b50d91015e21080570e2e1c0c395819517722e742f287330ca2114423d4057884206a45a782af0d1e194437886f3032a2e74265847a808f1b940ca8ad08007069c20680a10842116c0d48197013e024402980510342000c023846f032a1c1c38886e51a021bc438b8545055e08dc08881050692295a023c1a70122027c0d0804708222ac2023c091013e06840298a9c8007108422e81a900ae015402980510d7e1b0c68081950d82158423f804714322a7c5298413081e102c16182c705520ab40f880b7051e000c36f825d1a61011e0ca847f0d4e117422f81a900ae0144023841114be041c2098a8d05860b1c1fd82ad03e202dc56b85a5004e1a9223fc05700aa014c54d84111585104e2ff8689169e))) (q (ReplayFast.packedGroup 6 0x338222fc52f13d10ef65b4839a814f117c1bb80a718d60ef2245c6c111490fa622584530fb1093e4528bc9085a1372115cd690fc611544e341a58ac2157446f40eb81d606920eec42d049d06962f480f90d020a040d2822b03ba171c2bf848b07d214aa4c4c9890ff930062a78c008447088c6e780e9037e100429984b0980b03fc5df83ef07fd300628484c88f1f1e3c706479d88961f0a3c7c79d0f1e114c462479d8f3a0bec6008c69173e03a41118c0519ed30063ce841b1802088c07687de8f3b245c229879c980b114c22789f29803112c22987d90f1e1e7462d80e904452ff62a28547120d2fee17d83a097ef0cfc1714bf58ac2157441048738a8e21ca42ec54310b90f0629983c10e792fa63cb8dcf1c151e5e3cb845308aa23ea38ec71d1082114c3ba49f5884e25023cbc79708a21e6a3f1cd690fc51f8622a87e090bb15142a38908903f113422889f4901f2174407881f0d9220c25e8c1c3106d2f0e22f8b948d9307f43644bbd911e11444444bbb8a8a150c45b49a9808e301c28283748ddb00f4020815e8daf029436e44ad81de03c44d4449385f2124a11bc459046d07962568331036b14b429a8533036a036407e80a503020792249c48d060e1bb2143c1bb0dad079624981e5050d2ebe183873c96970bcc33f43bd987e0ef422fc3eb08bd2cd61f585388ddb21ec3af42a784ce1bb4153472588961c921c9c24b07250a3e1338729057233ec1474b13857234da145c0d905152ac63328538925b24cc228892c828305042fa47238e46308a0dcc1b904112ab62298bc88e4b107c3924a59832a36aa08cc18d08420462330c2e501d232c232bc6570cc237fa529c18b152d264e1268a188f77114c45247b78f6e115422989928f6f1eec22887b69483153c27f8578933326640ae47eb98e22a5a16ec37105b902fe17287eb017d285e13382b90dda1ca2338c1fd09ea285c3388d388693112c1a44a2b913e114444c4a238896269a50fcb170862135c59a49e98a6614dc58945f3818a0222001c0030be51c5e001871687e7000c1f949cd80062ac21b4c00306d126a60018a52892f000c24b475f80061d7a39ec0030e79024600180908c47000c31140538006014a205c0030815264600189908ec3000c3b0467f800619fa332c0030cc90616001818482f3000c0bc49a3800630a2471c00317ed02ae00180aa8043000c010487b80062d2a41cc18f152d1ece0c78bce8f4f062c163472588b62ab2391cb690999053e2428549029d168e53886728aeb12544f443d5849a20f21e4c003025a0b741b988e2857b0c1c676840083df00ec200408b8116335c01e872681a7000c52c80d31445010e0f78043175d09f60c7848084df09bc0794043800609f40f78caf07d621ec21883fd00860b4c0c282bd025a31041e48dc4857b000c0f78caf07d610c41fe804310f609f41698185162e15740ce8a2b0f4e0f541b88e19091e14e42a88bbf143e062c15e427d83de0fac43d827d089204c421888d2893b000c24e43d58f6626a21e4c00311c60a942ba81b883df2eec2af89a312ba15744d287250e46146c4d388390aae1a1c34686910ba616243028a41139a092c5a48a9705820f3c1e483d502ca063c11685a309da16640fd8b3b03de0862520c55f12ba092c1298a409777157c4d384f310712c665f48d389073146c2af895d154a093441c4b1796322c5a5dac1fb0f5d21ee2b0887b0ac224d42af85611262149428d8933085a331c5d9c0e9175f10c45ca49999332057a5afc55f16bd04de14d81368dbb1b7407e4ba381d234ea5d0c2ff0e4d2e662a38a5a972f13d469c4b93810e055a47bc2ab11ee0a525c8c54309ea2a925c6c4f31a7129962af8a649713107c5564b819a4214cc6294b7d84020a925b7c0431abd096629c829d04b12d8e2a18547101d2d5e27584f1047209625aaca3f18c10cc618083308c2b12445d482f9096512be24981ab095d182e30586148e2f01cc6b942d185a20cf438b4609871600b418f82cb0d3e18241764b5181b609ae220826a887f10fc1de82de84d709ac54cc29f0bd50b5e23782d689b7136c55f45f3969610022d9cb51161504960b48a99052617cc2d9812487e70fcc1f8802096a32c1c2048aa89667092c41a458d8a86163238ec4511c1d14461df85108d3b01ac34e42d7874a02f438e82d6965f024c05383e0965332dc2aa4b2580da08842d24b198e9210844d54b178e92268421589e494f729ec3f44b15837e2eda53dca7b0efd2c4e52b84cc95df10342998bc485fb353c17e84d495db157c2b0887e95d70f3c28a4ae98f76113c4d14adb8a76362a56cc4ff18452b5e2678d2c95a70bf439345038a06308a564c93908a61e8211ac2ab04692b1629a81b4958723143c7818f112108a6115822915c9260e3d9898303161f8a3d3c7a7032a1eea1bcc55f06f2290a37bc0e30ded02de1b188e0813b01b405b401b803602721d6c3ad1a3d2afe1c086f28e030e9c38040d381a62fd255bc175175d0eee24a83ba85c3008c170413982f604e24f8c53f13e10b5622982d4813b003404e449984d2126255ac53b0a7e230a558c0411731234e079804318cd232611c84e71861068e23281a30b8100260048b2491730bf41cd47b3831a06543d9443988f22e4c21c46e9831e1ba244ac895117112062288480912b) (q (ReplayFast.packedGroup 6 0xf3c1a4454b8a9624342a489208a97152c2a689ee8dcf316437344af83ce05dc257484585fe135241fc42d084e21123b9c44b08a220fa3b4c24915490fa621389e287970fa41e543bb91aa0eea193c769064e1dca215c3050965015e2158056920b319427848f98ac215744ab48eb98b62e541a684309043146c630408591d200ec3a080850736025c6ce4731804a1cc22cfc49d11d6008222bc07d08ae167a25ec51d1041121624284bc91ef0b941e38b8284ff09fc1cd48d596b2132a3a9c2350ea60a5235bc3cf0d6d22fe172874e8ea707ec08f87528f6b23543da81950fc91ed646a87b48d47115403d8d548bd7318c35184ea84af22fc12b418398ea060c61f4503892a140c5bd84f087e733341f98444810f266404380930bd523be09683f106e61122475c06510391f8e59c87e291ab06340c58984919b113c443c4531371208629e8b6c903f157c2b0894c903b0dbc278410b94fa2b540858ab8901f109c21689ae84f72acc58d827b15f11f0e3e188ee864f0cb41938b108e2f07fc38b47e787a20f34420442f885e10ac42c41b5891a06d23f1c997079e26aa3e6cb69192231520bbc1a902ee011a3e1c3cf11e91f063e08a668b1b07f42c6478f962e1d243c7432395f6043c553432186420c8a3e0caf5064e2be23decb69098631521a0c4ed09de01dc24e42db856a0b6c1a044c7898e295a3d1c095014a066a3d0cbdf03350b6e26382da8ee729ac18f8a6c801300243b98b1f14ed1e3e215842513c91df653e8b31064e2caa191c32316411dd64f2818d0fa91dce68c831f14e50c8e53c8323164d015e1e8805687831b0c18083c08dcf1b9c1944767903e26f422589c48e07114422684550fad1b9e18088cd11d200f40428097018e0df45c246c98d92115422687a28d9324dc22787a082130fac08482d308911aee227844d0f85125e63c84970ebd198e2a1854512e5183e0d3839a8beb1e6c227890e8b8f1c0c161457f91f21f9a290c3cf169113762ab84898d0e1a2432c8520887306fc32e43cb93e6113c3ef433588a21f5a185c3e70b8d09fe0d3835a8447157435341f788b610e2084c3eb0ece30fa017c02f03ee0424213890a821300bc217842703ee151c20d899f180a155c34385df0836225465f80e90212100c5018351157107de01781f7084e10b448241f7805e109c21681f704fe088c2a3855d08361d244a082ff002e2f2463382ef8f9a113c4ea427f805e10b4213896e83ef07dc01742238a8e155c34285e904ca0aac13f810d0be907de21684270a8e155c34385df0cb2106c4af89df197e03a426e402f805e07dc40888eb044622520fbc02f0a8e155434385df03ee0bbc01787c10ef90bbe17785470aaa1a4430286870bde177c0178895002e376c2dd88f710410bbe2a385550d0e177c017883303ef16ec44a402f805e07dc185855b0d2218141778247179e1e9c2bf430b83ee00bc3ca880510ca03b40e18d8683ef00bc0fb830b05de156c3488605179e0654437430b85de088e2ad86910c0a1a342e7822285df156c3488605152e06544064223848e2f3c0e181f90222361a0fbc80510ca156c34385df0e2a005c46a40bf837e2a8a02dc1bf01d20ca2017c0bf005e016c12985470aaa1a1c2ef819d03ee093456385bb0a5507de24f85470aaa1a1c1e582ff063a06743738ad115aa2b2c1ac834306a629745668acf004e0b2c1778730817f016c2a385550d22181434385df017e093416082c70556065400b85bb110102fe02d86bb005e016c00b8253017e10c41258b0a817f151c2aa86870aba14ec17f822314de133c244880e80b700bc2a385550d1a162433186190d0e177c2ae80bf1b921ef4307888f11262ef46ca8aa3110e06fc6d183d100b607dc279833503b20c2c6cc460f997e376c07481bf065238b462d8b950b730bfc21840bf8a8e155434385df0fea20b42dc8cbf1bb6114407481bf0652209a017c02f033a151c2ae80bf0b5e2b5426b878f179102fe2a385550d0e19642ae860f196500be01787730a8e354c364402f8ee600bc05f86bb802e2072017c5470aaa14ec35d88470ffe1f8c01747738a8e155434385df0cb2271a1e5c55d0a761b9c1e5876b0d4e1ff21e5c5df0aba376c65f81bf01d20ca466087730ef20f2c3ba4b9381e203bc39e4b4d86522f1407880ef0d861cf240ec7f314b21ff23a8c1db11251b262a385550d22181400b86c9103a1d444a7460f8c1e1eec3054a6f8bbe097c6fd4a1b8aba22924e3c9c7105e16ec44849c7996625860e286de90b713d4528438399b20e0c42d48df864629f23f1cb4d0fb31a342c48b968203040463a8bbf012605d45c9452b831614aa017c6870bbe1a146ed802f197d1f0631188948f3b1e743e0457f8afe1e522d7c5af031636dc4c047378a7e1aca1bdc51b14350d2620f8348832702f40c9417d817a0dea09bc17d026d1bde2ae88948037007400d46f185061bda360c3ed185d10e6225843886d30fdc1b446bf8a7e29ba290c53d0a411a062af86be80af114c02b41f5809207d2311c54712c102ee05d86f08bc3059c39b45c78a7e37ba0c9c3a703250dee0b3837a887b15842f040eb88a630b2026c43d0c4500be01785e904be01342ae80ea8b5f1ec40ca87de8aff06543cd452b832a1e3205fc55b0d0e177c32c855d090e02fc67044dd8b5e) (ReplayFast.packedGroup 6 0x5cc3fb457f82e615fc22a876a8aff1fd43f88cb5033a14ac5134265911a223c3c28c670836099228ec68f0852364226ec53b09ba147428d8ca886f7229428d837a89bf316c4a444bd8fbe1b1c46244b1884e188a256cadb0a36149469d44938e061e721f4c44b0d750e0e24d881c83cb0c040f2414f8a7a053a147c551051d05fe0bf8b5086f7155c5e4868d0ac216244a78a5112750da60e3865c866b199c26f42a7838a05da13ec1c3087909960c6824f8ab608ee3478651090106f621683e882ef0dec25e8bc882a3147c33985df139d028600d8ad702ee154c24680a102a206e40de823b0e42124c259423b80361234259801b15ae05dc246855301420544127826482a3099c15c82a708fd028656b8d4f00ea1c9c27f84930f7a1c4200dc01b12be094c535883e803708ec17f87270142005c0bb824f0ab60cdc34384b10bbe15440a8855b0d22181434685890d0e177c00b824f0036316c6338b3501d20d0c12e826904e60da444a888306c222943348bbd0c6e231a11dc749047508fe17c8307195e199411f423b89aa2714050801702ee15442ad824f0d0e08ec2ef830705f2199411f81518dd6054211fc01b0e7a2cd20a8c8a51182054438a87728143028420d874905fe319c42280a104fa08fc3d4822b0ece25cc38e427d8abe15744ed8c8e847f14ec2b28bc90c0a15142a186630fa227843d98848814321142ad80a104fa029c2dc823e8143156c4228177014209f613e84ac8143099c2a880a1166909f634685890d0e199c29d857f04fa0e0c17f88950456367c62d427d8d1e1944344833514ca27dc4be827d0fb515fe1c189bd033a0f741158983114a0f3451444ad937e14ec2ad88a5095a1a1a1c1c55d07062292050c0a119f60a12294c131021112b63f0879c891713ac21f8578866f14cc5c98400850b14cc56240a797862e5463382d3014d09962468493037206f2127ccaf0d96122a11fc9c718b506f613481bc8373154c5c3820716b606e405489e884771aa429984ad080106963298bdb050905de0bb823b047e005c0d2824f0afe229420d895f15b603a462b8b3e849f05dc11d823f002e0694132833705fe1f0c1278c6718b62174294841b0eb10cde1f58017034a2cfc596855b114a0424343811f0bde0cdc294c8d908a2237219bc33708a2179447f43378bca246a11dc23f02ee353c393823b05fe0b9429d83370ac214a42fd8b3f0ab517ee2b0853b0d0e177c3108bb90afe03a4475452990ca21a44378a3304961144630433791ba235c19b84290ab50cde46c833711b908ee3938075047617ea132c86910c621bc4358561136905de0bb823f0a5209942a380170dd61dcc5e44265847e14a40bb80170a8e2fd42ab8bc90d0e177c1328c5b01d232fc4c442658a8e005c2ab86870bde042417f811f04ca2ecc64f4265912a09943f9461984021d822fdc30705f219fc01083fb0252358211dc48f047505de52e81768a531c9c17f8d4f03e306a426a417792be05dc44a81f1114e35ac2fd8b0d15ae22aa0f8c177112a07c417f87c31ade1db20f8cd6f0a5105de2a385570e4e0bfc1ee8d4f02ee261c294868d0c321c9c172833703e22262294c9ef113d0cde34685890d0e186c4d7423f8d6608fc17f8727066e1f0c20d8c6717e61e5c42e8bc8866f0cdc11f86b314ba151c17f841b18ce1c9c705852917910cde11f82ff0f861c9c5b185570d0e1a3419b85890f361cdc17f87270ead1db62fd88c68e6f20243b6873710211e6e3fb889510b62002359c23f05fe1c9c3cd86b28f87133c66546b38a76156c34385df0f861acc4fa8781044622523e1c80d0eda088c408479b847e0bfc39385470aaa1a1c3ab85470aaa1a1c2ef89f51c16286c44a46b38bbe14ec4fa878d114e1acc44a47578bbe151c29d871d0fce32fc5e480e90abe157440343378ffa1de4420873710ad07c61e883371a9a07cc0f88ade885f1624575423f8eae290c11f853b085e10a402187b70f361f0c630479b88521edc0218cb4885f0f742178757148617cc11f88cd14ba23ec3cd88f503860f3403d8a8094bb151c65e48cd919a21bc5198b988eaf1d5c52e842e8eaf1d5c2174a43885e290c535c24903862b8252ec55b0d0e177c4fa4a4387ba14ec7058757119a28cc1248b5494670f34586889e9407290c45249f5838616ec3cb89f08eaf156c705868d0c320f744de88a513de157444a872705ca146c5868a5b0eae28ca4f7c8a7079a35aa403cc5b10a11f9e3fe86f713dd10be38e87e7085e010c65a880693df1a9c3b547e787ba1c7445289bd0fce290a4f1c8b102421e224e3c011014d2336453842911310cd63448a650d0e157435983350c411f864df88cd0c410e0e1c187e0930f271c2148986938f22cc211889e938b13546a749bd80861edc45241a982ee06a211dc26d047526e628d8d56908b353c4228726935f196c528899986c213cc62a4973849a2e4211dcd4f02ee08ea49bc4550ee11aa626a84b08a0b1aa456440878a0a266401e808692170924599472389fe011a32bc77f00f6210a1b5c4950e4502ae1b580aa8353123c2a784ff03521c8a283c657196507fe0ff80aa8a0b295464e42998a0e1414055426584ca0a623b9c7731c391bee21689f48353011c62a84cf03521bea46ac4cf0f7917ee6d085fb1b910bf617e87268a9b))))) (q (q (q (ReplayFast.packedGroup 6 0x16242fe824b16762a5c21e8913043a129416081fb030e0514508807912420aa43f68b8d0aa215e40af84ef02fe056a2c3c5f50b0e23422fac44f0bea1fb42ffc453141117d64c6824b060223443b28337178a06fc5bf8bb68b9b116c2258699199218fc0c38da68b0f161c21e45c78386262a2c3c1c310bd10ee210843a888314fc65243879086070c457409f8882027a157c2cd070e0ebc54a807c801f003c60b42ad855a0aba17bc30505ed15ee078887a828f230c3ee80ed028d0ef629d83bc89f70ae439486af162604a418282f70402005a182c3050e4e2d8217bc73d05ee26421dec5651bee2f22058c89b0162256a1c6c0ed031a28c210cc24903b615ec2dd41d9848e17d2058c0b1133e07644ce824b17222682058c837043207ec0588bd11a7219cc2ef85bb176e23c4357892e843302c45e88b3b0bb619ec69c40b1877a266c0ec899d0e3e1c6c02184f3008e07ec27d84f91342092c2a185571792161c52d86870d1a1a442e985890c0a086431b8a9701620e342e343bd893e287a0ecc1d909e6226c41b89a102a31da40a88d7086d709242fa41d99342226c0ec81731335076644d83bd008e07ec2ff855306d620dc0ec81c30492262c3a385cd0ba917fe44d88f10bfe1a1c2ef85bb106d17fe4d08da111e10ef641b895b049a26840178a1f091a153c4cf889b0bea24bc1338d9b0d5e14e45c383bd08bd17d60e1891317fe1c522f2c24b049220ba1d0c3a10dbe070c4484207802e081a2d3cdbb17d916462af8b528aff27fc48a81db10a515d600b88a28a9b107c6e644dd85ba137211dc4a904762d4a295ca210b22284a1c8c0790721148e0e28812865f14fc19744c389863242290c1bf08790fe65e280a0874b0e941c08678878b092412588288517004407986650515006e00d830109690c0e297830286b70fdc1fc835a877b0f142d343b195ea0ec457e4327877a0c9a15ac1a7056a2eac1cd44fd8abe116c6e044dd891e1c9c1b88904899b13cc65344b187d612c2264c5450a86278225ec3011a5512c670487d2895332846b84493975e0cda244c4a9066d0a1e0d58286887710ec32580f488ff13fc2ba428990ce19dc64b8289014a03f2234c0110d81119e0788b6f0801113e504845113a10b8e1b782e2860714cc29b847e83af075c33f830301e2100a162c3c705890f2638183c8882f04f421d43db88a6112c20f87ca8793124c1f488868743127c4b0437b80c62fe406683a081232d2c048436d9c660db40ff42f186de0bc41cd436d85ea0dbc1cd4363810635f216ac36f004104ae1f582dd06e231140c48c5302561274690857116ad0b0e1ed8ba4856713341a184c8856303c470d42ab8ef613b41008020815713b427580550155093e154817683ff0db44c84177825a0f240788b6f18b5050629e81c916a5031e0b983630a8e155c348860502ee00bc0a082ab018e07fc2278a53111907fe2a385570d22181434286330d1a162434384d906fe14f4310855f0a46223436886cf178e34e45a48a9705620acc1d580bd031e0b0c31886490cda0f5c23284fd049e22c2063c68d0b121a1c32c837115b2031c1728d290912114c46340c786e22e0c66d89d7078e031c28784f3170211a4277846703fd0aae1b185470aae1a44302868d0b1205dc017878505561e2c2af8e2f05a90aae1b88ad90ca62d2447b8ce482830d8c017817706f6151c2ab86870bde105c5768bc9089e21fc44682ab028208d220bc5470aae1a1c2f7841708a622043a9888e882f22fc26e437b86c6151c3c2878305562f1a1b1c17310ca092c3c0836310de158c0c782a7058d0d8e20b836286db080402643638f022ab443742d5996a1e02132c5f508a6112c3cc423b89e607ec2764237814205dc11b89c31c1a08ec4e5855d06da26c211dc0a1046e05dc11d85510f8a270c4b4818f1c1a26c420f8b890e4a33a422c89bb0552310c2bc84f309ce1abc1bd424f88462e6a11dc0a102ee08dc3e288a911fa12c44d84237814205dc706823705aa15142ab868d0b122f242af8363047609944f9423b814205dc706823704760b542a285570d1a16241b184ad01d22e5420d824f014205dc706823b095a03a45ca841b09790d8e29087de85ab02840bb8e0d046e1f3c15389df031e2f3c423423b847622d211bc7b112e226042a2841f06da15542af86870d1e25ec30d865112320fac11b82d484cb063c132423b918a2b0c1b1841f04750d8e45a8a631189093e0c7824e82ef05cc0bb88890f0e382c453818f152e0a9e29d85fd0bfe26e4310417782ee05cc705417782e605da132c41f049d05de26e82e50a7605dc44a855d17921a6445285450c4e106c6338789116222cc1b182d482ef15fc26e8177054e1544133866104ca14ac2a6855f17920714311454d917a092c2f2452b911622342a6888e84cb19841728433166a316c6338265092a03a420d852b177630dc5e982130299198629d87850f1a092c1e7882114b516e624a875e854f16e422e8e0b054d16e60b985b88bf713742568661114916e62dc853b0bf6158470585650c0a1dac41c87fc8ca71e4441c88c68c4715143fc45fb8f06092c44085e5831e0f3c5f745b98b7211743c2887908aa15845e48545111516e640a8561126e137445282e508361fd469f84ac8aff15fc2dc845d1c1516e6153857f8afe) (q (ReplayFast.packedGroup 6 0x2b745728c3109b20d9c30f859304920b82003c0cd15f22bf41d48309000e2bd40138a8300722b0406480cf14ce2b9c011804b15ee0e14068824119e9012e0648a670046033c573804b019a2be41d4830900de33d40f6820f089d01be0678ae7019a2be405d8051841e2b9201cc04b00d2013c0668af907520c2405680510bc218a403783d714ce0dfc1c2838b01962bdc5798ae700722bfc1a8820c80a3012c0668af907520c240378a6701962b9c112822115e22b9404e862d0c56184c30e810315ee0b3c1c28051075e0d942088abd08662a9c14d813882070254273821318622b7205dc37f071614441698af2813b0c240668af9015a0f5c1bf838515fe040c57b406f80b2061c160405d87f62bca025cb01049e03342868af8804f001c57a8afd019a2be40628ae70096009c01fc50d1601009e57b82cf01862b040628ae70182299c02780cd15f22bf418484f3004e00fc57940278752009c1d2838119ea18b431582d703e6183430e822105da141c55f403f95ee0b3c0618ac102ce031457380c114ce013c0668af907520c240568097012a00fc5728221164a19f430984b7061e142c57f8405180e2bec1a68a1e807f00fc57b80c31582031457380c114ce033457c809500ba01bc61881d109561b62037ca6703da1cc456e405d859e01bc02780cd15f20ea41848097012602542c78bb101762f8c1878af1096e10442858aa70ae6139436e404b81862b040b380c515ce013c0668af907520c24056804b0b1e16542c98bb10c622c9402e83d70a1a2b94164837f0a222c02025c0c31582059c0628ae7009e033457c83a9061202b402583d70a1a0dfc57f8b0102062b94592809d0c260172081c5110afa1304677409d81862b040628ae70182299c165811715e62bec01f834d0419017618480cd15f20314573850d16020ea405683d706fe339c0618ac102ce0304533809701260c3c3358411096e2a9c2be8ae5013a1914232843305be0dd429c801d0aa2040a025c0c30182013c0668af9075202b4314805d018a2b9c04b8225044e08845788b0115ca139c02583770ae633ba025c0c515ce088457282271602030453380cd15f20e644648af303da1cca003cafd000e04dc57b804b049f2b9c06780cb053d04de0668af90752024c192862d0c56164c306861d0b3204dc57380c5019e032c5418ac1070a29d412741378612033457c8225044e08845788b0115ca0b34541813715e60cec19c82d114cd04de62588ad086610dc09d813715790ce635082e0859b03045338aff16020c240668af906762bcc01383810e660b3455f82ed03e6141a192c309019a2be405683d7070a0e045418af3018a2b9c1138324800f033457c8afd000e2a0c06080c50186299c57383390a1a012c5808aff15ee0cec1d28af28673299c02480cd15f20ea4056862900bb1a741958a8c8097033457c850d16021c2c57f4007819a2be457e83a9061202b404b8069000e2a9c025816f0b4216ac314864907ae0dfc1c5838515e62bdc5b2843308c6101c19c8afa800f033457c8afd075202b404b8095011e001c56080c90dea299c573804900ba0cf634e832b99f62af2192cb0106762bfa02ec0230612033457c80ad0b1e18a402e83d70a1a1a841c58b0106762bca068ca67004601245738069019a2be41d48309015a02541c283d719ea083c31481ed15ca1a7439d8b7b157a0a6c578400780d2033457c8afd0752025406886070bc201240038a6701962b9c1928af7070a0d9c109820f09b22b746188ae4864b01245338b69068e2bfa068c309019a2be405680970c520f5c1c5838515e62bdc19c8b6915f60cf40684309819a2be404b831d06122bec195832515e62f0457a431f952211c457b430995fe0c2418e84c30612025c580831f06722bca18fc0cd15f20cb453380cb0a1a2b9a184c31d019a2be43e08af5063e27ec579420d85a614441848ae50956083456e447384262ddc56e4471827604fc55e80db1a89113e4648ae4851b0a345534333951a04445ee8a90853f024c533829f1581034608b8a66819b033453380d115820b06049829f8222093e5468247851a2a420fcc3fb152103ee5608a67151a044407d8a90828b070c34386910bbe05120eac913197217520bfc17f08ea11c458e417f9a9a11cc5f7417785ba005a0a2c277048e18142e881f902222f3a0a0c1410fda17fc0a2415b8d7e0cca0a2c85f02821fb44c682470f4e234429f85fd0bbe273c2928620828323440a28955002e05044ff812d02ee2834127815a828328240a089d1079e05144aa801702fe26341258177141a14f414f4141828a255400b817f131a092c0bb8a0d0a7a0b744ff88d103aa157c0a08a4f0aca07ec15485e713290a7e2af8c6082ef05144aa8017141205144aa898d091e092c0bf8177180e011c1b084f3089e27441e785130ce619ec2ef861b0c0a196c16082e5055212cc14f81bf17962342227c17f02ee011c279814512aa263416e838313fe23442af853f0ada329c02683c716e505fe504814512aa113c22582dd13fd05de0fd88d10a7e26340a28955049628240bf89d1079e2abc30086410582157c154817713fd05fe468853f131a05144aa824b091e0b745e289ff037e16420adc14512aa26340ea824b17d61ca4490414591a226342c38a0d03aa2edc2f185df0bae) (ReplayFast.packedGroup 6 0x145608115020e2bec553803515ea0d0c05d8c1b003a039425f8316806b0b2c176849f03a6306a015ca8315fe00040338359068e2bec1758af480230eac1d48b0108162bf2002c001000a299c0088aa7020a1a5454840278002190a008ccfb000a299c00080111522044c57d8c1518062bcc55e8a91027a2f6c57e8027063a0d541a28af9076202f4237809d0c8e2a0a013c00100cd00460028a670002017a002c00500b2061c0888a91151a036454d80fe800b01640c3811715f600e457e811115222a3405a85370a6214d40138a83004600d413c828304ce09a41fd8af3002200fc57a83b10dae0cac57e8167016a04fc5788afd009200ac1018ae50452001201fc0d901fa33ec04c8abd027e0abc57b82d9034e2da44e682b315ba082c1088ae480230fec579802300b20c7466a832d16d22be45f88cfb15ee004455e813b055d00d602c818702222a445df8a8c8057017457880690092000460686130b4a089412a8ae6804f01640c3811715f600e40888a91151a02d4024804f177e05ec55e806b03022bc4052803b00e22bf40b380d904f2099c134866501e60b2409d83f307f6080c57282290526001449f843715ee0b6457a83b119aa160a002c29300d611840924001811e024c002853100962b040008a830182299c013813b022203ec548803b0515009e0008035150500060138afd00962b040668af908de0ea418480ad00d201441eb862b0c5218bc2cc85c3007e05f403e80010056008c2f08add14ce2de41218ae6807f0234548804b158200fc049813b027e01ba028c0cd15f20e2c0288af2811b033457c802715fa012c560846f07520c240568029028602745798051179a01f2028c03f019a2be404b837f070a33c457b404b80962a440648a67000a041c05d8aa6809700140258051035e0732028c093012a025c4d18a83019e040a025c0cf15ce024c04a809713462a0c02080d0807f009c2198c3f007e04ec002809301ce04cc133804b1506030406180fa8097093c002803f0276039c0498133053a014201fc0cd15f2009c57e83a9000a0c2405680351506012c56080c9019e299c573809f01762a9c0468275007e2af2046c04900d216d42db8593011a090417040bb81c6306a04fc02715fa00140b5816f02e22af45538af1050631d2025c0351506033457c802715fa0ea40028309015a061c237804b15e21bc4553809d15e604145488a8d021a035457d409d87162f34456404b804e2bf40668af9030e0014049804b02fa0afc57380cb009f2a3407180fc8097009c57e8167019a2be423783a9034500d60668af9004e2bf41d48005015a030406280c314ce2b9c5608049006a1bc457882bf044a05f419e85c0806b030c0608a8c804f013c013804b1582001404980c11506027409f8143157a2a44372803504dd02760668af901962b9c2868b010aee032c5738027000a012c56085350a62024c57882bf0f561b740d28aa701f21e52013c02715e600140258ac101760c240668af9015a04ec04e8abd009e032c0608ae7150600b41c588ad174a16742e1850d160215dc57882bf044a1c240cc89590b8a11dc1d38afb068a2bd204ec04f01960304573803f1505009e025809d14ce032c0608ae71506027c57d802701aa00fc0ab40d5869e338a013c04b1582027453380c11506027c57d80d5069e032c002830901ae1bc40138aa681af2b9c5608be715e103560a181f8817705940b18af10de22a9a04fc04b1582001429a85310126043436e8aa6813b0164027c04b053d001e00383228097024c04a809713462a0c0648a67011e05e457380050a6a14c429b86dd154e041c5488b7101ba084c1078add15ca06bc4e68b75040623bc2ba403f800a14d42988537012a083c12c8ae4804f300c5338007820e07e2002c00514ce009c57d8093064604541234005819a2be40028af501962b9c2868b01062a2bfa002c0c1150601a40648ac101962b9c0138afb000e033457c80ad007e2bcc002837f070a2bdc169823d013e10cc55e813f02c2012c09180d501ae2f6c553404b874e013c23b85b70b6202342e08245033100160668af9074e032456080c11506009c57d80070612024c0c9862d0c56184c30e859914ea2a440258005061e1024146404b81822a0c0648ac114ea2a44056809300fa012c09d813f086601be09a8abc807f032456080c115060c240668af9071600b40c9862d0c1a3442013c03f1506009c0658ae708e62bfa013c03f1506009c57a80070612025c04a808f14ce01bc5608179013a2bfc081813701762bca09bc1bf011e025c04a8ac102f22b9c0668af900460c2416581370b36184c30687010d3e0bb42868549090a31b46374137804602b403e813b0339040e57380d184262b7205dc34d0956287a04ec007011e025c04a806f158205e4573837f007e2a0c0668af9000e0e1457b843f0a1a2c04673871280df061c01c404b815a024c53a807d075a0c7a01fc0070182030c01ccac10666299a013c007012e2bfc1a184c71811001e0668af9012e2bf4003846d15f6009c57a8aff0686130c18c845f097d009e57e802715ee024c04a8097019a2be42378ac113462a0c0678ae70426083c56e8ae5119200fa013c0cd15f211bc56080cf15ce024c04a809713462a0c0648a6707520b3c0668af9070a0c2404a8213041e))) (q (ReplayFast.packedGroup 6 0x15145a78cc70d0e1a3434786910a4e097413186590b12162c30284a1092e0644173838912a2002c0fa850f0a2a046c08e84f901ee1caa04ec881095a25042a285571a761a1c29386590bbe09dc0df809d1182028462d8c47129d0276194809c811b027c074809d0df625042a285570d0e174c344808d1035027e44080ed0f49026e0b9894e811b01f437f82ff066e137c1fc81bf0119023e047881a80fb026c4a9807d037e025e25e80a080fb254c499881b012e01f44a882490a86155434685cf1c4101f64a980970ab61a1c2ef888112a6025c2ad86870ba61a244a9809b091a0fe40df807d0aa6206c04b827104ba2cd44a4808d8a76299449c830104920b146a6407d92a6025c04d88dd0a8e155434385df011a01f44a84097812e24ca046c881011a206a04ec94f02e6220204dc881129e24cc0e48a710b9638ac40d4097884a250203ec48d00fa0fe2047c08d12a22374246843907f102364a988dd03b612dc017865d0002071c257894e80fb06fc6ed8880804f009c4fc8e41004e230c4fc841b00fa270424086d30c9a14946bc85df04e206fc0e48ba113f901f601389dd00fa02342ef85fd152e25fa046c8c31a1e0bec3a68bb704e2376c13b894d04ba2454074801702961abc36082c303420ac430c407d918627e471c81470fba047c07681191c8624540a6807d0e52207a03ec8c30d7e25fa033c1c710a5009e013855f0836023404d898500fa2a5c2fe85df0c42019c71e8097011e247417d856719e6005c35787170e51026e2af844b1992188422d85fd152e25da046c55f0119009e01388cb032a225a013c09b032a112c0c6855f083602743ba83e708b613f43e4802714f5027620d809d013e112c2af89770b0237d42e6409f802e06fc5d082ac813b112c2af8581171624ac38a88348137061c2af80970b022e2c033891d0132254c38a88588133154450b40979c7a0bec71c875d011e005c15889850496025c50281c901320db40ff833f07da126c171409985520ae45f5891c812f005c17d8035066e1c9c1a981cd035a0db4049c56d09d9023e71e82fb1c721d744a9808f1c7600d419b8353178a242c4c28e3310ea06fc0e681af0356129454d891c811f254c13089e507ce157c0e4814f0282153c0478a0b07760d0c23f408f839207f42438bb7036e178c21a84e0811b232c6de88ba80fb38e446589f9130a1f942af80ed02b501be35f814c80cf097c4e7885880c736146ae406181da1f92013c55f16be009c349405d85fe017202fc3eb088a316c7048db280bb133c609405999b60fac62d802503110146020802a809f14bc29b83ef0511012e24884b280930ab4571403f8a46247a01ccbbf1b1e100201ac40f06021b0c19b403395a60282018c4dd098900b62a283490a9a009e1e383611709009601d80db02a603ca011c1db0001003629f81c309522ed45a9400784a6073c003800d002205cc570801d849609243fa40118742092c00e800d000e05cc008401d800e094c00e8023063a001c006854514b62a941d58253161e134c1ac834d068612dc5348b05160e009416583110c2e16540e280b88047094c26b8b0e803b109c5854011838a1fe2006c2530bca003400884d309ae12dc01181cf158e0074534810f022a2aa45ec8a92803b0c741a88707068e0072011c00d0bca094c0898117021a2a4c534868b155100765708b0516122c1c01886090d3e0b2c5428611168600ca008c5e504a62c3a006c5e504a600342698b0e801b17940068253096e2c3c58584d7069a0d0c1a9831d160a2c1c584803105961a7c5a08610801b17940e7825315c1001e12981cf12160ab4570400590b22614505895303b2232a000c00515820044533801d000e2be40138005158200040038af9001a2cbc0cd400d800e2be40068a830022299c01180af000204ec01683e107ba02a41d183b507660ee41bf8af515ee01f416785970c0e0d9c26c820719a500b6003802715f100460038af903c6001456080110d362a42015c0f301be0ff2008c00715f20d2c69f400d800e2be40028ac1001a055400880830056299c031806118d100ae0038af9000a2b0400681551522041c55b8aa68023001c57c83dd000e2be40028ac1001a0554548801114ce045457d802786a62bfa008c00715f2018c1ab8afe801b001456080010336191c5338005158205d40068aa6800f001c323800515820004008819b02ea2a9c0038a67001b041c0064011800e0014560800102aa2a440088a67020e2a9c0ba81a08023191c003400d975a2a42003c027001a2a9c0088af3000e299a013c01115e60004397400d800a2b045ec8a91001a299c08a802b08622bea006c005158205d407e800d004d00ae0028ac117b22a440088af3022a2bec1a68afe803b2bec191811517b22a42008c00100220c74196806714cd00465418005158200ac00e801101362d9a008c005158208c4578801114ce01240598069000200b409d88ad0b2e181c12a8251043e08bc11985a10e762b94580816d02d22bf426d8aa7157a2bdc070826b18e900b60028ac100021e8200eca8315ce00b4306802b15ce2a0c00e802d8716187c109850d041e2b745808ae5035a232411c820515ee1364379401d95ce299c1c5802d000a2b042c982e1067207b400e8a911a222bd45ec8323068614342618b00803b) (q (ReplayFast.packedGroup 6 0x146c37b87af1549050e1de851b0a4a2d72034c0690b5104de09b8046827b2c8c46f8b2a827304340a041138ac214944a389e502261f540c78a970bfa177c4e7884a8227092c4f2801702260b744ee855f089637ac45d411393ca26dc1e78451022627ac45d81c90272157c4ee812d1626050c48641398a7a092c6304113822614fc45d4113802e27944db8451079e044c0a080c10abe277409e854f09fe1c8c56c812d11762434251814302722da2060c451079e329c320810509e6175c0df80c0822727944db8451079e005c45d813d0225050e12f824b17d625ac09f413d891e154415c8267162614e44ee80c30abe133209cc1bf15ad04ce03e83288223049455a8133026a269c4bf8007027a04e40a184cf008e05040dd828f0221050e17f8c12827b04f44bf413f90e22cea09ec4f3049627e458c8cac827335e44fc801701fa1f7209ac125026635dc09a808f0386038432e85d511e6085c0fd86ae826b001c6bb8135014206fc5d481390a36283c1de817f1c5904e605081bf0aae1a1c2e9821703f626a4357802e826b365409a81bf038600cc09f41359b2a19744ec8557026a1a1c41588e70ba61abc09bc1fb0b8d04d605a8557028a04fa099c125026a001c09b813d014200cc6bb8d95027e070c0998138827f21445c8884e827b04dc4a6897f0496343c0ea8ba1140104de0df8137129a25fc5db824b0bc607542eb85890166280209bc1bf026e249c09c80b50a8a24fa09cc92704961bac1de817f011904de0df8d7702672edc2f185890bae10f410e80790a2a0f1c0cb8133189a2592099cbb70bbe17f42f38691152e11d40994135824a269c50f895d1262092c09a81bf087a07544d280b502fe283a09ac125134e287c125811b14321ee2099ca0f0aad0496461809d024a298c4584125911a1fec0ca86910c0a2f3c446412387a204760ca8bee8237028418283c107f103f60c780fc822f134c6bf84d4822b1e7c10c877e8227243410c884a8223245410c885281b702742e480da821f05042bf80ad08b604364868023109504265db88db00462062051c18d144a028a082c3cf0e4e0b943418999195503f63538b8e81bf092411d406d915e01ec3c9406b8f46238a034c06b01fa04142fe86730d0e156c0868069058e027423b8b4880d301ac08286870aae0434084855b0836147c034806d01be0852086c24b01f9042603581050d0e155c2a2873902e61b32083c5510a7104163b180fc820712342a880a90a1207846008d97099e295a07fc55d0c4103f6362806900da03f434385d301fe086a07ec06b0aae151438640fb814e156a035c0fb0d6201ac229875a80d71c6407d86b100d601a40368c3b0bb216f40c5814881f71b843ad80fb0e96112c2af87190a7e1d5207dc06b00da1b8407d8705036e070c35e40fb81f62c4c37740fb8dc21c64034806d01f603f42f140ff83861ad207ec5d7187503ee2dd86bc81ef127c00340f58a1e379c23c40f395262aa40838a6881cf039c04e40c7833a2b543da80c70b5d01de03b82d481b709c404e40b18abe0c2a053c1bd0aba02c4053841b03ba03740df83bd12bd02c607988950162372c2af80da81e7257c2ae80db814e17ea058c78f0836319c17f81dd0836319c5ca80b10212036c17280e9037a338432f85e711a6257c0968bb90df502c620d8b9f0f1d029e20d80f301ea10a420f83db014e02c207ac0f3083603d41e482ef0a8a108c04e8ae918d203a42ab86870bbe09dc0df80dd03920f2a07ac0f308361e3c053cc6705ca0fac5ca8caf173e0bcc17f80a7045608dc2948e0d139a150464640f3883610b40798b9518ce03a404e82e50e9206f417f86ad03b903ce3c7842d0836109c4ea844d101e31a4074809d002e02340b9826103ba34ec6ca84c881cf2ee404640938496209a026c12907061274049804c80a30c04373805115dd039620b80f4814f0fac5ce80a6805700ac20140e3891e0fe2070cb8b0d12337413840df837e037657780a081af123c20740d58a8a1532068c52d05090336226838e819721742a540c98a021cd2062c41303c9030e297848a8183011c0fd8b3a817b0d84341408f904a20ec0ca883d0086023c0bf839281770f544b140b98a7e16040e18d88815b156448e409f9652023204ec8cb00630274463809f017202b43c6809d118e150c29d85570d0e1a242e980bb0062229c050807b037e259c10e4031860200c205dc8bd1c5e157c2c040b9813a231c2a18895111e1f642ab40ad813a231c04f809d118e150c056848f07f206fc44780b58aae1a1c34685d30b1202ce59d8bb51a7102b604e88c7112a005c2c6808c813f02b4462409d800e027426581fb091a0fe402e81bf130e223c59d8d8d0ba902762468895013e005c04681fd07f206fc4478b3b0baa1a2404e409f8a9e027c2468e2f015f12c41fc409f912a157404f409d813a155a056c60b1be102961f58c5b19b61d3c0a98188813f2f2404ec5451165026e6338e4518b5023e1258824811b206c047808d129d023e4a9800b8016023c440408d92a6002c46e83691101002e4a988811252023404e800b128215142ab86870bbe09dc0df809b00fb06d45e2400b811a2204005894f01421bec4ba400b811a220466f81cb038224e422e809d095a141446083eb01de03c403e831d0df21bf437f89410df6) (ReplayFast.packedGroup 6 0x2ca091c015024604a60038015111a05644154123800e029c34685890d0e174c05981bf0251019e0df811a802b230c09189fd00ce00544e0812313fa04441748149094e230a0a4c0151c79048e091881f002a270455a897f0292280406089f88293230c091894d12fe0764429412380ae005c4bf80151382044418e8ab513f20f741bc80c082270f6435240158222015c08989f907a225fc461874d0496048c4fe8301066e360c6e98bef096619cc1548187037e174c2ef8d590029048e2d185148227044c4fc894d118604443a6805706020cdc259897f037e360c5438bb682272534461826102220c744fe8a9f1a26050450084d7077503d61e6800a80d3037423e832880af03d40348113124e0444446853f00ae1eb2089c0f502261e2c458811107a210740b1411380d203d408980f502221ddc12681228227114c0c7811102ce0f440c784530a7e207c0b58c7c81eb25e4034808d0fae02744c9884c80d3044c034816501ea239c132890f122a0a9c3d940f582ca044c0a4800701ea051404e40f59b421a4430280f50f6622320a4c165022625fc46189f9031e05220b5c41d13b90596089806902ca22344bf80f511cd0596088816504ca243c48a818f02cf0f4421483e282cb04440b38165000d059e461809d1c5e151c2ab818f07a214720b2c14510a5044e034878b0f321f7407ac145000d01a603489f900d225fc08887dd156a230c0b380fd083a044a034c2b9052205940888551014e1a3c328868d0b1201a44bc842901e901a608880a70d221814346858904f201a20b2c111014e1a44302868d0b1209e43558069969234e454b8ba71b060eac1e9822d02ca0adc3a180688253020417e40458572099c35784fb05422f54022801681c7094c4858a84819f135420740ab87862f92047c0cf033d010e586809c8017023c50f80430156029c34386890bbe038c00587b70dce03a40948276801714ec00b816f0d860c040b58337026a2f1458a800a82df028458a892c82d71b0c1808337178a06fc5db809b1261038e0218a1f013a28ac22583010f8e2272021c0ab011e14ec021862101c503ee218840c81c71a1c07d408f943e02ac053868d0b121a1c2e980e3037e023c0afcd71176a262a0acc1c3012502ee1fc81bf016902ae45080bb0252258c29f80430156159421e8c8716a6179c49a82a903f62652055c0ab132e11444d540ab82d61efc4b1853f0e5a010c055893502de159430285db143e02ec6438a970552061c00a80e9065e04a60e1808e802b057c0ac8d0500f204a461d821d03f606fc00a82f682df05ac3df80ab126a26ac0bb8a22815705ac3df80ab011d05b626a8034820b14fc082416b8a7e258c02180fd135504162908104826714fc6ee8b8b026902ae4d5872d06d609f44d6844b08a2269c095899680e721cc05a813280ab2da4251405384da2df2022c083024e04a40968073008a0d8c376839f0ace014c14c8055057602ac29a8a9881eb0f4407a416990d6222c43e89e3046902c631985e904be02c407c8281097210620b3c11112fe1f741e8816384961ba20b0c0df10250186030809c8093073c024415b90ea2f84373415190c2008c491414f813a2edc046413382661fd20a6c87703b6200a0a5c48f07f206fc5dd80b482430634090843a826f22dc09b89e702e6050209bc141026e22da0a4cd170b7504de39f8137028a242405386870bbe006c0df8bb7128a02bc00b401b803612241fc414584be151c32e81bf01422e8c19441378fa204dc4d980a108aa06fc0a14137826e242432e805b1bd904de18087d10a7e029c34389e1044627b40578726826b157c60841338ea22192025c2f90095040e02087d2819310ac05040c3825a29545474081810212341fc808715420204246855304ce2cd41fc82b902061abc5eb8c31120603245208b2f08d5021e13380c3020630c43574081806212342a980a70d0e177c1fc81bf010209c413b825d01d22cd404381350dcd021e05386870bbe06fc5db8132810304d404386c3010104d6550848d07f2154c2818b6908fd02065508031014e1a1c2ef848d07f206fc2a9808706022ea42588875026a2d840108d5903be0c042a984b1175223a4040848d081e10042d38b8505b6389c1dc83e0810f00c405386870bbe12341fc81bf0aa6021c59a823f0269021e05386870bbe00c424683f9037e356443a8086826b14dc12e8cd1080104ce3648142818713fc24682670572030c63b40a78aae156c2a18545014e10b44f040a781ee156c0ee855b014e01743a440698bf201a2057c1bf01c219d42ea8093016601d4416409382a2038427985d5026d01d60578075028a154421483d1028e156c6b5824b0d1a1a3c2c48651012615842b18815057203d2049c3d10852051c1258d6b0f7622943b884510896024c0958d76815f1544099842907a2051c2ad8d6b04961a342c4850f1066157427a88a51062112c24680af1aed04ce09a81330141051e2148c94828b123c1fc81358aa206fc0a1844b09620442018c0070a760074018809d026a1a1c34685d30b1214541e886210dee051402181fb006606fc10b4135813a14ec2ad855714c6146c44582a718c211dc1634031800e00c400e855108a2112c0a3855b1a9a1a4423a83d10c0a2a5c09a8889096204ca0a3c41b085203742588134828b)))) (q (q (ReplayFast.packedGroup 6 0x1a40504037806e00bc00380091542217424780ba806f001c3fa8145100900b662d8014805704d400a402788860052012cc3f0029008e0c580ed00dd007e004808102d9003e4bb800f003d0066001816c801f006405386870bbe222c007870f0102006c0df8bb7124a1c3c040801b0d5e0a3c0578b86803300644b88009005e00cc41488e51542008c09b401f92e200660b9888a801f1eac00c87ab12de10b4007401988a625ba007c6c71115000e003802b0836007c0018d950196155434385ef0bbe0064012800f002a0bec017803b0e4e12bc1cd81bf06c2036c06a8169021204da00fc01f004e00ae00c82fb07fa31a4015853319d9009e00f8d950282000c065800f002a009400c802d0836009c3f2891d13ca33041f380b10bb9009e20d801f001e00540128019005a38e4001805708b6009c1b088b9078e0d4c0338479066206fc714864c804f018c503818d0f3d007e0018019006e00940078e39002a00b42af8027003d00b604e8793110a048445d402780c203b4099879e803f0cbc675803e80330bec00c84010a66007c5e28403006a0d4c001803906b236546a8800106c62f540df80cb083600940078015007a094c079890b078a01cc016809e803f0bec00c840107ca100c20d8025001e0054001801f01ee2ff42aa86870d0a1a3c31d85e90ca2009c0fb8971128629644834027811a26044ef8aab122d007e54582fb0032100c00780268033000c17d80490586010400c80f101de1274089801f0072095c0268051000e3654257831b121616cc09c4051804a03a40078015000603dc02c81dd00a101660248003008200640748d95003612bc0658557037e00043438d2700e5013601280490006010400c80e9001e005420d804d01ee01446ca801b095e06fc0008d8700e5014629d8bfd0aaa1a1c34485df026a039a026c00f009a2a2c013404d87ee012417d82c3008203c40018039001e365401a8727095e190c1a981ad036200045fd8047021e05542b886d48093010400f800305f600e4007802f11d2094c323890b02aa0a5c51d8048808303c407782fb001e000c02089d717f60e7c0eb835300ee16b45458049805e009a020c02501e203bc038802100ca075c2cf803d804a003c001802f004e14fc36d8a38804b009401e82fb13ae1004360853307de010400b81ff0ada0aaa020c2fb0586020c70d815d024e068201ec2fb004a275c00780ef01e200f40eb857b0042005c1b782f1093a2fda01ec0f105f6275c00f803d11d208040268052807b054c0298016804b00f40128bfb00060bec01d83fd005614cc0038c690082032201dc051005d009617d8003007a00bc4eb8585009200e4234819d12220fdc01d8025030a1d1415282a109d215ac29c405186a6304c063404985f60ff41f7853318d2275c01d87410b0a0aac27f827e807b03dc01e82fb001e38e400a855f000600dc6ca8727091e12bc0a081bf000204340a68115015a14fc08c8160807b03dc0078003006e01443da819d144a009a01bc8cf123e28144f581190fd1003e01e800f05f60162007cb9f006e0d4c007890309a5003e17d8c5b004a30fc01b800305f6316c5cf84d308360fac657800f066e2f142b48102801f00bc0a08459001e079c000814d015a05442ae8bad0146045201bc3eb05f6316c01b864700be0d740d3804880bf0fac17d8c5b072e01260128448806f000c0c18caf05f601244818067006a00dc02f806b02150126001802f0091000e001800680cf0bec57783530969000e6ca800305f603141a983fd009e2bba02bc8bb0faa0e344a3403d9b2a001a001c03d05f6000c62d807d000d00f600185510961000e02b803d00060bec00386c31b2a22e413f837d0152019c64b808506061002042c87507ee15444e640678d860bec6bf8329066e021202bc615000d00f63238903000d000e02b82fb07360dbc5fd89d70006100401d85b9007a0d0427680d901a100f61b782fb13ae019c27181068007015c17d839b06de2fec323853309da000c1fb80aa80072fec17d89d7016a00f400181ab060502d62998d7f000d015e02b82fb0802275c5fd80b50006001c01e832880af0bec1cd84e913ae2fec1b78647007603845ce85b900ae0d745eb811681c32fec01d82fb13ae21ec05ac1b3060502ae1ad80ab06bd019e29b81ef0cc9015e17d833f0c1d010e292855d112a263c3f58272806f2fec1cf83550729008e6a880228013019c01b80570012019c0df874917d20f7403381bf13e2010c50140578012019c003815b0602304c26a83011826235402b4009800e00bc05a806700160f740708c13148a338c04b800881c30f7400582f9095603840d680370db2011c3be83bf0625038618381cc816b001c0b68007005e06a401a409791aa1f32033c097000d015e0058431064100a605a8804802b001c09280e100ce04446bb8057002a029c34385df176e048c34685890a7604ec28a8147079a0f4c2ef85d3043a03fc13b802908ad048e00a802f014e1a4430286870ba625f44a58ba71676099c6394067802a019c02b40e1802a048c00380e1101605143fd40e1802a048c07088e71b421a1c2ef85bb1119038600a80070246015c08d81bf01c2151c05a40e180ae005408d81bf10da03842ea86750165048e0038015014e1a342c486870ba604a409180a1037e) (q (ReplayFast.packedGroup 6 0x1d415c826704b62d4a006c00704a601f40438ddf013e003401b806d14260052006c53f001a005402c400d8a7e01d400a800d0a4a09c402a8050807700fc026803b0492070c0298047013e0174006c2490a7e001c0068049095101762928271011a015621785e2808f014c026803b0386092429f805509fe001c02381fb00d204fc2928b5280ab01541e7808c80ab0204029804d007614fc55d405388a20232015c0a70055012627a8028802b01ec129807d142a2a72009c04f006e005422c8012808b1544558403d99460f7c074811f086e0e440ab40198072018c1b5803e802f03d428a400b8132005c00584cb0a9e2b6427f800700ba0152005c03d0a7e005c024855f0132001c0298019001601140608064801700f404c800700a6005c024853f026a2e2c2dd855f08961884339803118be2d240df8ba10015014e04f80410432010a024cc350152002405a805308ce02b43b0403d8132012404e809f002e01ac0578053007a15bc2b681eb0142112c1f3845b000e31541b081a716be292452684bb146900f600b8c35013a0264024806b015e014c04f82a305422d1c29b853508ce264401e8091165a17ac268800b017e023c59b409180d6012404e80030122018c08080f91572297c1e7827a807b30d400b8053054214dc2338991007a012a057c11f0c7a02a2055c061049a00e2053c07b00c9023e17982f507b901fe00483fe80430edc60e401f8896113402f4015813a00dc047818f0186013400f80fd00e6157c2ae8895002a02c405580af004e092c29980a709e213ac11c82010532034c010807f0739007e01b809d031e018c07585bd0c06007a047c09d023e03142af855d112a092c00a806300da0f3c0478a3f1a96285200ac0b10029031601b809d031e1a9c2fe801e818700dc03a8561194a15942fe85bf0ac20a4404e818f0022018c61c824b0d460a4c075400b87a2002a05fc30d001502ee20e800a802b111c00a40b588920052058c371002902be0978014815b0dcc00a40ab82620052054c12d0029029e1f88014814b0c9c00540a38a9e11fa042c41b1891004e0c78012803f2f3c0194011810a027403980a30022007a051c075089604ac00a401f810a007c05280a30029007e00f8a8a814b0274052800b07a21a0403540a5810a01342b08007091e35fc0df80df00650046042804d0ac212540528d95151600cc00880de814b021426581fb009a158404e800b07a2013c1258d8318c219cc54585d309062a8a051c0a50602001a042c0a3005213d404f809d009e02a4027824b010a01342b0800300160f440558295009206e40538c60815717c42eb8b3b017e001a054c029014613d404f8085009a02742258003002a002c05480ad1b05028e0428029009a158404e80ab0896028c00a40ad8ce635b402440ab8006002c1e88cab0a1e146419a8672814700a4026804f0ce2028c04f40a989b20fac24c8209010a013c12582531605029e1298a36811f094401b806d009e063c2f9808f0bee29fa03bc1c3008501d603a800300ee0fac07d80068147001c2a784b115450286620801480030004071406d800201b2002c0010009027e0008140813700041c340938002195a042c0010db5020e00087e28103000447c407d8002242a03bc0011c7101d60008e1080e70004371407180021d72037c001128d01ae00088ba80d30004495406780022612032c0011201018e00088ae80c300044b6405f8002272202cc0010efd015e00087c880a300043f2404f8002225a026c001110901260008876808b0004476404380022162020c001123900fe000893c8077000441140398002210a01bc0010f2500ce00088028063000441a402f80021f52015c0010f3d00a6000898f0002282c00080290fde063c44a802b01da010a015c00100521fbc44a853f01f900a6000898f0052000400b8957112a09f443040298002282c22889d300063754005401b89ee0052004c3eb00290006004801b000e21140df80010126001c004801b0052052c44940298012001c00d8845037e00046f086870d1a174c2c4815e803f123c00180ce8013001c040800900ba006e003802b003600a40df801f005e15442588015013a0fa40a1402b807e00ba014c03b046d006e0178029023602845518caf003500a62a88081009e381c3e94001800200dc00fc007005e01d40184001800e007c01b853b091e000401480088003001c01981bf091e007c01b853b00ba0a1c0008029814e099c2a88689166a00aa000c00716c600a4000814500e5007e0038041006e007c02280490016029c343868f0bbe194401c876f08a636bc40a4049808a010400f803700060bfc050855b037e1a1c3478d870136177c31d8651002a2edc3b780e510310116020801f006e106c214800b01ba000c0df871d0285007e0208037003e02840df883f0ab61a1c2ef8bb7102e11440a1401f8006007a020c041008a000c01f8008808b1fdc3f98561006e26d43fc404181ee1ffa01dc003097900de01b8007007600fe00183011a560dec0058081056a135409e403b807e027401d8237037e029c34385df01da09da01fc03b0ef100f652a8b3c807700dc05386870bbe03dc04e88550d7200ec022808d029e06fc034403b81ee215404e80a70d0e177c05081bf029e09dc0a180e901861dca01ccbb7037e) (ReplayFast.packedGroup 5 0x2d2403c83c71205001603a8007000200145a681bf176e178c2eb8589000e092c05989130051003e0008005001e157c130800716d6016c21e400f8abe01bc02680010a7e1a5c31086390ce6003c1b08b450119003e0038a61170900160088001800a0004009845100320054002801308a2000400b853f088217f4007842109f9003e6c0800e802f0054002801300d6116c2108918802b001400984510002002400b8361004e116400a864d1232106c03f80e90842328c03540158012005c1b0802708b20054002801308a200042208007009e0bfc1fe841b003a11ea00bc015000a004c2288001002e0066326865508821814027801d1959005e00483cf08a2158400b868305ca00b41fe80e908363124651804e802f002429f8a8b009e0bfc04283fc802b001400983cf000215841ee801500e6013c03580bb002e002400f836116d2006432684811232063c22c8037004a006c59682e50d06291c20882d3151628741838c750926011200cc3cf08a20064310401f800a0004009801500d6005c00480bb07ba0f3c2b0802708b2370400cc4311495005e05d83cf09fa02dc22d83e711c2145c014891906c2193c56c8635013e02fc20a4015800a004c00085610a7e2a2400082610a7e001400984510ac22dac07480150cde003c6e084fd08b20024016802705ca02f200ac0050002004c228856104c22dac074853f0d2e17b46ad8625079e0054016801708361b4c6e086b709fa061c15f803d005d005e0028001002611442b082611a7e2daa00ac0050002004c228856104c22dac074853f0d2e17b46ad8625079e0b9400a807f019a00a40828006802b14fc2b082e50d060d8420d83f50da6370415f845907be10dc0134013815600140098083023a0182009c00700c600140008013005200041488018802701845d080ab037e37cc5db400d91aa028a002c00d00020a44002400d813a019c003824b0026000400a801f00190056393848f0096092c03b807100021294020830700120112009c48f00e2017c0008291037e241421e84a5089a010400480ad057a0112006c27d0085000601d80010136018c01c800d0a4a15744e780290bc6175c2c4815f000d0036005800100c614fc02b806101fa017a000c00b04a601f403a800d147a28ec34c85bd000200cc018802300b100061298a3d00ea28ec2b285e70c82162400380170026000403681c31bb600aa009c5850112335c6ef80950f8607a40f6400d80fa01d40038253001a013c01b806d002a0274009818f0a550036006807d000e094c29f81c300620164049801501fa010a00ac55d142a022c014400d80fa00341298a2f145a))) (q (ReplayFast.packedGroup 2 0x61bf8000800b000400280070013002420680030861003e003800301ae025c180872700fa135412981f106f6028c27f80a51b362cbc0104005800200140078589000e0c0400881bf15461c9c04f8b970051003e300800b00ea157c320853f14a600da002c00f0896001404640118496001c2eb8589043a) (q (ReplayFast.packedGroup 1 0x40308009006a002c001800d02d90026002800100c2002400780050002018400386e701d200242af8075009e02e40184009800a001c000800900c1) (ReplayFast.packedGroup 0 0x140278009001601a4000802906d600c2000c005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21370 : (runProg 6 (evenMask 217) (s21370,get4 s21370 0) p21370).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h12 h22 h28 h30 h52 h56 h64 h76 h84 h86 h90 h106 h107 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u92 := (R (R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96) u124 124)
  have u54 := (R u62 (R u56 (R u22 Z2787 22) 56) 62)
  have good : Claims4 f s21370 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5083 u84 84) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1067,(R Z5833 u124 124),Z1067,Z1067⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3617⟩,⟨⟨Z288,(R (R Z5333 u90 90) u112 112),Z288,Z288⟩,⟨(R Z1365 u28 28),Z6954,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2480 u64 64),Z3837⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5462 u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u106 Z1755 106),(R (R Z7596 u28 28) u92 92),(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2863,Z4408⟩,⟨⟨(R u71 Z748 71),(R (R Z5632 u96 96) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1925,Z3321,(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5111 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1132 7),Z6305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u12 Z2249 12),Z3672⟩,⟨⟨(R u71 Z328 71),(R (R Z5361 u90 90) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7198,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R (R Z2581 u52 52) u54 54),Z3878⟩,⟨⟨Z609,(R Z5501 u124 124),Z609,Z609⟩,⟨Z1820,(R (R Z7744 u28 28) u92 92),Z1820,Z1820⟩,(R u57 Z2942 57),(R Z4480 u107 107)⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R (R Z5678 u107 107) u124 124),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,(R (R Z1976 u110 110) u118 118),Z3382,Z4968⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5141 u84 84) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1183 22),(R Z6527 u52 52),(R u22 Z1183 22),(R u22 Z1183 22)⟩,Z2336,Z3749⟩,⟨⟨(R u71 Z361 71),(R Z5393 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7413 u28 28) u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2644,(R Z4258 u90 90)⟩,⟨⟨Z656,(R (R Z5552 u107 107) u112 112),Z656,Z656⟩,Z1850,Z3018,(R (R Z4614 u107 107) u124 124)⟩,⟨⟨Z873,(R Z5730 u124 124),Z873,Z873⟩,(R u71 Z2021 71),Z3469,Z5004⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5188 u84 84) u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1242 57),Z6789,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2412,Z3784⟩,⟨⟨(R u65 Z424 65),(R Z5431 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1704 65),(R (R Z7512 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2744 u54 54),(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z5594 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1871,(R u62 (R u57 Z3131 57) 62),(R Z4688 u124 124)⟩,⟨⟨Z961,(R (R Z5797 u107 107) u112 112),Z961,Z961⟩,(R (R Z2081 u112 112) u120 120),Z3566,(R Z5037 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5091 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1074 u86 86),(R (R Z5845 u112 112) u124 124),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2198,Z3632⟩,⟨⟨(R Z297 u86 86),(R (R Z5341 u90 90) u96 96),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1390 u92 92),Z7050,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u57 Z2518 57),Z3860⟩,⟨⟨(R u12 Z550 12),(R Z5476 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1761,(R (R Z7692 u28 28) u92 92),Z1761,Z1761⟩,(R u127 Z2869 127),(R Z4425 u96 96)⟩,⟨⟨(R u12 Z765 12),(R (R Z5641 u96 96) u124 124),(R u12 Z765 12),(R u12 Z765 12)⟩,Z1935,Z3335,(R (R Z4943 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5118 u84 84) u96 96) u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1143 7),Z6331,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2259,Z3689⟩,⟨⟨(R u71 Z332 71),(R Z5367 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1553,(R (R Z7238 u28 28) u92 92),Z1553,Z1553⟩,Z2589,Z3915⟩,⟨⟨Z631,(R (R Z5514 u96 96) u112 112),Z631,Z631⟩,⟨Z1827,(R (R Z7751 u28 28) u92 92),Z1827,Z1827⟩,(R u57 Z2947 57),Z4498⟩,⟨⟨(R u1 Z827 1),(R Z5689 u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u7 Z1986 7),Z3388,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5160 u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u56 (R u22 Z1195 22) 56),Z6641,(R u56 (R u22 Z1195 22) 56),(R u56 (R u22 Z1195 22) 56)⟩,(R (R Z2346 u110 110) u125 125),Z3757⟩,⟨⟨(R u71 Z365 71),(R (R Z5399 u90 90) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1659,Z7437,Z1659,Z1659⟩,Z2661,(R Z4270 u90 90)⟩,⟨⟨(R Z676 u30 30),(R Z5559 u112 112),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1855,(R u57 Z3032 57),Z4628⟩,⟨⟨(R u22 Z882 22),(R (R Z5736 u112 112) u124 124),(R u22 Z882 22),(R u22 Z882 22)⟩,(R u56 Z2038 56),Z3505,(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5316 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1276 121),(R (R Z6829 u28 28) u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u127 Z2443 127),Z3805⟩,⟨⟨Z440,(R (R Z5436 u96 96) u112 112),Z440,Z440⟩,⟨Z1724,Z7581,Z1724,Z1724⟩,Z2764,(R Z4342 u112 112)⟩,⟨⟨(R u7 Z719 7),(R Z5602 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,Z1898,(R u128 (R u127 Z3243 127) 128),(R Z4716 u124 124)⟩,⟨⟨(R Z968 u84 84),(R Z5803 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u57 Z2097 57),Z3572,(R Z5045 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5098 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1082 22),(R Z5864 u124 124),(R u22 Z1082 22),(R u22 Z1082 22)⟩,Z2207,Z3644⟩,⟨⟨(R u71 Z319 71),(R (R Z5346 u90 90) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1447,(R (R Z7097 u28 28) u92 92),Z1447,Z1447⟩,(R u121 Z2541 121),Z3864⟩,⟨⟨(R u12 Z557 12),Z5482,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1788,Z7705,Z1788,Z1788⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z4438 u96 96)⟩,⟨⟨(R u12 Z775 12),Z5655,(R u12 Z775 12),(R u12 Z775 12)⟩,(R Z1948 u54 54),Z3352,(R Z4947 u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5122 u84 84) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1163 71),(R (R Z6363 u28 28) u92 92),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z3696⟩,⟨⟨(R u7 Z336 7),(R (R Z5382 u90 90) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1558,(R (R Z7250 u28 28) u92 92),Z1558,Z1558⟩,(R Z2610 u122 122),(R Z4115 u124 124)⟩,⟨⟨Z644,Z5524,Z644,Z644⟩,⟨Z1836,(R (R (R Z7761 u28 28) u52 52) u92 92),Z1836,Z1836⟩,(R u121 Z2957 121),(R Z4528 u112 112)⟩,⟨⟨(R u65 Z847 65),(R Z5719 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1995 7),Z3441,(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5168 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z6745,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,(R u62 Z2362 62),Z3762⟩,⟨⟨(R u71 Z369 71),(R (R Z5410 u90 90) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1689 65),(R (R Z7449 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z2713 u120 120) u124 124),(R Z4283 u90 90)⟩,⟨⟨Z680,(R Z5567 u112 112),Z680,Z680⟩,Z1860,(R u127 (R u121 Z3057 121) 127),(R Z4652 u112 112)⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5745 u124 124),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,(R u56 Z2047 56),Z3515,(R Z5024 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5321 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6838,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2465,Z3826⟩,⟨⟨(R u106 Z484 106),(R Z5445 u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1739,(R (R Z7588 u28 28) u92 92),Z1739,Z1739⟩,(R (R Z2770 u118 118) u125 125),(R Z4370 u96 96)⟩,⟨⟨(R u7 Z725 7),(R (R Z5619 u96 96) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1905,(R u127 Z3254 127),(R (R Z4908 u84 84) u96 96)⟩,⟨⟨Z976,(R (R Z5812 u107 107) u124 124),Z976,Z976⟩,(R u121 Z2126 121),Z3594,(R (R Z5073 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5106 u84 84) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u22 Z1100 22) u30 30) u54 54),Z6173,(R (R (R u22 Z1100 22) u30 30) u54 54),(R (R (R u22 Z1100 22) u30 30) u54 54)⟩,Z2213,Z3656⟩,⟨⟨(R u71 Z324 71),(R Z5352 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1472 u30 30),(R (R Z7133 u28 28) u92 92),(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R u121 Z2548 121),Z3874⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5489 u112 112),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1816 u107 107),(R Z7732 u52 52),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u57 Z2935 57),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z782,(R (R Z5673 u107 107) u112 112),Z782,Z782⟩,Z1957,Z3373,Z4958⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5130 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1171 71),(R (R Z6453 u28 28) u92 92),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2316,Z3733⟩,⟨⟨(R u7 Z341 7),(R (R Z5386 u90 90) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u127 Z1592 127),(R (R (R Z7255 u28 28) u52 52) u92 92),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2629,(R (R Z4164 u84 84) u112 112)⟩,⟨⟨Z651,(R Z5535 u112 112),Z651,Z651⟩,Z1846,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4599 u107 107)⟩,⟨⟨(R u65 Z854 65),(R Z5725 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2013 71),Z3452,Z4994⟩⟩,⟨⟨⟨Z141,(R (R (R Z5176 u84 84) u112 112) u124 124),Z141,Z141⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z6760,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,Z2401,Z3776⟩,⟨⟨(R u65 Z415 65),Z5420,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1698 65),Z7465,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2719,(R Z4291 u90 90)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5587 u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1864,(R (R Z3094 u28 28) u64 64),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z917,(R Z5791 u107 107),Z917,Z917⟩,Z2057,Z3533,Z5030⟩⟩,⟨⟨⟨Z247,(R (R Z5327 u90 90) u96 96),Z247,Z247⟩,⟨Z1341,(R (R Z6844 u28 28) u92 92),Z1341,Z1341⟩,(R Z2475 u64 64),Z3830⟩,⟨⟨(R u12 Z503 12),Z5456,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u106 Z1746 106),(R (R Z7592 u28 28) u92 92),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u56 Z2831 56),(R Z4393 u112 112)⟩,⟨⟨(R u71 Z740 71),(R (R Z5625 u96 96) u112 112),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1921,(R u127 (R Z3263 u125 125) 127),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5821 u112 112) u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u106 Z2171 106),Z3611,(R (R (R Z5079 u84 84) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1070 u86 86),(R Z5839 u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3618⟩,⟨⟨Z291,(R Z5336 u90 90),Z291,Z291⟩,⟨Z1379,(R (R Z6961 u28 28) u92 92),Z1379,Z1379⟩,Z2507,Z3854⟩,⟨⟨(R Z545 u107 107),(R Z5473 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u106 Z1756 106),(R (R Z7633 u28 28) u92 92),(R u106 Z1756 106),(R u106 Z1756 106)⟩,Z2864,(R Z4414 u124 124)⟩,⟨⟨(R u71 Z749 71),(R (R Z5634 u96 96) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1926,Z3326,(R Z4938 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5113 u84 84) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),Z6307,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2250,Z3674⟩,⟨⟨(R u71 Z329 71),(R (R Z5364 u90 90) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7199,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2582 u52 52) u54 54),Z3879⟩,⟨⟨Z621,(R Z5504 u124 124),Z621,Z621⟩,⟨Z1822,(R (R (R Z7746 u28 28) u52 52) u92 92),Z1822,Z1822⟩,(R u57 Z2943 57),Z4481⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5680 u112 112),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,Z1977,Z3384,Z4971⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5146 u84 84) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1184 22),(R (R Z6551 u28 28) u92 92),(R u22 Z1184 22),(R u22 Z1184 22)⟩,(R (R Z2342 u110 110) u125 125),Z3750⟩,⟨⟨(R u71 Z362 71),(R (R Z5395 u90 90) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7416,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2645,(R (R Z4262 u90 90) u96 96)⟩,⟨⟨Z663,(R Z5553 u107 107),Z663,Z663⟩,Z1852,(R u57 Z3020 57),(R Z4621 u112 112)⟩,⟨⟨(R u22 Z875 22),(R Z5732 u112 112),(R u22 Z875 22),(R u22 Z875 22)⟩,(R u71 Z2022 71),Z3472,(R Z5005 u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5313 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1245 57),Z6790,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2423,Z3789⟩,⟨⟨(R u65 Z427 65),(R Z5432 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1706,(R (R (R Z7529 u28 28) u52 52) u92 92),Z1706,Z1706⟩,Z2757,(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u7 Z710 7),(R (R Z5596 u96 96) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1879,(R u62 Z3182 62),(R Z4703 u124 124)⟩,⟨⟨(R Z964 u84 84),(R (R Z5798 u107 107) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R Z2082 u112 112) u120 120),Z3568,(R Z5038 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5094 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1075,(R (R Z5848 u112 112) u124 124),Z1075,Z1075⟩,Z2200,Z3633⟩,⟨⟨(R Z298 u86 86),(R (R (R Z5343 u90 90) u96 96) u107 107),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1391 u92 92),(R (R Z7072 u28 28) u92 92),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u57 Z2524 57),Z3861⟩,⟨⟨(R u12 Z551 12),(R Z5477 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1765,(R (R Z7693 u28 28) u92 92),Z1765,Z1765⟩,(R Z2874 u120 120),(R Z4426 u96 96)⟩,⟨⟨(R u12 Z770 12),(R Z5643 u96 96),(R u12 Z770 12),(R u12 Z770 12)⟩,Z1937,Z3337,(R Z4944 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5119 u84 84) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1146 7),Z6335,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u12 Z2260 12),Z3690⟩,⟨⟨(R u71 Z333 71),(R Z5368 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1554,Z7241,Z1554,Z1554⟩,Z2602,Z3919⟩,⟨⟨Z632,(R (R Z5519 u96 96) u124 124),Z632,Z632⟩,⟨Z1829,(R (R (R Z7752 u28 28) u52 52) u92 92),Z1829,Z1829⟩,(R u57 Z2948 57),(R Z4506 u124 124)⟩,⟨⟨(R u65 Z840 65),(R (R Z5691 u112 112) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1987 7),Z3390,(R (R Z4982 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5163 u84 84) u107 107) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u56 (R u22 Z1197 22) 56),Z6673,(R u56 (R u22 Z1197 22) 56),(R u56 (R u22 Z1197 22) 56)⟩,(R u62 Z2351 62),Z3758⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1663 1),(R (R Z7445 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2663,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R Z677 u30 30),Z5562,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1857,(R u57 Z3033 57),(R Z4643 u124 124)⟩,⟨⟨Z884,Z5739,Z884,Z884⟩,Z2041,Z3509,(R Z5021 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5318 u90 90) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1277 121),Z6831,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2449 u107 107) u112 112),Z3806⟩,⟨⟨(R u12 Z443 12),(R Z5439 u96 96),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R Z1734 u42 42),Z7584,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R Z2766 u118 118) u125 125),Z4346⟩,⟨⟨(R u7 Z720 7),(R Z5604 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1900,(R u128 (R u127 Z3244 127) 128),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z969,(R (R Z5805 u107 107) u124 124),Z969,Z969⟩,(R u121 (R u106 Z2115 106) 121),Z3579,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5100 u84 84) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1088 22),Z6057,(R u22 Z1088 22),(R u22 Z1088 22)⟩,Z2209,Z3645⟩,⟨⟨(R u71 Z320 71),(R (R Z5347 u90 90) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1461,(R (R Z7118 u28 28) u92 92),Z1461,Z1461⟩,(R u121 Z2542 121),Z3866⟩,⟨⟨(R u12 Z559 12),Z5484,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1813 u107 107),Z7707,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R u12 Z776 12),(R Z5656 u112 112),(R u12 Z776 12),(R u12 Z776 12)⟩,(R Z1950 u54 54),Z3353,(R (R Z4950 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5123 u84 84) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1165 71),Z6383,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2295,Z3716⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1559,(R (R Z7252 u28 28) u92 92),Z1559,Z1559⟩,(R (R Z2611 u118 118) u122 122),(R Z4130 u84 84)⟩,⟨⟨Z646,(R Z5525 u112 112),Z646,Z646⟩,⟨(R Z1839 u52 52),(R (R Z7763 u28 28) u92 92),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u121 Z2961 121),(R Z4546 u124 124)⟩,⟨⟨(R u65 Z849 65),(R Z5720 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2007 71),Z3443,(R Z4987 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5170 u84 84) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),Z6749,(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120)⟩,(R u62 Z2364 62),Z3763⟩,⟨⟨(R u71 Z370 71),(R (R Z5413 u90 90) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1692 65),(R (R Z7450 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4286 u90 90) u112 112)⟩,⟨⟨Z683,(R (R Z5570 u112 112) u124 124),Z683,Z683⟩,Z1861,(R u121 Z3059 121),(R Z4654 u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5748 u124 124),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u56 Z2049 56),Z3528,(R Z5025 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5322 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z6840 u28 28) u92 92),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2467,Z3827⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5446,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u106 Z1740 106),(R (R Z7589 u28 28) u92 92),(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2825,Z4374⟩,⟨⟨(R u71 Z733 71),(R (R Z5620 u96 96) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1914,(R u127 Z3255 127),(R Z4909 u84 84)⟩,⟨⟨Z982,(R Z5817 u112 112),Z982,Z982⟩,(R u121 Z2128 121),Z3608,(R (R Z5074 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5108 u84 84) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R Z6195 u28 28) u92 92),(R (R (R u22 Z1101 22) u30 30) u54 54),(R (R (R u22 Z1101 22) u30 30) u54 54)⟩,Z2242,Z3661⟩,⟨⟨(R u71 Z325 71),(R (R Z5354 u90 90) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1487,Z7189,Z1487,Z1487⟩,(R u121 Z2550 121),Z3875⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5490 u112 112),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1817 u107 107),(R (R Z7736 u28 28) u92 92),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2938 57),(R Z4477 u107 107)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5674 u107 107),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,(R (R Z1971 u110 110) u118 118),Z3375,(R Z4959 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5131 u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),(R (R Z6493 u28 28) u92 92),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2318,Z3735⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u127 Z1594 127),Z7286,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2632,(R Z4167 u84 84)⟩,⟨⟨Z652,Z5536,Z652,Z652⟩,Z1847,(R u62 (R u57 Z2966 57) 62),(R Z4602 u107 107)⟩,⟨⟨(R u65 Z856 65),Z5726,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2016 71),Z3454,(R Z4995 u112 112)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5181 u84 84) u124 124),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),Z6761,(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120)⟩,Z2402,Z3778⟩,⟨⟨(R u65 Z418 65),(R Z5422 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),Z7471,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2735,(R Z4298 u90 90)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5589 u96 96) u107 107),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1866,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4667 u112 112) u124 124)⟩,⟨⟨Z926,(R Z5792 u107 107),Z926,Z926⟩,Z2069,Z3534,Z5032⟩⟩,⟨⟨⟨(R u22 Z267 22),(R Z5328 u90 90),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1358,(R (R Z6845 u28 28) u92 92),Z1358,Z1358⟩,(R Z2477 u64 64),Z3832⟩,⟨⟨(R Z540 u76 76),(R Z5457 u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u106 Z1749 106),(R (R Z7593 u28 28) u92 92),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u56 Z2832 56),(R Z4394 u112 112)⟩,⟨⟨(R u71 Z742 71),(R Z5626 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1922,Z3317,(R Z4915 u84 84)⟩,⟨⟨Z1023,Z5824,Z1023,Z1023⟩,(R u106 Z2177 106),Z3613,(R (R Z5080 u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5089 u84 84) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1072 u86 86),(R (R Z5841 u112 112) u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2194,Z3619⟩,⟨⟨(R Z294 u86 86),(R (R Z5338 u90 90) u124 124),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1388 u92 92),(R (R Z6982 u28 28) u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u57 Z2509 57),Z3858⟩,⟨⟨(R u12 Z547 12),(R (R Z5474 u107 107) u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1757,(R (R Z7689 u28 28) u92 92),Z1757,Z1757⟩,(R u127 Z2865 127),(R Z4415 u124 124)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1928,Z3328,(R (R Z4939 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5115 u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1137 7),(R (R Z6309 u28 28) u92 92),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u12 Z2251 12),Z3675⟩,⟨⟨(R u71 Z330 71),(R Z5365 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7216,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2585 u54 54),Z3881⟩,⟨⟨Z623,(R (R Z5512 u96 96) u107 107),Z623,Z623⟩,⟨Z1823,(R (R Z7749 u28 28) u92 92),Z1823,Z1823⟩,(R u57 Z2944 57),Z4483⟩,⟨⟨(R u1 Z814 1),Z5683,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1981 7),Z3385,(R Z4972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u56 Z1191 56),(R (R Z6555 u28 28) u92 92),(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R (R Z2344 u110 110) u125 125),Z3754⟩,⟨⟨(R u71 Z363 71),(R (R Z5397 u90 90) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1630 u30 30) u64 64),Z7420,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2646,(R (R Z4263 u90 90) u96 96)⟩,⟨⟨Z667,(R Z5554 u107 107),Z667,Z667⟩,Z1853,(R u57 Z3021 57),(R Z4624 u112 112)⟩,⟨⟨(R u22 Z877 22),(R Z5733 u112 112),(R u22 Z877 22),(R u22 Z877 22)⟩,(R u71 Z2023 71),Z3498,Z5006⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z5314 u90 90) u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R (R Z6796 u28 28) u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2425 u63 63),Z3801⟩,⟨⟨(R u65 Z428 65),(R (R Z5434 u96 96) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1712,(R (R Z7568 u28 28) u92 92),Z1712,Z1712⟩,Z2758,(R Z4318 u96 96)⟩,⟨⟨(R u7 Z713 7),(R Z5600 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1893,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z4704 u124 124)⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5800 u107 107) u112 112) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2083,Z3569,(R (R Z5040 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5095 u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1077 22),(R Z5855 u124 124),(R u22 Z1077 22),(R u22 Z1077 22)⟩,Z2204,Z3635⟩,⟨⟨(R u7 Z317 7),(R (R Z5344 u90 90) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1392 u92 92),Z7075,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u121 Z2535 121),Z3862⟩,⟨⟨(R u12 Z553 12),(R (R Z5479 u107 107) u124 124),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1773,(R (R Z7694 u28 28) u92 92),Z1773,Z1773⟩,(R u56 Z2888 56),(R (R Z4435 u96 96) u107 107)⟩,⟨⟨(R u12 Z771 12),(R (R Z5645 u96 96) u124 124),(R u12 Z771 12),(R u12 Z771 12)⟩,Z1939,Z3339,(R (R Z4945 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5120 u84 84) u96 96) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),Z6357,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u12 Z2261 12),Z3691⟩,⟨⟨Z334,(R Z5369 u90 90),Z334,Z334⟩,⟨Z1555,Z7247,Z1555,Z1555⟩,(R (R Z2607 u118 118) u122 122),(R Z3967 u124 124)⟩,⟨⟨Z635,Z5521,Z635,Z635⟩,⟨Z1831,(R (R Z7755 u28 28) u92 92),Z1831,Z1831⟩,(R u121 Z2955 121),(R Z4508 u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5703 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1990 7),Z3433,(R Z4983 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5165 u84 84) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u56 Z1200 56),Z6705,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R u62 Z2356 62),Z3759⟩,⟨⟨(R u71 Z367 71),(R Z5404 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u1 Z1666 1),(R (R Z7446 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2665,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R Z678 u30 30),(R Z5564 u124 124),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1858,(R u57 Z3034 57),(R Z4644 u124 124)⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5741 u124 124),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,(R u56 Z2042 56),Z3510,(R (R Z5022 u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5319 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1279 121),Z6832,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2459,Z3823⟩,⟨⟨(R u12 Z452 12),(R (R Z5441 u96 96) u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1735,(R Z7586 u52 52),Z1735,Z1735⟩,(R (R Z2767 u118 118) u125 125),(R Z4362 u124 124)⟩,⟨⟨(R u7 Z722 7),(R (R Z5606 u96 96) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1902,(R u128 (R u127 Z3246 127) 128),(R Z4906 u84 84)⟩,⟨⟨Z971,(R Z5807 u107 107),Z971,Z971⟩,(R u121 (R u106 Z2117 106) 121),Z3589,(R Z5049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5102 u84 84) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u22 Z1097 22) u30 30),Z6059,(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,Z2210,Z3649⟩,⟨⟨(R u71 Z321 71),(R (R Z5348 u90 90) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1469 u30 30),(R (R Z7130 u28 28) u92 92),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R u121 Z2544 121),Z3868⟩,⟨⟨(R u12 Z561 12),(R Z5486 u124 124),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1814,Z7713,Z1814,Z1814⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z4451 u96 96)⟩,⟨⟨(R u12 Z777 12),Z5659,(R u12 Z777 12),(R u12 Z777 12)⟩,Z1951,Z3359,(R Z4953 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5125 u84 84) u96 96) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1167 71),Z6437,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2304,Z3719⟩,⟨⟨(R u7 Z339 7),(R (R Z5384 u90 90) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1577 u63 63),(R (R Z7253 u28 28) u92 92),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R Z2612 u118 118) u122 122),(R (R Z4139 u84 84) u96 96)⟩,⟨⟨Z647,(R Z5530 u124 124),Z647,Z647⟩,⟨(R Z1843 u52 52),(R (R (R Z7764 u28 28) u52 52) u92 92),(R Z1843 u52 52),(R Z1843 u52 52)⟩,(R u121 Z2962 121),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z5721 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2010 71),Z3445,(R (R Z4989 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5172 u84 84) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z6754 u28 28) u92 92),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,(R u62 Z2368 62),Z3764⟩,⟨⟨Z387,(R Z5418 u96 96),Z387,Z387⟩,⟨(R u65 Z1694 65),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨Z689,(R Z5579 u124 124),Z689,Z689⟩,Z1862,(R (R Z3092 u52 52) u64 64),(R Z4655 u112 112)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5789 u107 107) u112 112),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u56 Z2050 56),Z3530,(R (R Z5027 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5323 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1312 u28 28),(R (R Z6841 u28 28) u92 92),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2469,Z3828⟩,⟨⟨(R u12 Z497 12),(R Z5447 u112 112),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u106 Z1743 106),(R (R Z7590 u28 28) u92 92),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u56 Z2826 56),Z4378⟩,⟨⟨(R u71 Z736 71),(R (R Z5621 u96 96) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1919,(R u127 Z3256 127),(R Z4910 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5818 u112 112),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u106 Z2164 106),Z3609,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5109 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u22 Z1102 22) u30 30) u54 54),Z6213,(R (R (R u22 Z1102 22) u30 30) u54 54),(R (R (R u22 Z1102 22) u30 30) u54 54)⟩,Z2247,Z3663⟩,⟨⟨(R u71 Z326 71),(R Z5355 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1490,(R (R Z7192 u28 28) u92 92),Z1490,Z1490⟩,(R u121 Z2551 121),Z3876⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5492 u112 112) u124 124),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1818,(R (R Z7741 u28 28) u92 92),Z1818,Z1818⟩,(R u57 Z2939 57),(R Z4478 u107 107)⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5675 u107 107),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,(R (R Z1974 u110 110) u118 118),Z3376,Z4960⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5136 u84 84) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1174 71),(R (R Z6495 u28 28) u92 92),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2320,Z3737⟩,⟨⟨(R u7 Z343 7),(R (R Z5390 u90 90) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u127 Z1595 127),(R (R Z7322 u28 28) u92 92),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2635 u52 52),(R (R Z4183 u84 84) u124 124)⟩,⟨⟨Z653,(R Z5540 u124 124),Z653,Z653⟩,Z1848,(R u62 (R u57 Z2970 57) 62),(R Z4603 u107 107)⟩,⟨⟨Z859,Z5727,Z859,Z859⟩,(R u71 Z2018 71),Z3456,Z4998⟩⟩,⟨⟨⟨Z164,(R Z5183 u84 84),Z164,Z164⟩,⟨Z1235,(R (R Z6783 u28 28) u92 92),Z1235,Z1235⟩,Z2406,Z3780⟩,⟨⟨(R u65 Z421 65),(R Z5424 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1701 65),(R (R Z7491 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2740 u54 54),(R Z4300 u90 90)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5590 u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1867,(R u62 (R u57 Z3129 57) 62),(R (R Z4668 u112 112) u124 124)⟩,⟨⟨Z940,(R (R Z5794 u107 107) u124 124),Z940,Z940⟩,(R (R Z2077 u112 112) u120 120),Z3563,(R Z5034 u124 124)⟩⟩,⟨⟨⟨Z269,(R (R Z5331 u90 90) u107 107),Z269,Z269⟩,⟨(R Z1363 u28 28),(R (R (R Z6846 u28 28) u52 52) u92 92),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R Z2478 u64 64),Z3833⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5458,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1750,(R (R Z7594 u28 28) u92 92),Z1750,Z1750⟩,(R Z2851 u63 63),(R Z4395 u112 112)⟩,⟨⟨(R u71 Z745 71),(R Z5628 u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1923,Z3318,(R Z4917 u84 84)⟩,⟨⟨(R u22 Z1032 22),(R Z5826 u124 124),(R u22 Z1032 22),(R u22 Z1032 22)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3615,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5090 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1073 u86 86),(R Z5843 u112 112),(R Z1073 u86 86),(R Z1073 u86 86)⟩,Z2196,Z3620⟩,⟨⟨(R Z296 u86 86),(R (R Z5340 u90 90) u96 96),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R Z1389 u92 92),(R (R Z7043 u28 28) u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u57 Z2512 57),Z3859⟩,⟨⟨(R u12 Z548 12),(R Z5475 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u106 Z1758 106),(R (R Z7690 u28 28) u92 92),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R u127 Z2866 127),(R Z4422 u96 96)⟩,⟨⟨Z758,(R Z5639 u96 96),Z758,Z758⟩,Z1931,Z3333,(R Z4941 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5116 u84 84) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1139 7),(R (R Z6311 u28 28) u92 92),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u12 Z2252 12),Z3677⟩,⟨⟨(R u71 Z331 71),(R (R Z5366 u90 90) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1499 u125 125),(R (R Z7217 u28 28) u92 92),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R (R Z2586 u52 52) u54 54),(R Z3911 u90 90)⟩,⟨⟨Z628,(R Z5513 u96 96),Z628,Z628⟩,⟨Z1825,(R (R Z7750 u28 28) u92 92),Z1825,Z1825⟩,(R u57 Z2946 57),(R Z4486 u112 112)⟩,⟨⟨(R u1 Z825 1),(R Z5685 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u7 Z1984 7),Z3386,(R Z4979 u96 96)⟩⟩,⟨⟨⟨Z88,(R (R Z5159 u84 84) u107 107),Z88,Z88⟩,⟨(R u22 Z1193 22),Z6633,(R u22 Z1193 22),(R u22 Z1193 22)⟩,(R (R Z2345 u110 110) u125 125),Z3756⟩,⟨⟨(R u71 Z364 71),(R (R Z5398 u90 90) u112 112),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7434 u28 28) u92 92),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2647,(R Z4266 u90 90)⟩,⟨⟨(R Z675 u30 30),(R (R Z5557 u107 107) u124 124),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1854,(R u57 Z3022 57),Z4626⟩,⟨⟨Z879,(R Z5734 u112 112),Z879,Z879⟩,Z2030,Z3500,Z5008⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5315 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u121 Z1274 121),(R (R Z6808 u28 28) u92 92),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u127 Z2441 127),Z3803⟩,⟨⟨(R u65 Z430 65),(R Z5435 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1718,(R (R Z7578 u28 28) u92 92),Z1718,Z1718⟩,Z2761,(R Z4334 u107 107)⟩,⟨⟨(R u7 Z714 7),(R (R Z5601 u96 96) u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1894,(R u128 (R u127 Z3242 127) 128),(R Z4714 u124 124)⟩,⟨⟨(R Z967 u84 84),(R Z5802 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,(R u57 Z2095 57),Z3570,Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5097 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1079 22),(R Z5858 u124 124),(R u22 Z1079 22),(R u22 Z1079 22)⟩,Z2206,Z3642⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5345 u90 90) u96 96) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,Z7079,Z1393,Z1393⟩,(R u121 Z2538 121),Z3863⟩,⟨⟨(R u12 Z555 12),(R Z5481 u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1787,(R (R (R Z7695 u28 28) u52 52) u92 92),Z1787,Z1787⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z4436 u96 96) u107 107)⟩,⟨⟨Z774,(R (R Z5648 u96 96) u124 124),Z774,Z774⟩,(R Z1945 u54 54),Z3351,(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5121 u84 84) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1158 71),Z6359,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u12 Z2262 12),Z3692⟩,⟨⟨(R u7 Z335 7),(R (R Z5371 u90 90) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1556,(R (R Z7249 u28 28) u92 92),Z1556,Z1556⟩,(R (R Z2608 u118 118) u122 122),Z4106⟩,⟨⟨Z641,(R Z5523 u107 107),Z641,Z641⟩,⟨Z1833,(R (R Z7759 u28 28) u92 92),Z1833,Z1833⟩,(R u121 Z2956 121),Z4524⟩,⟨⟨(R u65 Z845 65),(R (R Z5718 u107 107) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1992 7),Z3437,(R (R Z4984 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5167 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u56 Z1202 56),(R (R Z6738 u28 28) u92 92),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R u62 Z2358 62),Z3760⟩,⟨⟨(R u71 Z368 71),(R (R Z5406 u90 90) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u1 Z1672 1),(R (R Z7448 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2695,(R Z4281 u90 90)⟩,⟨⟨Z679,(R Z5566 u112 112),Z679,Z679⟩,Z1859,(R u127 (R u121 Z3055 121) 127),(R Z4650 u112 112)⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z5743,(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,(R u56 Z2044 56),Z3512,(R Z5023 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5320 u90 90) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1280 121),Z6834,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2463,Z3825⟩,⟨⟨(R u106 Z473 106),Z5443,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1736 u42 42),Z7587,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R (R Z2769 u118 118) u125 125),(R Z4363 u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5618 u96 96) u107 107) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1903,(R u128 (R u127 Z3247 127) 128),(R Z4907 u84 84)⟩,⟨⟨Z973,(R (R Z5809 u107 107) u124 124),Z973,Z973⟩,(R u121 (R u106 Z2119 106) 121),Z3591,(R Z5052 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5104 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u22 Z1098 22) u30 30) u54 54),Z6083,(R (R (R u22 Z1098 22) u30 30) u54 54),(R (R (R u22 Z1098 22) u30 30) u54 54)⟩,Z2212,Z3651⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1470 u30 30),(R (R Z7132 u28 28) u92 92),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u121 Z2547 121),Z3873⟩,⟨⟨(R u12 Z564 12),(R Z5488 u112 112),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1815 u107 107),(R Z7716 u52 52),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u57 Z2933 57),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨Z778,(R Z5661 u124 124),Z778,Z778⟩,Z1954,Z3372,Z4955⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5129 u84 84) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1169 71),Z6449,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2310,Z3722⟩,⟨⟨(R u7 Z340 7),(R (R Z5385 u90 90) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1579 u63 63),(R (R Z7254 u28 28) u92 92),(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2613,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z649,Z5534,Z649,Z649⟩,⟨(R Z1844 u52 52),(R Z7825 u52 52),(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u121 Z2963 121),(R Z4598 u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R Z5723 u107 107) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2012 71),Z3446,Z4991⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5174 u84 84) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),Z6759,(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,(R Z2370 u42 42),Z3775⟩,⟨⟨(R u1 Z398 1),Z5419,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),Z7461,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),(R Z4289 u90 90)⟩,⟨⟨(R Z700 u110 110),(R Z5582 u124 124),(R Z700 u110 110),(R Z700 u110 110)⟩,Z1863,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4658 u112 112)⟩,⟨⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R Z5790 u107 107),(R (R (R Z916 u84 84) u86 86) u90 90),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,Z2052,Z3531,(R Z5029 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5325 u90 90) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z6843 u28 28) u92 92),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2472,Z3829⟩,⟨⟨(R u12 Z500 12),(R Z5455 u107 107),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1744,(R (R Z7591 u28 28) u92 92),Z1744,Z1744⟩,(R u56 Z2829 56),(R Z4386 u107 107)⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5623 u96 96) u107 107) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1920,(R u127 Z3257 127),(R Z4913 u84 84)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5819 u112 112),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R u106 Z2166 106),Z3610,(R (R Z5077 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5110 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1129,Z6219,Z1129,Z1129⟩,Z2248,Z3665⟩,⟨⟨(R u71 Z327 71),(R (R Z5356 u90 90) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7195,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2560,Z3877⟩,⟨⟨Z599,(R Z5497 u124 124),Z599,Z599⟩,⟨Z1819,(R (R Z7743 u28 28) u92 92),Z1819,Z1819⟩,(R u57 Z2941 57),(R Z4479 u107 107)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5676 u107 107),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R (R Z1975 u110 110) u118 118),Z3380,(R Z4964 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5140 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1182,Z6515,Z1182,Z1182⟩,Z2332,Z3739⟩,⟨⟨(R u7 Z344 7),(R Z5391 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1614,(R (R Z7401 u28 28) u92 92),Z1614,Z1614⟩,Z2642,(R Z4254 u90 90)⟩,⟨⟨Z654,(R Z5551 u107 107),Z654,Z654⟩,Z1849,(R u62 (R u57 Z2972 57) 62),(R Z4604 u107 107)⟩,⟨⟨Z864,Z5728,Z864,Z864⟩,(R u71 Z2019 71),Z3458,(R Z5000 u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5185 u84 84) u124 124),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u57 Z1239 57),Z6786,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2408,Z3783⟩,⟨⟨(R u65 Z422 65),Z5427,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1703 65),Z7496,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2741 u54 54),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5591 u96 96) u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1870,(R u62 (R u57 Z3130 57) 62),(R Z4686 u124 124)⟩,⟨⟨Z958,(R (R Z5796 u107 107) u112 112),Z958,Z958⟩,(R (R Z2080 u112 112) u120 120),Z3564,(R Z5036 u112 112)⟩⟩,⟨⟨⟨Z286,(R Z5332 u90 90),Z286,Z286⟩,⟨(R Z1364 u28 28),Z6941,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R Z2479 u64 64),Z3835⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5460,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u106 Z1752 106),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u127 Z2862 127),(R Z4396 u112 112)⟩,⟨⟨(R u71 Z746 71),(R (R Z5630 u96 96) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1924,Z3319,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨Z1064,(R Z5830 u124 124),Z1064,Z1064⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3616,(R (R Z5082 u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21370 ok21370)
