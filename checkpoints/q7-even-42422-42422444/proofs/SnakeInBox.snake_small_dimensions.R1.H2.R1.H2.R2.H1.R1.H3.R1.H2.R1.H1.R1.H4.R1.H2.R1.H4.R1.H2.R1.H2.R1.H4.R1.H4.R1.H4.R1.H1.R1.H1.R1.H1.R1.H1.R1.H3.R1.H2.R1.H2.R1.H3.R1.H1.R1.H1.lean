import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s19232 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7305604282303086018568) (lf 155653) (lf 155653)) (lf 16040452263) (lf 123710025212121) (lf 3244399)) (node (node (lf 14026940557) (lf 972865490374623252) (lf 14026940557) (lf 14026940557)) (lf 14161584323) (lf 61030076833839) (lf 9150638997438796218412)) (node (node (lf 1286173) (lf 855785095410728998) (lf 1286173) (lf 1286173)) (lf 5436465227) (lf 25233924214) (lf 126458870415456)) (node (lf 2886000675) (lf 136904298930389) (lf 3211553) (lf 134701315817510))) (node (node (node (lf 4630683653) (lf 972885280778911752) (lf 4630683653) (lf 4630683653)) (lf 1466419) (lf 876643) (lf 3375485)) (node (node (lf 14161207443) (lf 891802896239738902) (lf 14161207443) (lf 14161207443)) (lf 116561655931012) (lf 140203773485231) (lf 128657088397396)) (node (node (lf 990879889489084556) (lf 972886382974910512) (lf 990879889489084556) (lf 990879889489084556)) (lf 16040714443) (lf 2089087) (lf 9150639026026098540640)) (node (lf 1324114368627269666) (lf 122610379350171) (lf 3440961) (lf 134704671277094))) (node (node (node (lf 9887652997286160605188) (lf 7010429357724455305228) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 11946770586) (lf 16040911047) (lf 139648446742556)) (node (node (lf 14563860629) (lf 8781650062872800903194) (lf 14563860629) (lf 14563860629)) (lf 1477224663142137864) (lf 974899) (lf 7822320312737077985344)) (node (node (lf 12819112095) (lf 999913478834339920) (lf 12819112095) (lf 12819112095)) (lf 15101206673) (lf 3285391) (lf 1103469879031496716)) (node (lf 1053937981860438178) (lf 6241820701) (lf 3211601) (lf 134704134553680))) (node (node (node (lf 1695919) (lf 891802895568650252) (lf 1695919) (lf 1695919)) (lf 175926222913568) (lf 109412288176132714901618730) (lf 9150566931048665137180)) (node (node (lf 828750302433935496) (lf 118758397214758) (lf 828750302433935496) (lf 828750302433935496)) (lf 13490495625) (lf 1728691) (lf 8634031099575349706824)) (node (node (lf 123705863954589) (lf 999917878088810570) (lf 123705863954589) (lf 123705863954589)) (lf 119311307530437) (lf 3162383) (lf 134701181485078)) (node (lf 4228259887) (lf 140202833862875) (lf 3318163) (lf 118760812798026)))) (node (node (node (node (lf 1204357) (lf 101166076723208) (lf 1204357) (lf 1204357)) (lf 3288719405) (lf 123710025179297) (lf 3482023)) (node (node (lf 11879587985) (lf 891802896105521172) (lf 11879587985) (lf 11879587985)) (lf 15235342531) (lf 13503584176538449985582) (lf 1638472)) (node (node (lf 18143888187405) (lf 936849888703545382) (lf 18143888187405) (lf 18143888187405)) (lf 5302214727) (lf 1121531563521802424) (lf 136354877866086)) (node (lf 15235063971) (lf 16711885013) (lf 3227943) (lf 134702926430270))) (node (node (node (lf 13221568645) (lf 8191246156226359771144) (lf 13221568645) (lf 13221568645)) (lf 20669939732) (lf 15772442819) (lf 3473789)) (node (node (lf 5704491029) (lf 972886381230080022) (lf 5704491029) (lf 5704491029)) (lf 12027736546106405347394) (lf 16040960209) (lf 128657491050586)) (node (node (lf 2214846491) (lf 891820490707484740) (lf 2214846491) (lf 2214846491)) (lf 8781650092566125297862) (lf 14093884496544902398014) (lf 16443441275)) (node (lf 15436406946) (lf 120410684874907) (lf 3162439) (lf 1103478677137915946))) (node (node (node (lf 95117487743109) (lf 7674512144379207122956) (lf 95117487743109) (lf 95117487743109)) (lf 12953575583) (lf 131407143297191) (lf 8265006121918684200988)) (node (node (lf 12416376969) (lf 7674593220167616217120) (lf 12416376969) (lf 12416376969)) (lf 110514274869385) (lf 811059) (lf 126456722931776)) (node (node (lf 14966579355) (lf 972891881472655422) (lf 14966579355) (lf 14966579355)) (lf 745555) (lf 3383707) (lf 1103490769752735756)) (node (lf 97318390292621) (lf 15101305045) (lf 3342673) (lf 1103492972534120516))) (node (node (node (lf 2214731789) (lf 972885281047347212) (lf 2214731789) (lf 2214731789)) (lf 106115288670369) (lf 1071986469458690218) (lf 119858310889516)) (node (node (lf 972878685320429704) (lf 107764488896580) (lf 972878685320429704) (lf 972878685320429704)) (lf 14564270217) (lf 2023543) (lf 9150639012831959007304)) (node (lf 10805813393) (lf 121510599237829) (lf 3293455) (lf 1103496267982045206)) (node (lf 7449468971) (lf 140202699612367) (lf 3514795) (lf 134705074339934)))) (node (node (node (node (lf 1597587) (lf 972868788104249352) (lf 1597587) (lf 1597587)) (lf 11215908654132681342992) (lf 123709890896033) (lf 3375481)) (node (node (lf 1543675923) (lf 936849887495585812) (lf 1543675923) (lf 1543675923)) (lf 1613893) (lf 16040943823) (lf 1736788)) (node (node (lf 121506840682651) (lf 972885282792177702) (lf 121506840682651) (lf 121506840682651)) (lf 7449731143) (lf 1007725) (lf 8634085149367948017748)) (node (lf 12013887651) (lf 1117015867454554312) (lf 3309873) (lf 134704134389840))) (node (node (node (lf 11074183301) (lf 5534689831825006821388) (lf 11074183301) (lf 11074183301)) (lf 16644571321) (lf 23891640418) (lf 3383707)) (node (node (lf 10537312389) (lf 118758262915098) (lf 10537312389) (lf 10537312389)) (lf 126457663258823) (lf 1941713) (lf 136354475212896)) (node (node (lf 2080595991) (lf 999906881764573252) (lf 2080595991) (lf 2080595991)) (lf 1513254010252492816) (lf 140203773386943) (lf 134702523547656)) (node (lf 19864616968) (lf 990912328639266970) (lf 3457353) (lf 134702523875376))) (node (node (node (lf 85771571798148) (lf 972859992279531532) (lf 85771571798148) (lf 85771571798148)) (lf 17114325167) (lf 16711999689) (lf 8633977032190565351452)) (node (node (lf 14563942549) (lf 891813892027105312) (lf 14563942549) (lf 14563942549)) (lf 14564270279) (lf 2007267) (lf 8634112159970596012096)) (node (node (lf 1318945) (lf 8191291225207982391364) (lf 1318945) (lf 1318945)) (lf 14698569923) (lf 3260681) (lf 1103512759985618956)) (node (lf 792728653582860428) (lf 1826911) (lf 3539285) (lf 1103503967650562116))) (node (node (node (lf 3288473609) (lf 999917873928060940) (lf 3288473609) (lf 3288473609)) (lf 869299194036617376) (lf 893035) (lf 116559775957036)) (node (node (lf 10404368998033204142098) (lf 130854233079918) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1486246156383641666) (lf 8523800679) (lf 128657088397396)) (node (lf 123705863938193) (lf 9003002018649834406084) (lf 3227927) (lf 134701181567008)) (node (lf 11879702699) (lf 1144037465621479582) (lf 3457381) (lf 5903588682303826657288)))) (node (node (node (node (lf 1409359877) (lf 909828288926007304) (lf 1409359877) (lf 1409359877)) (lf 12953460909) (lf 1013431976714698912) (lf 3506553)) (node (node (lf 10403094675) (lf 972891878654083092) (lf 10403094675) (lf 10403094675)) (lf 954873085387358340) (lf 17114718415) (lf 1917034)) (node (node (lf 121506840682637) (lf 936849889374634032) (lf 121506840682637) (lf 121506840682637)) (lf 14966989007) (lf 2007277) (lf 9150593986731289870426)) (node (lf 11544076450) (lf 104576584825608357357961242) (lf 3522869) (lf 1103478676869480486))) (node (node (node (lf 1188989885118226436) (lf 6124985642184786214924) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 12013887643) (lf 61029808136231) (lf 94568469331996)) (node (node (lf 152834129715218) (lf 891813891624452122) (lf 152834129715218) (lf 152834129715218)) (lf 40136939708425) (lf 130857723101360) (lf 136355146301546)) (node (node (lf 6375596055) (lf 999907981276201030) (lf 6375596055) (lf 6375596055)) (lf 15101206735) (lf 140203706269886) (lf 134704671031304)) (node (lf 11611234467) (lf 6241869909) (lf 3244363) (lf 1103503966308384816))) (node (node (node (lf 1433745) (lf 828750301761896460) (lf 1433745) (lf 1433745)) (lf 35738356162593) (lf 61030076604459) (lf 126454307012636)) (node (node (lf 12416458889) (lf 972886381901168672) (lf 12416458889) (lf 12416458889)) (lf 14027399365) (lf 2023635) (lf 123158724870216)) (node (node (lf 87046201075363972919820304) (lf 8191291226307494019142) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1531274456545771588) (lf 3244301) (lf 1103490770289606676)) (node (lf 1062946280693858444) (lf 6510338079) (lf 3359067) (lf 118760544362566))) (node (node (node (lf 5436219409) (lf 7231817312605183361044) (lf 5436219409) (lf 5436219409)) (lf 5033730115) (lf 15906726061) (lf 139649520484396)) (node (node (lf 14698127515) (lf 118761215787088) (lf 14698127515) (lf 14698127515)) (lf 128657491869899) (lf 17114783975) (lf 126458467762266)) (node (lf 15101075617) (lf 9003002018649834291348) (lf 3244315) (lf 1103489671583268896)) (node (lf 11745452199) (lf 1843297) (lf 3391851) (lf 5682272789415183171592))))) (node (node (node (node (node (lf 548869) (lf 6272613635771236352008) (lf 548869) (lf 548869)) (lf 16040583343) (lf 123710025212113) (lf 3285391)) (node (node (lf 10805715081) (lf 747687708029403156) (lf 10805715081) (lf 10805715081)) (lf 15235326147) (lf 69826438291535) (lf 9371999926323713490988)) (node (node (lf 18143888236565) (lf 882806693175001126) (lf 18143888236565) (lf 18143888236565)) (lf 5436465223) (lf 3080313) (lf 128657893703776)) (node (lf 11208532131) (lf 15101272277) (lf 3244321) (lf 134701584252970))) (node (node (node (lf 9463472261) (lf 8191237149027105013768) (lf 9463472261) (lf 9463472261)) (lf 1466531) (lf 7181492323) (lf 3391869)) (node (node (lf 12013756563) (lf 828753600967917590) (lf 12013756563) (lf 12013756563)) (lf 1630279) (lf 140203773452495) (lf 136353669906516)) (node (node (lf 990878240020267148) (lf 972891880533131312) (lf 990878240020267148) (lf 990878240020267148)) (lf 14966972615) (lf 69826438225983) (lf 9371999954911015813216)) (node (lf 127005338427555) (lf 121510733373595) (lf 3522881) (lf 118758396878886))) (node (node (node (lf 1206980094371930116) (lf 7231790286609372577804) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 1564735) (lf 16040911015) (lf 7379562406379015110684)) (node (node (lf 10805764233) (lf 101166076919840) (lf 10805764233) (lf 10805764233)) (lf 114912455614661) (lf 1007715) (lf 116561118134336)) (node (node (lf 14966595743) (lf 1071971072872398928) (lf 14966595743) (lf 14966595743)) (lf 1008921229322158224) (lf 3318163) (lf 134701181403148)) (node (lf 1417261) (lf 15101305051) (lf 3244369) (lf 16443441336))) (node (node (node (lf 113261375897744) (lf 828753600296828940) (lf 113261375897744) (lf 113261375897744)) (lf 106115691389105) (lf 131407411962059) (lf 9150593952646429409308)) (node (node (lf 972865490509791368) (lf 101166882258992) (lf 972865490509791368) (lf 972865490509791368)) (lf 14564335817) (lf 1108019663920054450) (lf 9150539933640156676168)) (node (node (lf 12953329823) (lf 999917878491463760) (lf 12953329823) (lf 12953329823)) (lf 121510330785989) (lf 3211535) (lf 134702523662358)) (node (lf 7449485359) (lf 123710025195679) (lf 3408225) (lf 1103512764146368586)))) (node (node (node (node (lf 1335429) (lf 891802895300214792) (lf 1335429) (lf 1335429)) (lf 4362477615) (lf 123710025113761) (lf 3391859)) (node (node (lf 14027071633) (lf 828753600833699860) (lf 14027071633) (lf 14027071633)) (lf 14161633475) (lf 13503584176538181550126) (lf 119860189937736)) (node (node (lf 10478164982626875817996) (lf 118759605190694) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 6375989323) (lf 1040507) (lf 136355146301546)) (node (lf 11476983971) (lf 15101272265) (lf 3408169) (lf 134703329083460))) (node (node (node (lf 10000375941) (lf 972891877848776712) (lf 10000375941) (lf 10000375941)) (lf 20669939732) (lf 15772442787) (lf 3506557)) (node (node (lf 10182981046450943836164) (lf 828750302701420570) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 113263121064130) (lf 16040960177) (lf 136354072559706)) (node (node (lf 2214846487) (lf 909834889216999492) (lf 2214846487) (lf 2214846487)) (lf 1712209) (lf 140204310388959) (lf 1103464381204840456)) (node (lf 15436464295) (lf 999920078253867210) (lf 3211591) (lf 1103489672254357546))) (node (node (node (lf 95118293082253) (lf 972858892767887372) (lf 95118293082253) (lf 95118293082253)) (lf 17114341567) (lf 9076870067985174806694) (lf 8633941003393546321948)) (node (node (lf 14563860617) (lf 828759099197227040) (lf 14563860617) (lf 14563860617)) (lf 119311039013063) (lf 679987) (lf 136352327729216)) (node (node (lf 12819095703) (lf 972886384317087812) (lf 12819095703) (lf 12819095703)) (lf 14698586323) (lf 3178761) (lf 1103492968776024076)) (node (lf 95119232770189) (lf 15101304989) (lf 3391829) (lf 1103496271069052996))) (node (node (node (lf 3288473613) (lf 972886380558991372) (lf 3288473613) (lf 3288473613)) (lf 106115624272048) (lf 1071986469458493610) (lf 126455380754476)) (node (node (lf 972878685320413320) (lf 108864000524358) (lf 972878685320413320) (lf 972878685320413320)) (lf 7969930299079227113608) (lf 8523817079) (lf 119860995244116)) (node (lf 12953329821) (lf 121510599237781) (lf 3326223) (lf 134704671146006)) (node (lf 4228243495) (lf 140202699612319) (lf 3375461) (lf 122060287205470)))) (node (node (node (node (lf 1597603) (lf 972874285662470152) (lf 1597603) (lf 1597603)) (lf 11879702701) (lf 123709622460577) (lf 3408249)) (node (node (lf 1812111379) (lf 972885281584218132) (lf 1812111379) (lf 1812111379)) (lf 5704851525) (lf 16040943791) (lf 1785946)) (node (node (lf 86322065875085) (lf 972886382303821862) (lf 86322065875085) (lf 86322065875085)) (lf 7449862223) (lf 1007709) (lf 9150593983432754987092)) (node (lf 15235113123) (lf 1794139) (lf 3391797) (lf 16443441316))) (node (node (node (lf 13221666949) (lf 5682263784414951669772) (lf 13221666949) (lf 13221666949)) (lf 12819259563) (lf 23891558468) (lf 3408255)) (node (node (lf 14295474325) (lf 828753601236353050) (lf 14295474325) (lf 14295474325)) (lf 126457663250626) (lf 1941681) (lf 139653010145376)) (node (node (lf 4228112411) (lf 909835988728627270) (lf 4228112411) (lf 4228112411)) (lf 1513262256791076880) (lf 140204243271902) (lf 1103489669972656136)) (node (lf 1400875) (lf 999919527894007962) (lf 3490121) (lf 1103490772168654896))) (node (node (node (lf 94567664820356) (lf 828747003226963980) (lf 94567664820356) (lf 94567664820356)) (lf 17114325151) (lf 2040009) (lf 116558702215196)) (node (node (lf 12416360585) (lf 936849888300892192) (lf 12416360585) (lf 12416360585)) (lf 119310502125705) (lf 2007251) (lf 9150639008433912496192)) (node (node (lf 53330676293661) (lf 999917877686157380) (lf 53330676293661) (lf 53330676293661)) (lf 981901281160872082) (lf 3326217) (lf 134701181468692)) (node (lf 1062946280693907620) (lf 6510338139) (lf 3359063) (lf 1103512763743715396))) (node (node (node (lf 5435957257) (lf 8781650055176219508748) (lf 5435957257) (lf 5435957257)) (lf 106115221553312) (lf 7315742765) (lf 119858310889516)) (node (node (lf 1270064574955216914) (lf 118760410480708) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12175328519692063694914) (lf 1040503) (lf 136353669906516)) (node (lf 123708011454621) (lf 9003002018649834406036) (lf 3277079) (lf 1103473178908606496)) (node (lf 11879702695) (lf 9371954918371161129118) (lf 3506533) (lf 7305541231908302716936)))) (node (node (node (node (lf 4630585349) (lf 936849886690279432) (lf 4630585349) (lf 4630585349)) (lf 11879686289) (lf 1013431976446263456) (lf 3539321)) (node (node (lf 12013707411) (lf 999917874464931860) (lf 12013707411) (lf 12013707411)) (lf 109964384813188) (lf 17114718383) (lf 2031736)) (node (node (lf 121506572181645) (lf 118759605272624) (lf 121506572181645) (lf 121506572181645)) (lf 16040730831) (lf 2007261) (lf 9150639022727563657306)) (node (lf 11074289796) (lf 104576584816600607743361050) (lf 3277119) (lf 134702523793446))) (node (node (node (lf 13490069641) (lf 6272559594774731063308) (lf 13490069641) (lf 13490069641)) (lf 12752142506) (lf 16040911075) (lf 1277980)) (node (node (lf 10604437650) (lf 936849887898239002) (lf 10604437650) (lf 10604437650)) (lf 44535120453641) (lf 1007735) (lf 139653681234026)) (node (node (lf 6375858207) (lf 936859785516154954) (lf 6375858207) (lf 6375858207)) (lf 15101206729) (lf 3162371) (lf 1103503963624030216)) (node (lf 15772000427) (lf 6241869853) (lf 3293515) (lf 1103512762401538096))) (node (node (node (lf 1695889) (lf 7231844329804901122060) (lf 1695889) (lf 1695889)) (lf 175926223028272) (lf 109412288176133265261609034) (lf 128653330300956)) (node (node (lf 14563942537) (lf 972888580924456992) (lf 14563942537) (lf 14563942537)) (lf 114912455598217) (lf 2023603) (lf 128656283091016)) (node (node (lf 10625756967207516225552) (lf 999917877820375110) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1531274456545771540) (lf 3260685) (lf 1103496267847827476)) (node (lf 1433647) (lf 69825498701855) (lf 3391835) (lf 1103503967784779846))) (node (node (node (lf 9731940489) (lf 972862191839690772) (lf 9731940489) (lf 9731940489)) (lf 5033746499) (lf 1941677) (lf 8486457131592242069548)) (node (node (lf 10671579283) (lf 122060287541342) (lf 10671579283) (lf 10671579283)) (lf 128657491845314) (lf 2039929) (lf 128657491050586)) (node (lf 123708011454609) (lf 6375923735) (lf 3277083) (lf 1103490771094913056)) (node (lf 12819226795) (lf 53332689952801) (lf 3441003) (lf 5903633718300100444168))))) (node (node (node (node (node (lf 286739) (lf 7305631303900850290696) (lf 286739) (lf 286739)) (lf 8781505959783715651750) (lf 123710025212065) (lf 3309935)) (node (node (lf 11879456905) (lf 792723704303190036) (lf 11879456905) (lf 11879456905)) (lf 13624729795) (lf 69826438291503) (lf 1572928)) (node (node (lf 18143888236557) (lf 891813892429758502) (lf 18143888236557) (lf 18143888236557)) (lf 6376005711) (lf 16712130745) (lf 136354475212896)) (node (lf 11476967587) (lf 136903762026697) (lf 3277089) (lf 134701986906160))) (node (node (node (lf 10000343173) (lf 7453376393276635529224) (lf 10000343173) (lf 10000343173)) (lf 1466515) (lf 15772475619) (lf 3416479)) (node (node (lf 14161240211) (lf 972874286601994262) (lf 14161240211) (lf 14161240211)) (lf 5302198343) (lf 9372022478413690945710) (lf 139652204838996)) (node (node (lf 990879889489035404) (lf 882809992917844030) (lf 990879889489035404) (lf 990879889489035404)) (lf 16040714439) (lf 14093884496544902529118) (lf 9372063005305799114848)) (node (lf 11678310562) (lf 122610245066955) (lf 3547567) (lf 1103503965637296166))) (node (node (node (lf 1206988890464952324) (lf 7305577262904345001996) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 11732696719620923834398) (lf 16577781959) (lf 105563585773596)) (node (node (lf 12416458903) (lf 891802896910827552) (lf 12416458903) (lf 12416458903)) (lf 119310502125765) (lf 1007699) (lf 119859653066816)) (node (node (lf 10671579287) (lf 972885284402790462) (lf 10671579287) (lf 10671579287)) (lf 696403) (lf 3416479) (lf 134702523580428)) (node (lf 26941055131661) (lf 14832853205) (lf 3260753) (lf 134705074077790))) (node (node (node (lf 1187857) (lf 8191102043237306908684) (lf 1187857) (lf 1187857)) (lf 106115691389089) (lf 131407411765419) (lf 109962706092076)) (node (node (lf 972878685320429716) (lf 882802294994272304) (lf 972878685320429716) (lf 972878685320429716)) (lf 119311039013001) (lf 2040053) (lf 8634058121173113978952)) (node (lf 15100813471) (lf 121510330785941) (lf 3244303) (lf 1103489670912180246)) (node (lf 3154468903) (lf 140202833862863) (lf 3440993) (lf 134704671621200)))) (node (node (node (node (lf 1597573) (lf 118758262767624) (lf 1597573) (lf 1597573)) (lf 4362477613) (lf 123709890961617) (lf 3424627)) (node (node (lf 14027202705) (lf 882806691967041556) (lf 14027202705) (lf 14027202705)) (lf 15235375299) (lf 16040943847) (lf 123158724870216)) (node (node (lf 88521223397525) (lf 999900283486847014) (lf 88521223397525) (lf 88521223397525)) (lf 7449731147) (lf 1007723) (lf 139653681234026)) (node (lf 12013854883) (lf 16711950553) (lf 3162411) (lf 134703463301190))) (node (node (node (lf 11074117765) (lf 8191291192222633558024) (lf 11074117765) (lf 11074117765)) (lf 2523156) (lf 1053968771877191842) (lf 3539325)) (node (node (lf 10537312403) (lf 7231844337501482516506) (lf 10537312403) (lf 10537312403)) (lf 1035941177416278210) (lf 1958097) (lf 126458870415456)) (node (node (lf 4228128799) (lf 936856486981271620) (lf 4228128799) (lf 4228128799)) (lf 53331750412361) (lf 140204310388927) (lf 1103469878763061256)) (node (lf 126455515504802) (lf 999920078253867162) (lf 3227975) (lf 1103496269324222506))) (node (node (node (lf 95118293049477) (lf 8191020978444014092300) (lf 95118293049477) (lf 95118293049477)) (lf 140200686117039) (lf 2040039) (lf 109961632350236)) (node (node (lf 14564139159) (lf 972874287273082912) (lf 14564139159) (lf 14564139159)) (lf 14027399367) (lf 13651140118577370775602) (lf 8634058116775067467840)) (node (node (lf 14966579351) (lf 8191246189211708604484) (lf 14966579351) (lf 14966579351)) (lf 14295916739) (lf 3211529) (lf 1103496267310956556)) (node (lf 97318390243469) (lf 14832803997) (lf 3473749) (lf 134704671522884))) (node (node (node (lf 5435957261) (lf 8191246158425383026700) (lf 5435957261) (lf 5435957261)) (lf 106115624272032) (lf 1062978719843958954) (lf 128654404042796)) (node (node (lf 1269787) (lf 114361558663248) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 8121147495) (lf 123159530176596)) (node (lf 15100813469) (lf 119311307415701) (lf 3227925) (lf 134701181517850)) (node (lf 7449468967) (lf 1144037465621479630) (lf 3391845) (lf 130856380227694)))) (node (node (node (node (lf 106663500726404) (lf 882806691161735176) (lf 106663500726404) (lf 106663500726404)) (lf 12953460911) (lf 1013431976714764496) (lf 3424633)) (node (node (lf 1812127763) (lf 8191237155624174780436) (lf 1812127763) (lf 1812127763)) (lf 11953868501719538221060) (lf 17114718439) (lf 1835104)) (node (node (lf 121506572230805) (lf 936849888971980842) (lf 121506572230805) (lf 121506572230805)) (lf 14027448523) (lf 893021) (lf 9371999948313946046548)) (node (lf 8338730055520019054755) (lf 52232909840411) (lf 3424565) (lf 134705073913950))) (node (node (node (lf 13221798021) (lf 5903624713299868942348) (lf 13221798021) (lf 13221798021)) (lf 12819259547) (lf 195720318304324) (lf 3473791)) (node (node (lf 14295408773) (lf 8191102050933888303130) (lf 14295408773) (lf 14295408773)) (lf 1646665) (lf 15906513073) (lf 128658296356966)) (node (node (lf 6375596059) (lf 936857586492899398) (lf 6375596059) (lf 6375596059)) (lf 12396644407632502259728) (lf 140204243271870) (lf 1103490769484300296)) (node (lf 10994736874783114616866) (lf 1810525) (lf 3162443) (lf 1103496269726875696))) (node (node (node (lf 1216014783430770704) (lf 7231817308207136849932) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 1144019871287591070) (lf 16644882632) (lf 119857237147676)) (node (node (lf 14563844233) (lf 999900283084193824) (lf 14563844233) (lf 14563844233)) (lf 13490512009) (lf 2007219) (lf 116561655005256)) (node (node (lf 10625612834976808796176) (lf 1071975471724216388) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1744981) (lf 3178765) (lf 134702523645972)) (node (lf 1062946280693907596) (lf 69825498701915) (lf 3408215) (lf 1103496271203270726))) (node (node (node (lf 3288604689) (lf 972859992816402452) (lf 3288604689) (lf 3288604689)) (lf 1597507) (lf 892973) (lf 128654404042796)) (node (node (lf 10671595675) (lf 999906880422395972) (lf 10671595675) (lf 10671595675)) (lf 119860593516738) (lf 17114800375) (lf 139652204838996)) (node (lf 12953329809) (lf 9002984002601856041108) (lf 3162395) (lf 1103478676466827296)) (node (lf 12819243183) (lf 1144037465621381278) (lf 3539301) (lf 738671711876186120)))) (node (node (node (node (lf 1409392645) (lf 118759604944904) (lf 1409392645) (lf 1409392645)) (lf 12953460881) (lf 1013430876934635680) (lf 3187075)) (node (node (lf 10403111059) (lf 972865490508840982) (lf 10403111059) (lf 10403111059)) (lf 954873085387358340) (lf 140203773485287) (lf 2080894)) (node (node (lf 720662262378037388) (lf 999900284157935664) (lf 720662262378037388) (lf 720662262378037388)) (lf 13893198023) (lf 1941725) (lf 9371999951612480929882)) (node (lf 94569074278532) (lf 122610379350227) (lf 3350935) (lf 1103489671985922086))) (node (node (node (lf 109960827576452) (lf 6493920523659648335884) (lf 109960827576452) (lf 109960827576452)) (lf 12752142490) (lf 15504007367) (lf 123155772080156)) (node (node (lf 10805764245) (lf 8191246166121964421146) (lf 10805764245) (lf 10805764245)) (lf 44535120437257) (lf 974947) (lf 139654620758136)) (node (node (lf 10805829787) (lf 1071967774337515594) (lf 10805829787) (lf 10805829787)) (lf 123709085524113) (lf 3187075) (lf 1103463281961631756)) (node (lf 15772016811) (lf 6510321749) (lf 3342667) (lf 134703329247300))) (node (node (node (lf 1433759) (lf 972865489837752332) (lf 1433759) (lf 1433759)) (lf 175926223028256) (lf 109412288176133265261609002) (lf 136349911810076)) (node (node (lf 14564139169) (lf 972891879459389472) (lf 14564139169) (lf 14564139169)) (lf 14564270277) (lf 1859795) (lf 136352864600136)) (node (node (lf 10805829789) (lf 1071975471858434118) (lf 10805829789) (lf 10805829789)) (lf 12544200348022960848916) (lf 3293453) (lf 134704671129620)) (node (lf 3288719403) (lf 8523604059) (lf 3440987) (lf 1103512763877933126))) (node (node (node (lf 10805715085) (lf 828750302298767380) (lf 10805715085) (lf 10805715085)) (lf 13356277955) (lf 1957999) (lf 8634031084182186917932)) (node (node (lf 14698143899) (lf 828755801064947750) (lf 14698143899) (lf 14698143899)) (lf 1053962173398212802) (lf 25233924214) (lf 136354072559706)) (node (lf 8265006124671624773776) (lf 1540295950055653446) (lf 3522845) (lf 1103496268653133856)) (node (lf 16040452267) (lf 1585320401457348688) (lf 3457387) (lf 5903651732698609958920))))) (node (node (node (node (node (lf 1161964990027153412) (lf 7453205256490795139080) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1450033) (lf 123710025179345) (lf 3342703)) (node (node (lf 14026940553) (lf 101166076821524) (lf 14026940553) (lf 14026940553)) (lf 14161600707) (lf 13503516619794991923246) (lf 123158187999296)) (node (node (lf 15944730714125) (lf 909828290939273254) (lf 15944730714125) (lf 15944730714125)) (lf 7449747535) (lf 16711884985) (lf 139653010145376)) (node (lf 12013838499) (lf 14564368585) (lf 3326241) (lf 16443179172))) (node (node (node (lf 11074084997) (lf 972886380290555912) (lf 11074084997) (lf 11074084997)) (lf 2523186) (lf 15504007363) (lf 3441021)) (node (node (lf 1220629) (lf 936849887629803542) (lf 1220629) (lf 1220629)) (lf 6912811079) (lf 1958125) (lf 123159932829786)) (node (node (lf 1302559) (lf 891817192172601406) (lf 1302559) (lf 1302559)) (lf 16040845519) (lf 14093884496544902529086) (lf 9372063010803357253738)) (node (lf 126455515504802) (lf 122610245001371) (lf 3195205) (lf 1103512761730449446))) (node (node (node (lf 1206988891270283277) (lf 7453151215494289850380) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 12953575599) (lf 15503777959) (lf 8043645193033766928412)) (node (node (lf 14563942551) (lf 828753601639006240) (lf 14563942551) (lf 14563942551)) (lf 13490512069) (lf 1007667) (lf 123158187999296)) (node (node (lf 12819095707) (lf 972886383914434622) (lf 12819095707) (lf 12819095707)) (lf 6107603027) (lf 3449251) (lf 1103489670241091596)) (node (lf 97318390292645) (lf 14832853149) (lf 3293521) (lf 1103490773510832196))) (node (node (node (lf 1140957193) (lf 936849886958714892) (lf 1140957193) (lf 1140957193)) (lf 106115691323553) (lf 1071986469458690250) (lf 1409068)) (node (node (lf 972878684649324680) (lf 118759068303408) (lf 972878684649324680) (lf 972878684649324680)) (lf 14027399305) (lf 2007253) (lf 8634085142770878251080)) (node (lf 123708011454623) (lf 117112149942421) (lf 3260687) (lf 1103490770423824406)) (node (lf 4228243499) (lf 140202833862815) (lf 3490145) (lf 1103512764549021776)))) (node (node (node (node (lf 1335443) (lf 828753600028393480) (lf 1335443) (lf 1335443)) (lf 3288702993) (lf 123709890961569) (lf 3252619)) (node (node (lf 7674638256168252833928) (lf 891813891221798932) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8338874188302428700867) (lf 17114718443) (lf 128656283091016)) (node (node (lf 88521223397517) (lf 1071957877524906022) (lf 88521223397517) (lf 88521223397517)) (lf 6375989319) (lf 1007707) (lf 139654620758136)) (node (lf 15235080355) (lf 16711885001) (lf 3326251) (lf 134703731736650))) (node (node (node (lf 13221601413) (lf 1071975467697684488) (lf 13221601413) (lf 13221601413)) (lf 16711688377) (lf 195720318304324) (lf 3359103)) (node (node (lf 14295408787) (lf 972865490777276442) (lf 14295408787) (lf 14295408787)) (lf 126457260597442) (lf 1958065) (lf 128657893703776)) (node (node (lf 6375612447) (lf 118760410644548) (lf 6375612447) (lf 6375612447)) (lf 12396644407632502259728) (lf 140204310257855) (lf 134701181370376)) (node (lf 3288653833) (lf 999920078253801626) (lf 3342663) (lf 1103512761998884906))) (node (node (node (lf 774704907479523460) (lf 8781316788803793485836) (lf 774704907479523460) (lf 774704907479523460)) (lf 140200686117023) (lf 1892553) (lf 7822320292945868685340)) (node (node (lf 12416458901) (lf 882806692772347936) (lf 12416458901) (lf 12416458901)) (lf 114912455614601) (lf 2023669) (lf 8634085138372831739968)) (node (node (lf 14966841503) (lf 972891881875308612) (lf 14966841503) (lf 14966841503)) (lf 14295916691) (lf 3227913) (lf 1103503963892465676)) (node (lf 130303739076749) (lf 1008927827197329564) (lf 3490133) (lf 118760410144836))) (node (node (node (lf 2214731785) (lf 972891878117212172) (lf 2214731785) (lf 2214731785)) (lf 106115624206496) (lf 1941613) (lf 139649520484396)) (node (node (lf 1270031589472165906) (lf 14497022116) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1486237360290619458) (lf 991351) (lf 126458065109076)) (node (lf 106113677893777) (lf 121510330671253) (lf 3162391) (lf 118757591572506)) (node (lf 7449600047) (lf 1008928926708908190) (lf 3424613) (lf 5460866824533992112136)))) (node (node (node (node (lf 872488965) (lf 891813890416492552) (lf 872488965) (lf 872488965)) (lf 106114751766673) (lf 1013431976714764448) (lf 3449251)) (node (node (lf 10134659219) (lf 972886381095862292) (lf 10134659219) (lf 10134659219)) (lf 116561655931074) (lf 16040911055) (lf 1884262)) (node (node (lf 88521223348365) (lf 882806693846089776) (lf 88521223348365) (lf 88521223348365)) (lf 14027448519) (lf 208915397443676) (lf 8634085152666482901082)) (node (lf 94569074278532) (lf 104576584825608357357961290) (lf 3473717) (lf 134706147655790))) (node (node (node (lf 1122313) (lf 738671712144621580) (lf 1122313) (lf 1122313)) (lf 12819194011) (lf 1892455) (lf 3506559)) (node (node (lf 954848892909928580) (lf 882806692369694746) (lf 954848892909928580) (lf 954848892909928580)) (lf 44535120453701) (lf 1712305) (lf 139653412798566)) (node (node (lf 4228112407) (lf 118760544862278) (lf 4228112407) (lf 4228112407)) (lf 14027448521) (lf 140204243140798) (lf 1103496267042521096)) (node (lf 11745468587) (lf 6510321755) (lf 3195211) (lf 134704671359024))) (node (node (node (lf 1302673) (lf 972862191302819852) (lf 1302673) (lf 1302673)) (lf 1581121) (lf 1925227) (lf 123155772080156)) (node (node (lf 14564139157) (lf 972885282389524512) (lf 14564139157) (lf 14564139157)) (lf 119311039013061) (lf 2023651) (lf 119860189937736)) (node (node (lf 10625756950164884652048) (lf 972891882009526342) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 51132995510293) (lf 3195149) (lf 1103489670777962516)) (node (lf 1062944631225090188) (lf 8523620447) (lf 3490135) (lf 134704671539270))) (node (node (node (lf 5436088337) (lf 828747003763834900) (lf 5436088337) (lf 5436088337)) (lf 4765294659) (lf 1941739) (lf 136350985551916)) (node (node (lf 10537361555) (lf 118760544698438) (lf 10537361555) (lf 10537361555)) (lf 128656686538946) (lf 16712130791) (lf 123159932829786)) (node (lf 15100813457) (lf 9003002017000365523092) (lf 3195163) (lf 134702523744288)) (node (lf 16040468655) (lf 1144036915530023070) (lf 3359083) (lf 828743704423596040)))) (node (node (node (node (lf 4630618117) (lf 999900281473581064) (lf 4630618117) (lf 4630618117)) (lf 864788446912544912) (lf 843875) (lf 3219847)) (node (node (lf 12013723795) (lf 101166076837910) (lf 12013723795) (lf 12013723795)) (lf 116561454579844) (lf 140203773485263) (lf 126458065109076)) (node (node (lf 990879889489084564) (lf 972885283463266352) (lf 990879889489084564) (lf 990879889489084564)) (lf 14966972619) (lf 16376496348) (lf 9372063002007264231514)) (node (lf 11544076420) (lf 122610379350219) (lf 3408193) (lf 1103490771497566246))) (node (node (node (lf 1155085) (lf 828743704692031500) (lf 1155085) (lf 1155085)) (lf 12752076954) (lf 16577847527) (lf 126454307012636)) (node (node (lf 12416376981) (lf 999917874867585050) (lf 12416376981) (lf 12416376981)) (lf 1477224663142154248) (lf 974931) (lf 109964048269376)) (node (node (lf 10805829783) (lf 118761215950928) (lf 10805829783) (lf 10805829783)) (lf 14027399313) (lf 3195139) (lf 1103466580496564236)) (node (lf 15771984035) (lf 6510321693) (lf 3178833) (lf 134703463465030))) (node (node (node (lf 1695903) (lf 101166076755980) (lf 1695903) (lf 1695903)) (lf 1441187619047604256) (lf 109412288167125515646877738) (lf 139648446742556)) (node (node (lf 14564139145) (lf 101166211170342) (lf 14564139145) (lf 14564139145)) (lf 119310502109321) (lf 1859763) (lf 139651399532616)) (node (node (lf 106113677910173) (lf 972891882277961802) (lf 106113677910173) (lf 106113677910173)) (lf 1531274456545656852) (lf 3326221) (lf 118757188919316)) (node (lf 3288719399) (lf 123710025195727) (lf 3490139) (lf 1103496271471706186))) (node (node (node (lf 11879456909) (lf 7231844334202947633172) (lf 11879456909) (lf 11879456909)) (lf 13624713411) (lf 69826438324327) (lf 8634058105779951190060)) (node (node (lf 981871590655615122) (lf 828759099599880230) (lf 981871590655615122) (lf 981871590655615122)) (lf 1695823) (lf 25233924214) (lf 139652607492186)) (node (lf 1335331) (lf 123709622493385) (lf 3178785) (lf 134704671227936)) (node (lf 12819226791) (lf 1585320401457348640) (lf 3162479) (lf 828747002958528520))))))
set_option maxRecDepth 524288 in
private def p19232 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a4e13e8a9186460aaa547c54d0aae010a4bfc08712fd288e0198a22951b0c5c1554a8b858e0aaa544c44105652a1e18b8342896312c428f41cf839e147a542c01305352a0e272851e93bb17a44ee4a81820202da244c5e1091129fe13e82b294eb00b4028419d931a0672534c02300a1293e13e82c7053928fe298820304a928be0408050943f025409485550aea03ba4b5c08100a518c613e829c8c5b11e40ea462b8232147a312c2830502138a311c1350bd1187e18383308c3b022c1a146178056045c53a45498a161522307c079149d18360398a3e8c170c1450f4609825629a2303c303145d1816285896a88c31434230445f8a1a117a22ec50d08b9116e286845a872f143c1cb45258a1614921cdc50f07350e6628783988a4f142c29346038c2e18322f7c6170bdd17fe31286228adb183c2b645e98c3a182a29dc61d0a7516d630e85fe8b4b18742da45a38b4a168a2ccc5a50b3115f62d2857c8bcf17a42f345df8bd2177a2ebc5e90bad173e2f485ce8b6717a42d945fd8c1217f22d8c6090b6117c630485f08bef18c42fb459d8b3a181a2e4c59d0b9117862f086048b0b180c2c240078c3e001a2d3c61f0b4d145e31685168c5318ac28b46238c46145a313c6290a2d14fe3138516800f14fc003453b8a76001a4dcc3cd137129e60948a7894570c5c5154a118a1e2842294c50b0a510dce273837286f3139c1bc437589ce0dd21b8c4e706e10dde27383768a131394284498b850a262a53ec02712f5279e04389e694f7080c4fb4a798126040c0774a77885200524c2c40b130929d603e805094e716fc199421183c20842538c14307ed29be2048a6d82860fd2535c48f0a7116f62ce85bc8aeb18742ba4a69812202e2533c011053d299604c8014949b060c1008a4c94c704fc0314a6180260a7a2d4c05700b60fda29ec53d0b51297e0fe84a494bb009c01e4567863212e202ac56700a927b603489ec94b7023418b806294b3023452bc31900c529564f5804494a70fec1994a5184b20552527c2bb0661293622181a6949727842a545ab8aee16aa515c2cd145529262df8334948f16ac2dbc61f0b6d29160f880629487086c0314a41806a0a6a51fc2bd065d190e12c8642947b0c641fb4a3b864e0fda51cc31505f128de00b8044946b10e4245456980aa15a4519c5e10c0a122a518c30104f628be15d82a88ac3015429e8560945b0c8417c4a2b888e0ac2001c003007128a616583428ad715ac02a4a2787f625da512c54f0b85182e2b08054899b189430584cc944709f41b68298944308641374a1f87f60cd22cdc6030b35276e02a89db02b528760c281d48b5f16742d749eb93d6015250dc02d0397072c0cbc185032d158e2b1805493bf01544ef80ee92ef015419a89770ac1286603f821e942f019c0208a158072284e2a7855894230edc1a483d30731283e1068260941b17242ce855e94170c5c504c27d0555281e03f81cd043d27be03f81cd13dd28160f981a489ff13fc28b86130c4a188a4ecc05513b200e24eac1f313a9280e2f283fe940313ac27f49ff8c66176e31285da8c2b185c30a49fd8ad201524fdc33b083927e61fb8319083914a627983d70a51140628085168c5f18c431789c093ef0c6c031458d8c3a16322c4c60f0b1127d62c1854f8c1e153a4f9c227137f26fc27f49f18046014a2abc61f0aad15262a4852893df00b402749ed8252041402a804313d7158430e85548acb159402a49e984ee015415485650b5b183c2d649e7804e25fa4f2c31500c515062a080548ae3183c2b845418a82159a2c8c0550ad208442a1c5430b2115be30e856e93c701544ecc9d90a9515ee0ff81a48ae7180c2bd45418a8215cc05c45778c3e15da4f0c61d0b51277e2bb861f0ac527762bf815693b727642bf45f98ade18742a5419f8c4a17e20ccc1990016067a4ecc61d0ac1275e0ff89d5830606924e9c1ff13a3060c0d3496b89d6149c4b584fc939f09f415749cd801a004c0cb42db80520b6a2a4c62f0a92188631085169397125429a49c9831a063c27149c787122716272822f0a11270e27684fc938313ac4db49bf8c26164e31285928a8f18542a385a104b514f629e85bf066126f6045817c937701841fa45e388ee147a2e5c5cb0c4a178a4dcc1690166047a4dbc50b0a5116562ca825d0a8e16824c7c2290a2e263c2ca460d8c1a13324dac4f50a6926ce1f289a88bb318c42ec49b18112087a2e9c6310ba526be11e823f044607024d6c6170b2926ae13789a9843a085403149a7801e004421649a583f207024d1c4fd13430ff42f2c6150c2e17924cfc34506b126760c381850481266e0fd81c09333092c11e4975850a25d24cbc31d050a0bf24cac05700b60fba4c9c43d088a138a4c8c5170bde263e30b8626931b061c0c484e293170c741554989863e0bf24c3c32700c5261618c898382860fba4c0c301066525fe173803c92fb139427a850892f7021401e497985c200f24bbc61d0b7d25d618e82f487e309fc2a243ed87e2017c1f642db810e0b6c01e4973862e0b3c1564545862a0bd2280c6270a8e165431185450c2614024b8c5170bb218c4310496f89fe10c44b6c6130bdb18942f6496b8c2225a6318862e814b029407f4967869a0d3c00a45018a02130411341ad831607e40d64965876e143c1e98349072d) (ReplayFast.packedGroup 6 0x7741074ac9806a2b2254ec069153930160a680ba93bf04cc4ef4a9f80d22a7a5b0c51916c1300e0378156959f0524567460f860e183a5e0c47917812d962388b649677020459d4b2d82da2cb2600c06d00852ce60a18b3896b307d45ac4ad5803a2b52555c06d1555182e03b860a942f005c50b4bf5878e2fd25f0c3c517c106360c681a8979f00d45e74bcb86022f2a5e3c149178d2ffe0a48bb8809f01fc0274bb7803a2eda5fec47116951fc603887f0947f053c51f4b31877a2cc251bc067146d1676011859c97f32fbc5fc805297f70be417b834b04fe0dda584c2f905ee0a2c5844bf9801600340e0806105ed2fde28e85330a72136411b83ac97eb03e41d74bf38a3a2fc607c83ad09c209021bfc51d06fd2fbe02c805b0382004c17b4bed864e2fae0fe806297d30c8c56d4be781660dda5f2c4db04750dfe1bf841497c705cc5bc4be181f22f325efc5ef08612f762ee896497b711d45994bd983e606aa5ebc00f0012066a5eac183035117e62fc80389703025c07543f3864e053c29883f2915f06045c0485d806202da32ac3b90782195242bc85710ba22ba5e9c3c906e52f46046808908352a6603d8a9894d301ec5344bcf838e065a5e6c34b07592f2e13c82ee979311045c749a5831626925e3c31f074e0fca5e2c3cb05412f0e0a58254978306ec0e9404f839200bc0274bbf856e20b21acc3b9068e0d6254fc01d153d2ef62a385029777055c5dacbb50b0d2ee61d380fe960b139c272839090af042408188568baf0df42eb8b04976f04245db40078302001a5dbc06900852a7e0848a9e8157007403480aa976b17241994bb38b3208b25d8c4ef09f92ebe3ea82bd0f8d18be3178a008b6316c41604a738bd229ca5b3c3b916cd2eb62608228975710842388430975316cc30c4ba78b2608b25d2c2b9125902ae08480aa974709ec1774ba189ce147a5cfc6130adb164c11340ab808615b405548179252205a5b5c21904e524a615d82bd1251292e13b8a4a8b4f2dac11342958b4e0a525cec3c701f2047a5cdc1c7043d2e66125826e972f0f1c28f4b95835e238a5c9c3a305e92e461e68370971f0c941564b8d80b6016429884a4971709fc17a406b83c601ac2b24b8985e2121c2f085ba970f04e44fe4b85851a138a5c1c3a712e92e060f281a08143028405d459d80f600f2107c43908b20604107858f836a163c2ce8486841f083c5b4cb69090d118e1908463051a0bda5bfc6270bfa116a253c4a713692df624a8b7b89f214ca5b2c293169512fe25f84c116c92de61e5841896ef050459f4ab18a3a0484558811e872f0edc1ea839694cf00245334b7587062c5a5b9c80f12060ae44824b7191fa241c22c890e939713e44e54b6f871a14225b6c5cf06b121f61f7853890ef21f443b8105107d26fe4df822896d717c42cb4b698bc227f25b3c34706b52d961ad822916c716642e8443b8876138a5b0c19b03ad2d7e23d81d49427005c01c8a13146d2c6e58d835893a3123c25c485d820e21720c9c1f313a106460c8819309c52d7627181930481258618585e88fe301ac03a87f092a7254c1fd88d691b725841fd88da96b701fc0e4805296b302245abc14100c52d560448b538286018a5a8c32505612d3e23b84668c5f18bc3084b4d884225ba4b6c96d09f92d2e210843493ff27fc1cc4b49811601f44244b47802e010a5a2c39505dd2d0e098809501dd2d065128330967f07ec0314b3d812202544194b3b88f6014a59cc405023205f259bc03503352cd60a2809d01752c8618e8b209667107c2184b31868a0d6a597c3d70a520ffc31bc5e70c6d2cb61c683cb082d2cae1e4851e96530f241b84b2783f60952592c3df05ed2c8e1a5837096430a141564b1f89ca0a8623d851e852f0a5c00682a0963b00d41504b1b8b9e18a258cc3b707fd2c5e1e2834b06e52c561a583769627189c2fe845e962306ec1204b0f89aa147a586c24304792c2e1e38b0981f20eb2583c5cf160b186427e4b038c2613f2580c34b0755290e1098a4287370ee41cd4aff8936126403181610682106257ec49b00c505860b8816100c52bee1c1841495f302cc1b94af7837611a257ac0d7023d2bce28b84bb09f92bc60dd823a95df092c5754aed843212e2575c48f0a692ba60c281c095cf05441374ae58a5e08f2085c153021517762ee861509f92b8e18c8ae18682018a56fc42108bd0e6e1a3839a95bb01f40314adb84fa0b141554ad9805e014256bc031033515be2b7855495ab04240204ad3884a119a568c06b003e2952525c01b05720aa452580389243248415c891e959f0f940314acd8716106a54ec041153a055a565c08512f300a44bc4ac985360a7c16e83c506e52b1e036801f00892b16017805294ef10ac53b4ac386320fd2560c42d09c52afe1e6851e85130a2414384e293bf079c4ef42998c4a0a6255ec31705592aee24c8532957307d40448267043d2ade4ce819a927b0c1c181893d1266110416382ac956b0c142f44aab802e0af45554ab38aa6172419a4ab18056014a557c49f0a652ab623b848f08d52aae5478038896b12d428f4aa980c20d0a553c02b00a12a9612480629547053c54c4aa18922018a04bc097017529ee0a58a7a953f055c0218a9d8aae160254dc32305652a661018986952f0c8c158456d8ada156254ac47708d9)) (q (ReplayFast.packedGroup 6 0x151c27e419f833e0d74293819f08c217ec1ae82f91576136c26784e9064214e4121825b05f6004c03081c105da0904076870b09fa184c2ed839b0df5096e17c82ed08f6147c60b83b5040e19541e5825b0da6312c325425b84b6168430a84fd0d71195610386550da61b3c36684fc8cab096c2cf85a10bb6185427e872112ca1c6a301c29316962db42f945fb86ba30ec2eec3b90d25168e07f857d98620902293cc2105f111861ae824b145a14e2211c24b0a722f94190849b183e0bf2115c9911695067e1ae822b08f60be417d80610026070418a851d033e106402f8179002205b45f8419f84560d7423782ed033e1c342858c530e06247437d419f86ba08ac17d82f90846113423d80610026070423782ed0d3a314c230819f0a1a314c48e870088470d741158c5308f611bc1768c5d0e1a108c293870284bf0694225422b86ba097c11582fb0026003413f819b08a61c3437d826107ba23d2130c2930db508ae115825f04c20d7451c8c5f0cb5108e28584230cfe1c6c23a8c0a8a4f1774614426186ba097c176870d0df60984381442387720ef438b42618bba1c2a12fc25f04560d74176826118b228e42be8be308e2113421084310bd617dc62d419f868e1434211847f09e22fe40cf85fb0c66180c62a852684c3097c272835d05da147c1da82f905f6018402f831506420044576826107962fda130c4e50a3e0ed417682f900c2017c18a832115da1134130846112e2308c626870088c3313437c426188c21bfa12fc35d18ba28e412f82ed169a30ec1da83b90caa106433986fd02a205cc13086c484bf0d7460782ed05f2018402f83150642097c28a83b90b461bf212fcaed04be118437e4c5f82da2de2607c35d169b2d345f9c3b90dfd2d36627870e88c311c42868c0f0c5206cc2ef839b01da2d320cfc423068e14342ed819f099a0e6c5f9846098bb0d7462c497188e214344b84c5998b20ee461d4c598d4e0ef461d4c558486088411d4c5387720ef437b4c1f802607022bec57d05f108ae115869897e706cc5f9422b815214341e0810106ba0be417d806100be004c00880ff183e0704238853f135a0904110822a983f0d7417d801105f20c8418a805f00c20f0408082ed15da2fde6188bf097e703b4110824097e303fc5a6c255047d0d761ae86908b4713ac5a644638bf617bc599435d86ba147428c85a308c62c245f8865b097e1c2a5f8c35d0b462c245f8863a961314745f98b0906422fda5f7c47b0a722f94190849b17de018a231c4f51826308429982f708c60a2c1d6823509c52fc61e0850d06ba11bc6284ae786762b322d1c69915ce0d7423d85a317e20bb46298c1f0cbe13ac210846f12dd314e237865918b617ec2f78bda983f113432e4bf181520f0462a4ae786ba11ec3334a0580162812472c3d70a49168e28e8bdf17e511ce25988e488bf03f412983ad09b214da22dc593033e117c114426188e613ac27e86130c36067c2d18261040e12e423e845b09922e7a1abc4fd0c2617b42c98bfd06ae08b256fc9a915cd1bbe27a853286bb1a441ae86ef0c760f1c60f8b088ddf1a641ae82ed097e0f045bf847d0a6617f627a869a897f02a41e084be86bb0d7456f86ef0dea1bc41da85fd15061bca377cbf10782197c32d83b50bfa2a0c32e45fd89d6108428a896e86bb314c3788c5306ba1bd417684710a1a189c2fe8bf90dde11343794c5395be2fc46298c590cb5316e32f8bf90cb1316656f8bf118a6313c28684710c4e17f4176865d0cbe2fe4226865897e30f1c5f84c5398a61a625c2c28b1709315e28686770e1e1c2423986270bfa2fe262ac50d08e2311e5d9851684bf143412f457d80c2016c2be4bf9884611fc22d4adf85da06cc6238c5515bd2f7e5fc8b0901f20484030805f135e05ac12a4adf8a2a1bc42108adf17be17ea62acc47078230fc31d465784aa26ba329c4750ce915f610f8c168997132c32983bf0dd9132e1de83c10cad0d7628686f504bf11c4605410b8be617d42cc85cf06ba08aa01fc57d0b46054c120823b01da090c085825f007e081c0ea435d89960d72629c4710a1a314628b80a91765313e28684710a01313623f8b7e84bb097423e82430a71312e05484bf897e2e9a624c3c30a3d305e18a8c16988f06cc1768c0f0d31311626d899898870c5417b4c41850a0c7417b4c3f878e305607c8c1497cb2f9429b4c3d8476051c07f4c3b8a1a1084238899108612dfe286842108e22dfa5d3cba709f9117e264845e8a9313cc1ee85489873017c12a46cd8c26176c36645e587fe179427e4a6586e20dcc13f8a648d9b25943664c3584fe30d261bc5fb0bde2d2a61ac38906e130ce043803c986306cc6074adf88e22b7a0aec15d00c530be1488b4a985b022c0904c2b948612e204ec145013a03fa5cfcb9f0a0530a6393871b0a162472613c5ff0a7e184c4d68bad09f93096076823c923b25c461148cb9232232c1fd891c974f2e9c3094c23868e0e5a2eec347072e13ac2ee4c2189ea2aea60fcc191575307603c8560983700340cd4c19899e147a60bc32109712e065c080e888c3108c23f8460933f0a4c4cf4c15875a134c28f4b138a1a2c4a1afc35f16c608b2609c4f50a6d304604c80b6981f14342388421162530362858c0b89d613fa604c77f07f61fa2603c2310f852e261868b88841f) (q (ReplayFast.packedGroup 6 0x9741e58a830bbe0f9432a84a70962094433ec161083919561c6825c8c530a4c36b45df87962bfc299450184a2195411d443584ba0f2c1f08bf5161230521ccc3dd07310eee12586610a6a03d4581425d8d2a19f42ef850104ba10d41dd85010bbe097411086530a9319fc2cc8226886b0f3411084e101f22c2c1d8831f0a92029c27789be84bb19f41e685df0a02138412e86810c521c9c21a8b1b0a0118a62ef825d0a021a0433e83cd09c218a434184358e360edc21a46298cfa0f3428084e101f228e458545ef935209ca2efc5df160e11c45a686928bbf140433e84e101f21be458583e9078e28b22a4c3cd17f5149e29384308a03140434a4399869218a42a485df048630941cc450196ba17bc58383b70a1e194c2804b7f8b92161a5b6c39b09f92d762f78b0708e22d361db8b4b8a1e14021cdc6130c22176c4b4839b073117be33e8b4b0d2510d629f85ef135a08b411380a7099210d41bb4b4b81f208f4273834b17c21be42978aec964f11bc28f425b88e2096a58dc4e10df11a0623a84710d012c0e24c8b02962728341974b0d80f20cc2389c47509811c462d285548d5f30dc22e467d961a097433e87110d5e1434238850106af13bc1ab471184ba1ac233ec7110e2619f421086b8961b26bc34883bd09822c1e12e869a8cfb11d4238867c9607126c57dc9a90c42018a36cc2930db11b3e00786ce95eb304c53283ee84bb097434a4435852210d2579c0b307120dca22ec42108b90ebe12083af0bb225ba576cb5d08450ebe1e380f917be0eba37cc3c701f22c2c1d885d90df108ae286822a86b30a4c1ac4ac583fa26d2532c9b5064e304a4e0c31f07dd26e61308b1a84bb27041da89b908a6198c07c8691069609741d849c193821a6251cc3e9145b0ec40598bfa938326e44d7850d0a7e17bc3488c2f0b4d26e622989af0d320ef434482930a1a0d1458d49af88e2194a0c8c4230482003c00983530321269602f8342933701840fe887c932f13e429a4991863e0be24b8c96f00ae0504558496f84822c9c11e4965801e004c1a9495981ba2bd248ec05b07e9198612586608e4f142c286872691eb0c7c17b482d960e0d62390c49907dd168e28685a2898319fc2cc8227098e130427f4717844608ea380c6cd0475048e1e680b313722b1409146f9863e0fd20b7c423023e048c005816f00a51bde366823c8d9f03dc21146cd8446089400a46bb82d2049403d80e28cc308f426d86608d57311432446a7849609b2341c50f0a1a1c6a33fc61b15e5198e1db86928cc3092c4d7823f0cab07f429a4649849614da323c27f05ed169e1e685a68c4305bc13745d980ba053c4d745a787120bea2d1c50b0a1e1c722d0c4eb0d7515f622d8c268a8f25bc30984c90ad9149e26085a689d3067c34c446392a2256415c882c88b712ec5d343bb876e1bea17dc0b306f1096e23a8682833f067c1da8c3a833f0eec0cf825b05f60a2c61a43bb833e096c229825d87121b3a12dc19f04ba096c1e48a3915f5096e12e82f907762aec26d825b08b6067c27382ed08c60f3428f846f0a1a18842ec86b112ca1aaa231c2fb05f2116c008805f05da168a1ddc25d05f609fc145819f08c60eea22dc6fd076e1c121ddc25d05f20c8418a845b06ba0bec008805f00c2096c17683bb17ed116e12e819f08b60bec145827f08c5116e12e825b05f6004417c805f01fe0eec009828d0642265c176845b18ad0eee27487190776198a274c3b7077e1982231c3cd17cd116e21184db0896097c4d281ff047d108e120899b0479096e12e819f04b60be418a832106ba118c211845a88c70f240bc841888b70bec13f828b0caa0be418a832106ba0bec009806103820a34008805f132e0bb407f824109b6097c61d84710a4e1a9c231425b84ba067c2a382f905f60a2c13f845b0b422aec1908539048613a42be82ed04b619245ee864684b7143412d846f0d9a13fa22dc25d05f2067c2d0825d05f609fc14582f900be01840cf82ed08b619561e68377014e11c428686550dee0edc33f86fe8def1c1c33fc4eb174d116e210847100221bdc22d81b317e115f61e6867e88b70ed429384eb0a2a0ddc05384fd08b6184a2a3c25d033e0bb4080847108420be417d806100be151c00880ff0dee2aec26d857c8def2fc40d98b128d4f0eec1df86a68cab14fc4d68377014e2eb427f45a1879219522a3c3b507760efc32a86f686ff137c11d425d8d36097461d819f06960f141d680fd09ce147c2d08be106fe151c32f46cf878a0d2c1b88b170cb309fc2ffc0330535118e231865886ff067c1a583c5075a03f4273851f0b4217fc1bf869d09d60f141a5867f04fe0a6c0198b748cff0ddc0538ba686ff0cec1bf45ff877e151c38345a184962fba2a3c4eb0d9e2c0a231c46317f109760cf834b078a0eb45f086d304ba19fc2d0425d833e2f84369865d0da61b2c0cf834b078a0eb433f86d305da1c14238850d0a8e054c2ff8b7f0b3e0972369c6cd189d1b3e1e2834b0bda164c5fe864b04591b3621085150d7325bc2608b9e8cff195417b8013001a0e0c5324655862a2bea325c291014e0dda2fdc3c51741168632e83bf0e09151e238850d0c52179c0a983ff07ae1c3a293c707077e197a230c3c5069600d40188376873727040768b0c833f067c348435d88f62bb212dcc17040e) (ReplayFast.packedGroup 6 0x260e1d389828f6b01cc03887b4974f1e4425b8784852b0a542a64773835e1dca5d0c4c9044d2e56013819b030a066428c859d14fa07525c5c03514c2066a5c4c35d04b92dd623a84bc96db05cc20b4b6583da077c3dd4b6380e618da115c47104552d361a08b4c8c63139c3184b5d852e1cca19ec51b067a2d360bb841c957f16dc17749c9828604f435546cf8496299460989b50d9e1a9a17ec4e7157d0a2e14583a505f915ee22589c90af52a160058a848d8b0c9c362466d829219b23fdc13102521fea0acc3fb02b12d2e03881dd00a9268e27783d313452ce61c1837896630f0c1e580fe92db14740ea46a180461a82455c96d16c921fe01983708ce71094339485390fe22ac4294b25879a0dda456c48d15a51be60fe86f890ff0424429485b862e0ac242ac855020e040c42d485590aa0424456487b801a00f243cc84b10f60414440485990f2041443f485390b2040c42948ab820e22aa591c98d15ad2c6e04a80f096330c7c5c54a0b872603fa4edc1e113b50b0e1618a0a961709ec18482a89613005c01c4647862a191a1efc3c907bd2c1e004801105352c0e16d841c8317062c0fc81a495ff0c7414282b295fb09fc47a454788f6074a293c201035512f62a384bd0a4d151e2a384fc95f30f4c58c4af786020cc2579c31f05e92bb660b849108cd2b9611f826f027a1be2570c4210be210c256ac9c903512a962238a7e8d070064049810300de03c434180389533021c52bc14f14ad28e6041841c8c13024c09480f08adf2edc2b78608945b0b9404389ff880e0d9a4fdc081062a014400682f493f3123c23449f7878a2f324f8c3c7150527165b18b308bf301bc30480190bf126fe212891a9373138411e49b389b6136407c8ae51615269607c823c8b37119417b42458b3609124b8c06f02aa27d401c493d870e242a1bfc91b03760dfa48dc47915ed20b614882ea8e4f112417d467388ee19ca38ec3cd15e51176238845c8e37053c54c471980fa2ce238ac06915a91c4e1e28b228df70c0449e4637857a006c01c43fd87fa18dc4db46a987861aa237cc08b13ed140629a81fd0a0208fc05180fe8deb0e0c5e946eb89322bf236bc3e515751b3e13586c583ee2d5235dc24f049a018a35cc17b04dd1aa61f0841887ff054c1df83fe8d4301ec02946838aee1532340c315068519f600a80f70ded02ce0598b748ce71234234466d829e08f2334c0571349195e00f8c008ca712bc2344629843207620dac459036917be14582f48bb30f741eb87188b2b165411345a1903a246c0d7890a894b080c2524549803200e2255c459171112a64048b9511bd0f7e1c1841c8777053407443af80b2016c252436786320d0a17dc201034d096e1a184b882bb05a40ae42178796147a0cfc24715490646025821703a905be4c8819e824705bc12e83cb04b6048c2708af88247048c0b7825d0322096c0b6825d0796105c20e85d906720fda0c8c25d069603e4211801307962f8459283b0824b016402b8254824705bc12d825d0796139c28f8123024a136457c412584ba0f2c32a85370a6a0f94254867c824709741e5812509c208d40918370824b094c128825d0796139c09283730322043420b8ae308390646129825104ba0f2c576852f03221052092c2fb04ba0f2c12986cf01760d9c0b680e30d7627c4092435782da107217dc25d07960bea0b0c415083a0f940b0425b84ba0e0c0b7419186722b820b7c357075e05bc2f7825d03220f2c2d086a10d520ee41dd8be307a2096c26a8b2709810eee19d82611059096e2d086a907720d1c5b6825b098105be12e83cb02de138426a83df0a3d0ebe12e817307960ebc26a84db0956147a1d7c3af099e0eea0b7c0f902dd0ebe12e817307961a04125826f096a26cc5f143578c520d5c1108191075e194c354854907721bc2314c69108e20d5c0c883af0bba13021d7c25d0796135428f84e10c52195a1abc19106ae17bc37883af0cd219b41dc86fa8cdb26bc606466984b61a0c26045ef884211c435c8190886b07d412a4357832210d434883570d520ee4389866c86af10d4238835707722d2a1abc66906ae1c4a0c8c1910ce61a6a239c38b13f50f7e0b983cb01f22c2c1f183df156217bc1a084728957092c13784ab0a6919ce12e83cb02da0e3426a84b10839195e270825d01f22c2c1f1865700b205b4558462987c22c2a1ccca0d066506460c883990d3511ce4ac841c82df09740b983cb084609040b7812100162d6c4b5827301ae10721d7c0f9075d0e6612e839902e611cc07a80f907962cb41c689f88b470ce420e447384ba05cc1e58a83047a2ac4124805b045e17ba1ccc9af0dae03e42d184730df61bc41cc870c88e71b5c07c89af08e61b5c07c85a30c520e64348462986921b5c07c86f517e6114c30186de88e709741e58a830dd6066422982970c5219cc362820d08e51b5e12e83cb150625c411e45d981ea17621ccc3b907311a0e38e83b90e29149627983dd069227fc29245df871a27120c8c4350322177c37e83b90de5177e340825d09ea0f2c32a85df07ca2b8c0b0838d08391a0612980f5047919fe14986dc8cab094424d8534894f0f9429c4191935e064427a8677086a13d434184f90e12189c2f88bda8323064434d84530a1e26bc61d86a1068e26e20c8c4350dfa10d4272819101ea)))) (q (q (ReplayFast.packedGroup 6 0xaec21b80038006181a393c2b713d110fe169898a824f1cc44248127087e1d42093c84b024e1c9a3bec5530b92182a093c127109e1eac41c81af0ef9049e39888490ac210fc42287ab1072049c02f81ed0aca153c31b884304fa2a2a3a2c7451079158603980770ac11f264f18636887f1cc442487ab1072049c3e488310296053409f8841109a20d40f58077087e1fbc15d876c887f10fc3e4c73110920c0c3d58839024e1f2441a807706f621340a7814910822cf40f585408f93050c1bd884c8e631f2439847d3835e20e23e4c7ab107206bc3b147ad8596216a038c07500e215862b088348f5701743cec1a5030620da1bbc3c906ed1e5e165898a8f2312dc42447278e4e1fba3c7c14b01751e260448a628eff0c0413c82f0859f0b3c43d89728efb12bc41e477984b2056a3b6c305144d1d8e25b883c8eb704b40f085e88eaf079c2b2475586061d461808307108a211c427844115fd1d3e1668a8c8e8b12bc427443f887e20c230fc139026a187a300c263107d16d603c83348ac31d143f743d98e8220e40c180790b6a16fc30085ad06220aec19a83d9086e06a21ecc2bb1462158442383d9026621323a6ca050079163e0f4858e85170c7c145474785922f9230fc61f10611d1606c883e8e8306bc398c7ef0e5b212c393c0df107d04ce18181330c0216b415482770e4e210a099c31f024e078c03c8303090e122c22b85210e5a0aa42d685c3066a0fe45e38833026604a40988841106a20c40ff806302ea2f0a396c27511e91c9e58c83a7106604c44188631107d15860f1807906061582329c83f019a212a318c0c5106a04a430fcb35106510fe064883e887710fc21d458d858e2f222b3c0630dd6159c55d456d8ada208415d894e8adb0adc15c882a8893214c43b4007800e11242b6872d1816001c398856d889215b406c80df0efd15b6224877701b61f0a224c0070432300422480d5180d12ae6208285091a0aca224c4b7043213941188755038611243a2800718021f0425587630196301a255c7150abe1724084801d00d2139411884e702562a741fc8c0707220b4c15a87bf06630c0c19844498432001c600821b00463052194c3250e4e112400982b284270334398420785d21f0a0e6c0910a8107262b687e4836b0ae45fc400789ca11ec00381c9039a0cac10382b5057a12bc0da8454840f073403980070c3e084c10383290e8e18dc2a985c906620bfc1828b550e9d0ca6003875b0391081e0e681c300e6284a0e6c1cd0392071c00384e508f60ad422a84b7095e10dc33981b50f5a1f9c15c81e909561f520e6c007039a12dc3a641cd83862f820e4c00703861d0c0338a1309ce081c15a8ba7057a1632003c1cd0e82001c0e482b5057a18c43c541c9800e1d0432981cd0392139c23d8329009a12bc52787510f150ca600387410ca607340e487830c3e307c273821308f6045c3a980190652002c017878b0ea20c94362872715ba1e543c08039024e0c140f289e28ea31e0c26884690f2e3104183878f04f21d5a194c21b00a1001e2578006822f00ac05b40078e8207343c682bb0ca607243c1861f0436084c194873f0f1e09ec003410f8ea20cc2003c4e7052e298456c844f021e045c0d3876d0ea61e0400c80930072001c2a6473f805e139c39f4329839a07243c1879703d211ec26884690e821e3415d83030656194c30f82130f16006c13b87570f1e0ca418f8b548eaf2bdc22c87518b8216dc17843298f2a1d443c48b5909d20ca23a8c13b13b11d060e68207174d194e0e6820700e62e9a30fc2130432187c03780670ee2281c3a0461f89ca11ec25b861f0ca60ad425784550ea207343c587910c622eb23a8c2b509ce06d42c6c2970f1506d615a84d10386071c5fb84690f961eac3e982bb03d21f1c5fa8447188215543ce87c90b1a06040da46538c3e307c27381c30ca61d443ad87790e8e285c080810910ba1d5a3adc1c716c2139c14fc035053d1d4627387710f161d0c50b810102121d4c3a5c033016d1cfe13f829e8ca7187c0e6878b09ce1e4c16e82968c3f12dc10982190386006c3be861f039a1e4415e80390a9e154c2e1865315ee1e3a329c1cd0f22072460f847b0b92182c3ca831f0e7e134432982f88e7f0e4c1d3876d0252139c01c86830a961d4c2ba802b016e04040788793012a03043b0461f8386086410984b70efa006c60f851b09ce1d6c3a68743057a071c5b080390aa61724305874f0c3e0c9c57b874b05ea0e4c1d3873f024204a4341885d0e79187e30f87508eb7307c27281c30eb60ad415e82b908aa12bc3c887e70faa10dc0e387ad0ce607a4255cc4109561f7a3adc01b0eb628543c8475b8036139c01c8a170a9a0404084855710ba2b1c3ad477d80361dc43be8a07057a1d0450aca15158d12ae13c84aa94c3139c0058a60983f0864272823117ae1e1a60bcb410071305601e82e9180f13946034c0f864a0aca605c0dd0e71300627282310e612fee506833097f30a5c3e54b61802600345b04631805e18c25fbc4e7052d2fd651b874697e709040a3823a97e3059420d4bef82ca105a5f3c08517cb00a401e4be3873e2c6243cc3d706f9215e42b887897c3019c5094bdf87860ec25eec10502ad2f6e28a84bc97a706ec5e08bcd83ae01fc0284bad85761e322b6c2bb0fad13262b684c90865) (ReplayFast.packedGroup 6 0x20456c450184a21402301c3bd0c051bee17f86fa8ec709344cd420f8622083a357c4710d5d117e1f5845e8eab0c5c318475188ce11b41928bea8e8b06640cd818512d907de1d381f68e8301a45ee473d805e09fc14d456d828e2cfa2b4c1fd08ca2ba2291c13b0a4615a20f9c56d03e6252a396c81712691c9e26b84df09f9192e0ff81aa8c2b140c30985ed0c2a15f4325842e8c3318640ec42fd88f60bf2392ca0317611c3e1f48aba87fb0f541fe46ff88f6086430c86288703012c047409787920e04050809706e5197e1e58b6c8ca70c6c09344878bc2121a323c4e7165507ce0f989568c6f107416d80e28c63104c30e4195837e0652313c3071839145e0ff81a68863189c28b85f10b3210c230fc4750bda164c218cba1086118660cc819b08f62872300ca771529174e0a785310ba6048419380f907ed179e09581568ba70f1c1e583f28887110c29344a389f20f9425185328b1f13b44f9428985120aaa29fc08316ed130e1858b44885f14fc261842e8b13297c252823a8ac311e45414541813203fa29ec02b145d0dae1b583890e1d13f614482ae86d7197c1e483c50e0e0ed41b583690dfe0e1c36f83ed09de0f4c1a489a309fa184c30886190bb6174c2f38a1106fa2be408182b7112912ae2ec8724892711ec55843d987da053c4e542f188f206ec0eb42a9891a26fa122c4931541080e1688447164107e618f8b5283ef05244e041f5843209aa0f9c56d057a209a0f2c6d7169a018a0efc47b0bf506960a783f4834711e40dd846c83430c1409d85e8824f080c5ab407180ea278a002c0771569000600081a31071000e118850701c5000600081df03da1d12000c003000200143aa8b48800b000439681270006023c0028847034201c2002c72d061a0c2c002412780020684422800300b60164093808d0fbe2124180884f0956211a0d0c72d06060c441878849000b213c3e9884c80030014000883913ae20da000c6531062000c032872d0fde06bc41e808d0112212441a812b0bd2152c0d080010a810686001806500b61cb43f786370072210c15d884b15b62112002c6531062000c032805b0e5a1fbc4208137034220f404688490346001441c41a3834220f44ea883683431cb43f781af034220dc0c188388343000c02c872d0fde06bc0d28838830310244b940058bd215942a0854b0b12000400286370072068442182bb086e29fc4224133856a262a038c845059a262a001c00300e21d0441c4071800601c439687ef0f3a076c10081f903fe213c41d88410302212418381e5108a0aec41b818307b2068c21b848b090e148c22c884d108e2cdc09987271085068e0d1883f1096141c22a41e583460604424879d03f220ec100884f00c2000c038872d0fde2a94223884316420bc442341a38f3a076c0c0884903e621140d181e483e7111c30f89d910990796421872d107e1e7441b818110920a8c13b82eb17aa1cb43f784370c0e03342d687ab106106060c08a2b1089068e41b8183166d06060c08bd5106d06063ce8201109e07e40ff884103b6000c0d181e5108e07cc4218277030107ce339864683cb213c13d8181886e0c44038872d0fde20dc41f8b3710860ae4154884b0b5a03342b281371061000e41e8003030220e40f987e683031d8c424883d024e14f40c08307109e07dc0314181907a09140c0883b03ca1d8c424856103ea15942c488ae83eb14f441f883d024e1d440fa80628a7b060441d81e5107e1d8c4248561107a000c12282ff06460c74192884d108e213c29e8631027220c229ec45916d1060639687ef107e20dc3b188490ac220f40018127148a07c45e78323064a09a41318843109a213c41a8841057a07b4096876c800712dc42282450e5a1fbc424856105760c0c00188470a7a28c2001c181024e21144d484af109e2124259873d0a3e1cb43f7883703e220ec001884d060615841228be31496210a0f8c1f11735060642282450c0214743c884af096e213c42481810f9220e20c0c1c305fe1cb43f78837038e20ec00181810b1d1f260c589d503ad1e460cc88368c0312cc39e851e8b1f163c426845910a509163c882450c0207c410f81c7106d18062b084af109e27a441c8439108a10dc3008b21108e1cb43f7883b05e2273c42142f1861a0bc2300c9e9107212bc42781ed059a0b1c42488430c02049c522883b086e2bfc42483070ac21cb43f7884705e309e422c82f1105616e2122c9e9107212bc25b8215109e21240f68439048a2112300c3230c3e2132122c561024e1f7c12b80630646213430088410a4604ec12280548c3f0b1c421872d0fde187c3e449e9886e2f62167c087059d278e0f185648f5715840ff82011082213c09b87aa93b3212c1688a968b1b09f42c647e7888e1f9c0d34983825e25823e9c1270fa607dc52c47d38fde20f40d788390fde1e7410087d292e70c7c4c148f5863e0e9c17a487b8632101c1f748778a6216a242dc12b0a81214e18f8846906714cc26b84668f930c142b087c89057153c31b47e780261f9c1574821825e1db23f3c2d110951f7e18383111092296c42247ab860e07bc2b24751908204dc418812d018a20d2398c439055116be03780388007187c18881e90e62000c21c8bd91071000e0f483110ac215ac2d785e90a960aec00147318ac215ac2d785e90a96)) (q (ReplayFast.packedGroup 6 0x74a2ecc2930de512ae25583d30bb1208e14986ec88971d3c225480d901a203a408c9d3032609aa406c905057624223f6c823177e20a2131c21504c6070411d47eb91c220340d788e68fc3203447c82bb11ed05ee0bd86ea8fbf0a5c0f94567849a159a3d1c7a310211f6622282888f9f24840d787a392220ae4489472d80de056a2c5c72d0b162e9440d4459928624ec22c89148edf2a5c5a886ee8b1724a415b88148363162c0d846d38da61a622eec5dd0d21080610085348cc7198c34a475f8b3a203a3adc59d15960762398c009017510865ec8527097101e603c883e877f13bc210415980ee05621abc3cb06ad00fe1df803e8c4f078c313450180ba1402394c0750eb5001609780048e4311e45e94159825e0562301c4710c05144e26c85128def11ec32346e984a6094403146e782c628820a5c14d029614da372ca43038e2fca07dc01100121c0437b81b701f6018a25dc53109750ef634a83bd0d211b8e31d83bf0d29148e1898522868b0d1443c415382a6283a36fc21909891ae635c81d28dbb1aec25246db80fa0752367c26b04da058c4d446c18cd226f235cca7503a91aae07280e9004a30ca347c05712391a3627384e28d170cdc19f80628cff09f45e4465f87ea05241d8465383a620ec0ea464f90fe0dca1dcc0c70831049e0bb812687370f741a483b907362ec2310c47115c1185632f862e874b0e9456945f783aa263441d41fb89ea123c57586ef029e11ec2478aeb045207ec1ad45e5891e11dc2f245ef85fa17ba2e5c5ab0b9517be27383cd12a1172e32a81e48b570f9c5f7445d8bd617dc22e459592ce0dca2bec6530a6514ae27a86530ddd144e26e84e1106112ee1f384bb0d721baa25dc21d0975129e10e821502ce1bac25380628a23272c22a44c5849609bc31084c502be26cc286c6eb0a691316125826f0c42057c375849d10fa14e426b83190fbe2e2225dc9a90dd6129a24ec24b093a19220b0c3cb02c1116e24781bb08b50906247891b0376137c26b8aad048207dc299449d8e4214d222dc2290a65048e1e58bc50bc6048a1d2c98b08950e8e23886da86af0e341ab435b8dae2b8c615412180fe0482114caad09761eaa07ec4d90bde0e9455740f381e6142c36f40f38a1a1a3c07984f5045214ac07e84c7091e11dc4f88aeb07fe1bbc12183d10d1a0d6c360864f02a616521adc64d0d7e144c26280a906b503ce286868f045214441c880f3014e0a5c3e7845b073f19fc37140f38a2208a4295850d0a1e15f414b80f3073e0e443f087cf04f2123c3c88aad0fda2a5c0d6830d0fb21e8c1798a470e6103ce2be849d045214ac14b851d0a22143c247853310660e4426b8b2107461d7c3e787eb0fda1eac3ec876f062606b413b8093026a1e8c39885ab01e515f6288822907221ca42f145118a5610be1e1848f08ee30641ff42298a5608a458b83890dba14ac1a583c50a26144430a42298a560f141a580a70afa0e241b882910a26131c28882290b2e26b42f8842e8afb029c2be852b078a139c2f1457d8a261434288857d0dd10ffe1f0853286b70d6c2e583fe8c3b05f45c045e595d629ac26d84d7047a07dc233452b8a1e1a2a25dc42915e503f6286850f049603f425d83e10dca2bac07e84bb07c2143c28686e507ca0f9c12584db107206f4031817b135512ee28784bb0a1a1b9407e85e509b6135c295899903ee2d3a2f2c50f0976143457786e4897703f412583e907d612ec4d4848f08ee09bc30e84b8897703f41f583e907a2092c289850d09761b9c35586e915be1792355c22f0d9d03f612589530d5603f412585390dd608740ba826e92a714342878a6b0dc903de23c851e815b03dc056449d893a2dea32fc3d10cbd25462f1825c92472f1402948f1878a2c52472c24309e122be04a88ae91c70e4c17a48af872603c2456c4f70a11225647588df087223c2429c3c90829213e23c8b0f162121361a580a4909708e4271484991c6141c473484792a62542421c84306650e961d2831f0bdd10ce1fd8432908b0c041978843941a011205ac0b506e9210629a83f68b2309642c8483f860e0cd241ec0270335194e29b84170ca61052190c1a30642246a41dc02d03351ff60bb808e8ff70d0425c47f98ff61ff409587f88c5b06ec31643c1878231422cdc3210b3510ce18080771306292220fc41f086520e6125823a815b02b408e4837864e12e2362c5350d8a14da41ac1dd0ac920c6144844a9057123c29944f189e20f544db482781c600f404280871245205e0418a5c8f3b08c407247238022003405b470d806a293a2ebc069008913360f986da83d711c438640ab812202aa0f3c1eb03ce23f21c1c09f0f1d0df61c3898b055e1e443ce83830712205c1be442189e61af21bec37d0d360a8c277834907a6175a1bec70505460df439183dd09d60d242eb437d8a1e088415184ef06921c1c1ee837d0baa1084266479d870e262c15583230e3f1e7434945d98bb21c7a40bc38705560c8c5be82ae816b02bc05a80148e8304a43a046538116194a1b5c3cd06d51a0e09486828fdf13cc47247e7860e2c323efc47715d91d8e02e87628fa70c245d1475585961d52393c4d10e4d1d36042874c8f93019c58445478432151a19ec38b0679182608186088f5711dc4fc462988f618a23cec3c516011e4623b88ac8edb) (q (ReplayFast.packedGroup 6 0x203c0408863002e01942e8865116e600e43288905062201ac486808d11fe078c04588c700ca152c32385e9025222ca328c90b00d62434203808d11fe078c02d805705962a5c155887b13161a3c21b82750726241c290830d05de16ee51985ba80d7022c463812f0102218c0438313011a23fc0f185d1120601ac2a7864d16e612a43a78ad103862732326c7c9101d191e2a685570a96023447f8087101e020443180170116231c03286470e522404022c045038a08dc47e464786220c344828b83120d174648582c3120a0c4404688ff03c6021c04088630116231c03282d70ba2158c2ab84a9006a0a6c4e681c30e2a222c1b682968ba3022c4638129025613364598423966a228a20ac0f9109d0ff659f8bed10810f061e48b38847f137c2f282330f5503ee07d806301fe06dc11f43b7876e0ff21d1c1dd042904fe03789dc82171f7c34440f3882a0f2c1da88530c8e03cc08586d518961932085c64710a60a5c323841b082a0f2c07982f1102e042a079c647082a0f2c28e8853083611f42118817074612bc0cc846f036603cc22e83c1027e1b821e0c0a9027e1942079c6470846106c4298817074603cc36a43a3852e042a079c41b082a147432384230ba20f2c1da885301e5042e2c7885881e7042c14980f30c9a0f040cc83a3095e06ec237410b852e11340858bfd102e07ac09f8b8f0999174642984150796149c42986f3082a0f0c37e8bb30ba22d9a293c6f301521972211c8530c8e108c100829711e5108e32384af0846113429387ea884710541e183cb0a3a106c0418a69007a07645f880d900160024122850909b6108a323c41b082a0f2c32383b505e2114c09f8c3b0e15191e257841507961474429841b03d60664227829f08de06140cd8027181e0baa317c27909861c44021462d8e36174a300c39307d9062623b81bb0432151c316865317ae07ac0168189133a18041908b9285eb07ac17a461b810625e230ac9e714fa12e2309c46f1441184618485648a5f172429746059032207c1ca87fe891b123422a45ab8cda0fda0d1cb1109be068a2c9ca85166d163e2208b508a8b0c04306452f856e0cc2291c01b00722d8c03788c88a2325944c6450b8282050c60944ff932a0d9a27dc0871471108e41880ff084513b602c8aa8899707cc28284fc898b192c29389b4897f2a5c5a88532897b0abc49b44bb92a223a2248c24303e911d656e81d888c7118c3f682bb057a2532237c6db0d71118618e87508327060c0c9442b88ea142c623439788ee20ca073c87f01cd0bee0dc871683270bec0c984b885db0a4c36142a980520a7200ac0b1002906f60de87d683d7004c60d41918322067a0dfc1bf0cf9059e01f84fb03d60aa410c8167098907ae17681eb1402184c2f68bab0d310bb601f82a9043213ec0b9891505da0e5c22a842b0922067a215c35d066e067a1cbc47b03760642154c19902e506fe0df8700807f10ac1cb84bd08de2dd436986950c761a1433382a90b1e270c110861b037600fa215c39705e21a54371863b18761a6421586730f2212340cc8a1b06ba12fc37f8691001a11842a2442b8d2e13b461d8699097e13044f989c30d2221f4110861103be25a4349845b15e2239434e43978da611dc25e887d072e0aa61548696872f270c3098593045a191c21542ed85520662111c2ed072d0656111819481fb137407e42f182e613ec11886d3097a21f4178883b110e10ae31d80a90d210656215819483cb16ac0f2421d83de148a10ac077104106f615c87cc82e705cc0de8629042a151a0b3c21d092a12ec0b38ae708a9087610c847b06ba1fec19c833b0d76144210ac24b036e28844e48add093220b41ae41bd837a05cc12585e5135e12f20dec173037a092c33084cb042a087456784eb895e14e2265c24b02f209ba0dec17309f611dc247824b085e29ac4cb822907ca0f9c0de89a90a5d05ce30a817303d707ac25e41738cf2132c0b9816b1442090c31783d70d290bc60dd872105e220ec004800d11e20bd426f8c3d16210bd60d1832105e9132e33c82190c0a13ac2858bc10996139c15083b509fd1a2e3458a20899713ac28584cb09ff13fc23886988c0b19e410c847b02f22884121860508fa12e43fd8339033d185630a867887eb19b41fa468b82c61a2a30ac219178105ce1e581730a8e28845b58243046e256430a467992262dd433c495190120ae4475494390fa12f2494cb27097924760698378922b05ac137491397b621f4606446996fe182a0c7c18f08d1244600780fe8b5316a45e8417780c605dc071484580da211207ec0fd08cd239e5ef8afd075920de1fa8ac3106d05ee12585e482cf059c0bd484380da210a178c721005e0bc2470c14900c504fe0b28177048903ae07580e7027e02ea43fcbe50106039243ec4750ccd21e60258c2c90b312b40f9485581b22c0a416c31b063214e21d2c425074914be24784b90d16115228bc82d0d5d117622e8baa86b711ec297853106b5116e0dd887908b512864c68ac0893f128424f806284b71254227825a873f11dc4e842018bb20e7a000c85510b200020d3c1a70a2e080243cc4d70f55185e30b853d083920fe234846b08520bd241dc72100560bc2419c24508d120c602e81c117e50eee1dd8b8080c3018461c428f89b2135c147461d80b6017c30e4829979a) (ReplayFast.packedGroup 6 0xc0c48582d3120910ce10888b3020203a44818047032e231c0e5830700d62424032880f0a46006c555854b0aa225c443185750b0a01fc0ab88ff07f209644ca890107260e0c07880951145084608080e91206011c0cb88c70396137c26d84e1060e01ac48480650f36084440785231556153c431807f00e223fc4258b8311fa241c1808834842304040748903032e231c183806b12120194042807b11fe218c32b828b0aba157c2a185c90fce243c316890104b20842074c047032e231c0e5806b12120194074880f010a01ec01488ff10c6242c5f48905060610cc24480d51116047400e828b0082155439485e91202078c2e9890e8913065c46380e9101e00a403d8863121610cc16f8085008e0c1c21d8383046a228c4598a1f0ca110ee47f88c7120209c432144338202041408488b311160db460841cb825a04ac480819d8706228a074c197006e06740e580e88133042404c41cb806e065c4638be9120a072c03f802f006e011c25483db830e066a0cec04700ae027c05d4197833a240c02d805916aa23fc02b8add10c6020c0cb419d80b6016402b8add10c6020c407804709b61384183806b12121e6c1ed88b315562f8408381c31116237c018819c87b7015c02c805b15ba218c5aa88ff0106203c183828b17c10e661c983988517011c26f84db09c21e6c0e2828a87332f2c483428b909623f2023c0471215065e407830717c2070c0e288df11fa00d40cb40998132222a13ac5411165011e02382e9060e1a22023c04510c6011c482880f00d62424181830700ca2d043e44215873e29ba0e5c863101e005c035890906060c1c03282f70ab216e42e1832f07f226541c9806500ae2edc02187d307310116022804700e2240c18382dd0d1101c603d880f120a0c1c032801b0072152c2a9854f0b9201ac484807d118e01fc47f8303060e01943cd8af7066a241c1fc81f7116604a43948071106a2404487828b11f906862978552808f011402d879b008d043e57b8906808f0b443ec8a96808b016c3cd80451216011c48282d10b1e0ac42898992808f2434023890700ae016402d806b12120fec4638add10c6020c407808911fe0c14183810f0386071446f88fd0ad22ba4487845703c6189c30783db0912171a087c05700b2016c035890907f6231c56e88630106203c182830700ca2fec51b404780d624241fd88c7011223fc02b805900b62b744318083101e0c1413d8047146e15542d283d305dd011e0358909060e019402c81c3038a237c47e8ae908ae043a022c06b121224341838045120a072c4318047118e020c044880f11fe005c0d089070d76082442241a18106203c04488ff04ea01ac4848305060e019419785c10952155c51b81c3038a191a05ec0bd1145011e0358909060e085413a806b12120c142df880f010a23fc0f081dd120223f40d085c10b6e155c023890704f6130c21d404780ca016423288df15d2070c11b8623008d0bde18382f684eb243c13a88ff010a203c04488c7060e01ac484860b0b860bde2a787c884eb01ac484830703c601e410a85c3118e153c041864c83970114482890d060e01ac484807f00fa23fc46382750396243c0f182148397241c03e88c700fe23fc03d880f00d62424486830708fa0bdc0e5890285ef15142e084330b6e077422e877e839701f4463807f11fe01ac484830703960e8c47e41cb805e01fc03d81cb095109d60358909060a0c1c032833500fa231c03589090b8616b4002807f11fe01ec407806b1212016c3cd81e103c60774480890f11fa119417b8275170a181c29684370b11011648680450b6a241c142867910c601fc2cd4679921a01142da8907050a16fc40780850b3723fc0f181dd121e166c47e45bf80d62424182830700ca2acc2df4623820a22ca2dfc3070f9116d60358909060a0c1c0d085c30b82153c2db85b511fe01fc042864d10c516d6035890903c2078c0ee8901121e23f42da858d120516d65e58395087708dc45941a1860e01ac4848065065d01160358909121a0c14022886300fe01f447f81a1118e01ac4848005800a16fa0d0c30700d616d4484404580d624244868305060e019402288a3027225da022c06b12122434182806500b6016433c88c701061e2421d8623034222cc480880f002e23fc18380650f9215342ab80448d77203c00b88ff00d62424182830700ca211419781c50b7e23f431181a1116608dc480467980d624244868305000a10ee183806b121201945244307860e242a1ccc88b0132241a183c43b056a163c21d805b121e0c1c56d8902860f19e4486806b12120c1c03282bd101e01ec0418863118e19441fd83988cf301ac4848307087601945f48903057a203c06d808500f6032c46388ff10c6228c32881e3025627aa21dc06b121201944068905010a01ec041830311fe218c46386510aae10ec48781e30cf110ee04288ff00d624241818083118e01ec43186510aaa1ca4480855f0b9216942ab80650876243435d89070fa60e4c1f983f913011aee04288ff0106231c394890100ca1e6c14588fd03ba19e62b1812b0ce7032c451443b80f6218c03589090106231c328855f0b920c0c0328a5285171194119828b08762e32328cbb701aa222a035c06b095a243a04cc101020a22cc04c8bb88c8f15a447e45d186f60304451406b810e))))) (q (q (q (ReplayFast.packedGroup 6 0xfe448488c700ce203c00f89070716262a033c2d3131619cc4848907060201dc1fc8017111604ac54f886314d204045da85e6803f2d8c512854480372ca439140179216034405e80171446240a00bc01b01aa203c0868863002e019c1fc807f1212104c2068407118e24340978095120e0c2c13c810f116604d4396801f0b7a157c08d856a803f241c00f879b05de0e4c2a081471202096425a88fe826b019c00b812f0b0215fc2ab89610237175c1048113896e23fa087c1050c5d025606880bd131501fe05e80d101aa203c03f830101290436020801f154d034606a880f120a0344484880d060601fc4818073003e006c1fc804115b2218c55987c881a3006c203890d0ba2241205ec38b003501fe00d83f90111007e3cd801b003e218c020802b1245007e00d8101003e240c03f880f017a231c0878909021a0342087c01f1206242c1b682d7052d04361e5841d16f22fa440640bd80fe040408688b3017a043c40780670aaa2d1a087c575168501fe06a890a80f3243c0f188fe803f006c485807f1146035400f810107f2203c55589090826231c0958079153903be3e48067151d03a625b84a880ff0304485401b80fe006c171890a80ff01fc48540d180ee1f242a68557168d026640780058c1604bc2e185c5000a153c2c287c90e5a218c10588df13de23fa044cb630aa61724306407f803601fc168890480ff006c16e80d1118e242406a880f00ee006c15a890316c6154c2e483308037242c00d80d1118d006e00d8041121601fc39180c111460224546890506f60d9c486408992160354407809912062424044890312122d8c2a985c900de0cc4482898b021d006e48580d5101e03a404c89030202006c48480ef1556218a077c1510082044c08d401b82a203a4485804101aa203c03780ef0036046e08d84931505006e04c890312160354407801b0202010443180430ab2153c3e48a8716e503be3cd8115096103a6485807f0721026614b807f80fe242a04ac98b120d022615e80d5101d01fe1c3836d120601fc48483550112241406a898b101e241c15e801b16c609e414a408986da240c03f890906aa0adc13b80d5101e006c14a8b6280ff010449e8a8706ce241448685d1121501e60e1819911bd01c6161890480d701b45fd8042808f031c45140418082218c03f88ff00e2243403c88c700d6242418383a311fa0104431807f11fe01c44868079118e04bc035890907f60c1402380650466240412c89da808301c44868079118e04bc035890907f60c141838065065e17142c281570112222c03c88c70082015c080810504e90226035890900e2243403c88c707f60c141838065003a0424589804280f301c4486805b00ae016456e808910c623fc03c888b012a15e404c828b116604d4083809301dd026604a855900ae016402d8add10c6020c51b880e812b015c02c805b15ba218c04182f7101d01e6023807907b6020c04484a880f3022404180e880830e4c0208079116602544318105020e231c445808301120264074c031095102660238393008201e4459809510c6041c445809b00e227dc540409580e2011c1c9807913ee22cc020810100fa231c081888b0136045a03cc06b121201c44868305008e08d44808239027623f403c886300f601fc03e880f11fe231c5a583fb04b216143964079808e08d4480823911fa01c4486813b00d62424182806500f223fc042880f05ee1d5a03cc047047223f411a890103ce01c4486813b00d6242403281c500f2203c04188c707f602543bc407980d62424038890d060a019400b8a54808301ac4848071121a0c14032807910c6026446380830112203c47f890b01d2031c4518041163604e44594041802e15cc2ad80550412010209cc08911fe020c40783070516285a074c071121a04d409c84cc813301c4486812f00d624241fd806502ae0256038890d00d62424183846880f301ac4848071121a0c14023807f00fa23fc46380790706240412c81590e5215fa03cc06b121201c4486807d118e0fec03f88ff00f6203c183806500b6228c2f385830b0e153c1bd85c90a46241403c890314fe11044874071808e0c1c035890900ca065c46381cb01d2240c138880f0a46006c2a5854d0aa215d42ab8585073222cc038865712e2055c43183f900fe265447f839304b203c44808095033901c60748903060e01ac0cb8271101e148c2a985c90aa2161402388c703962424032809910c601fc47f8071132a0fe403c815b121e096443b890080e302644318197118e0e6445981031116011c04d80e9120609c4038830700d6203c291854b0b4a084448483931796241c142811706fa1c4a1ccc0e912060c1c035819704e2203c291854b0b4a0844023890900ae028c07f8bff073102660748903060e01ac0cb8271101e148c2a585a50422231c023890900ae041404c88b3120e028c07f8393179509c610880e9032e231c023805700f6218c1388105021222cc44580a301fe009405b80d50e2509c6074890300d6242403d8863010a23fc0238197118e072c18386570aaa157c2ba85c90fce243c1388383046a21dc45188af116509c60428211032e0c1c01d843a842303a44818197118e0c1c0358909020208444598433010a01ec47f8863003e195c2af85c90fce243c316890104e209640f086bf13da) (ReplayFast.packedGroup 6 0x244011804712120fec03b8005120e0c2c09783330b8615c405c401f8072008c00e8863008e24241fd8005120e007c3af4039808e008c48483fb000a241c01c890500da240c00f880f05a6242a036c039120a0ad4011801d10c6011c48483fb025e005c44580410592203c0368094807300e448182dd121500e60028907008e008c48483fb003e03ba011c047025e001448380171116008c481802100e2242c04482b505ca0b2c407890500de00e42a786108113011c097801711160264044886307a62a7a044c023008e02f4482809301122dca049c071002e222c01189030042011c0978005120e024c308854f01e1026600289070046240c13c804706162afc04c40f1807203be03f880e817b01043cd8a8d001a2cec543821700a102660388005120e011c185812f0126158a03fc089008d01e6065890a80e312dc25680788047054400b802305b60382011c02305b6203c03888b300de01fc0028907008e0c2c09782c3120a0a9c04c813f13fa0f5c2f084ad0916243a04cc1450082076c031831b121e078c0894071901e01bc00b888b00fe00144838047061604bc1ca86090ae615d402a857f02aa082c089402380fe242c04c88b300e205140118005120e011c185812f002e222c020801900de00e42a5855113c216944c1858503b6055c031831b062e243c482827b16160f4c24082f280e301c402340999216011c0028907002e222c1ca8683101e032c038c8a306f601c204ac0190b5e27d4601407f802e222c08081090eda218a036c10115b1011e485890d008e01b403f8099003a02544064099921a01b402089fe812b1674431407f80fe243200ec0171116042400e409380d201bc3af886280ff1a24036c2dd05c6240c0238905121201dc174880f00a706845b1404782a20014483804117d2240c023890900ee014c15a82d3101e2d8c033c5530b922bda029c041002e011c5f4832305560a1c029837700cd014e54b844d00a501ae32f83ec80a70c8c1558287001a010400b804717d20e444788b2507de01440a4886308920072023c323080e28a2002c0171116242c02388c7000a218c084801d0f2e00144318047118e005c4458109003a025448540238196203a002c047118e01ac481806d121201dc002831d063e241448680ef056e04bc1fd8157020229a404c4005800a01b44848047118e242c00b888b017a008c482897513162e0c1c982d311661a0c4074023800a011c48580170f36014c4078a690d42008c200811f01ee0e9c4c8402380a6203c35081c314d20404011806d12120c0c0028047118e01dc00b888b03ee22cc08f809302520f1c1f782f9029e24044ef88fd08ca2d6c48788ff03de1642029c06d121201ac4818005008e231c00b888b16c6152c2ba805307f207dc53c88b280a701b4484806b12062d8c2a885850606001402388c700ee005c445804100fe018c0ed80f111660e9c47a83f705f20034146849f1236014a078c129020604fa002c047118e01b4484807700d6240c486812f07f603bc0ab810114d2203c15e800481df01ac481890b0b06153c5b1880f01de10fc48240ef80d6240c2c1854f16c6203c044890c817b01ac48182b5056e262c482406d808e231c48587970129011e48580bd12162424036890b008e0c0c485806b120603a44078b630a9e01cc020837b121a10240fb81f91166076c098856481d3036c485406d920a0b444c5406b9216005c445806b10c60434482806d003a042408388c71166031c451837b03022432036c90b021a0c5416b80e880d7242c16e873c80870f2414b401d921603bc484806d002e222c00e806b120a0b4c4c589070602010c2aa855f0b4a172419980f101b62fa446383fb121903c61fc82d31316241c484890317960e4c078890d07f6036c46340f1952e0c8c1ec83ee80d7242400b888b003a0c0c0788903056e01aa078c0ef00820b7c5f240ef802e222c00e880f01e203ba086c2c5131503c6484880f1556240c036879b056a2034099827d0df62d1c2af85c906660fe44e78445087a113413e839106c20df427140e9812a18c446340bd862a0b8c3184095920a0c54020879b012a03a440782e5145a0d0c48680bd10c6008c0298bc514d103a604a8905002e222c03780e90aa2161407881010212218c4fd83a7121a0dec21140f1862a010407882e3068503c61fc840702ae04bc48640e980de005c4458019006e00e45b9827f07e20ea456480e8812b054400b888b1166024c0818129012a203c00c806f021e160c2c0854f0aee00e4078810d16e5043e0a88095101e01bc00b888b003222cc0948103062a01040ab83f906860ad401c854f021d02564598315002e01041728343081a02544318023023e0142087c017111615e453c410d87260fc2068c07514a102f61fc80bd118e104c48540bd861e005c4458041025e01a408489dd03b627940a2837b1145025600b888b07f2242c20988c70e8216042bb8a7881130dec339890a80cf010403387471212019c13e82c71316241c1558323121a2f2448782ff139e10dc4078073002e222c00c83f90e1a08744c089010b82155c254808910c600bc14e4089802e222c4218bb703862ae4463407f802e222c0a681430292228c46388b30206179a033c90b12060fe4484806708122434182808901b6203a033c90b1206)) (q (ReplayFast.packedGroup 6 0xa5c3c5814509ca139c5ba8200828b05141338191000e0ad40b84191800e0642133c00703320ba43c9414584f2099c13484d50f0e05140cc417183320994397877101ae03340b8428589ca09ea13fc4d50cda1f1213dc18d095509e600384e5046209960cc8786832306643c941718ec217e43a94023978a13440038bc100460bd20b3c191084a0c82090c18d04ca059c36b83cb00ee1b4c2478aeb08ee14cc41f83e7046e0ff40b881210ff50996178819900ee059c3698aeb0dae123c29983e701d208a402c8b3e82cf09940b381c100ee17f443e85dd098109ce1c582ea84cb13d413641c1831a17f20b3c4d709b6059a0bcc1270d4d059e578852d1235049e12589c902ea14341258127049605d40b581791392059c13284db107226643b180ff00c6003c41682730381099612586490a6a14040a6416784ca092c0b38aea84cb09941348aeb073e29ac093898484eb268428142738dd60d720edc24b15ca2e640ed86f8820b200408287f284e3163c25c412d8b3a18a2068c12d03c203442c2805484db1b4c34d426b84ca038a127c3270a620692116c3e507f9089e1c4803884230a9c47b420b8a16093c51042098a0e162a0fdc50b07ce141c20d41f98b3a0102028c2b500a219a41f381ee80a30ad402884ff03df12b4377405188f613d427286d7071a2dbc2ef8bc5068212dc25689b50dde2cfc00f840303de07442ce861700a21cc400141ef97ae185442e878f01c5079e11685150b2e17c459941db93922e620e2c783038a1e120e5c4dd089505ce0af883c824f049c13784eb07d20fac4d4412789b608f427a816702ea058c27c86eb0a72033c06e8b1702d609a406c84cf07420a840cc817300fe149c0934167839601dc135826d09ea059c35881db096617ea0e5c26b04da129c0e583d10a72126436741db8d46076c0b5852683b7271411641cb89ea1a6c13681510d2a198c39241c7863223820c7c1ad031e06a20d8c8c1116a10e445e41a1862a02042298342833b2194439843910d9065e1c68038832311e40dd8190831b063401f83cd09ce24a20c6c18d16ea199c12086d2831b1a745ba86670da600fc0118b9f04421a441cd8692830f055c57d41818bee074a0afca1d03b1056e23d82190c25056617d825c82af057c137415586f200a42ca414d8286261a0a3c187030a30f44ce41359522114454d40c391ee23cc15b88f881731d140ec407f835a063403f4039845e00e2020c1d9004e1d1201cc50909b202e4020813908a604d401c88ad12fa051c06181990d2a0534215869c829b25f4332866f054e0f5c47b8a9711f5051e284804109b202e409c8c3b0d31051613581c7047504ee4ae8955057220ba09ac50909b2010405c8139007222b44be813508561ada09cc3b506e20ef209ac041115a25f435b86ad0cd6030c35a8bab0bd625a42488528818706242b040b98172066447740b98172114c14b40b98186114c58f8b0706de03aa020c179026a0eec05c897d008104d60bc841b096e09ca061cacb0c3609ca03fc64b047501061e1826d04e616a40204039814e04d428484d908a60dd4583807f01d6030c01c41358d22114c14b84530d120a4c4974039807209b2099c5f1083d04c65ac86c482572a8c137412988e21c0a093c8850fea06bc441411f88822a44377411b80ae2f92089c5b10b99043e23d8198821b24844094071881e01c2081c5ed099103e60bd825c81ef134c28940d1825a0342078c4ef115503be03b81fa803f022c00f40e987ce0d6a073c2e10eb502f61e188e681730e3420e841707760b9c4bf86ab0012301204cc4ad09fe14ca04ac369052d024e448850711310226106861f036101fe4e38389045e039c26c837480ef0f0c22f807f011201dc354408980fe022424c812680ff10bc1f083c300fe0ffa044c42f07c20f0c29b807f89b213a41d540798a6e0e0c271407786821baa039ca3b147a12e2038c411080a03cc25c406d88f603e41e382a113661354003870f187e26943748a3f10f212e2033c47d08b9013e01a829b070a0a7a020c453007a002401280398f1e0392011c3c70829007659985f50b32089c2638430802f0b1c4e740059216007415a8023101e005c002890705960b144848039120500760208909002e007446387551215010602089030046203c023c2bd0d110106485801704fa0aac5e489cf003a231c063801706462434011880f05862424039890f05fe10dc45180470082087448084a9046e00d455b40478046203c039890f000a23f45b881e9090e2e1a020c90f002e0c8c4868023101e01cc21b801d118e010410e89008083099c5be8060802f00744638017018e242a00bc0170047007407488c680330c9c29884a4802f203c4518005120e2414184801d118e0dec486890b0286102400b880d054e261456183930a4212b403887d30b76243a00bc017111600640028907120a0c24011890900e6305a01ccb6300e6019a011c01d118e0104171801f88160d9a00ec047004624241fd8077000a241c185812f14e6008c00e8863003e240c01c804712120fec03b8005120e0c2c097806d1146022403c867f121e078c0f488ff11fa013c0808bba80f3008c482807f00f2203203fc54f0046242403b8017111601fc2a4880e8113008c023890907f601dc00289070b862602036c0171116) (q (ReplayFast.packedGroup 6 0x71e1e58a6909ea1044040853d080614dc3778a7b000507161c6817100ee13d429583e707ca140456e8063010210720dec4530d11054e28e81d881e703cc37740438086107207bc34d084e054a00dc6ef07ca1dbc08f8447141203dc00d418180720bac53380bb0e96000a003c007030101e60038078836b001c26541ad800e14420d3c0070941069600384fc8323001c4c94189800e31220c1c007172d05c60038bc482db001c1444163800e178a0a9c0070af504fe0038b22825f001c315412b800e2b52091c007042d0486003829881f7001c0e740f1800e189206fc0070a3d035e00384e2819b002c006842c817f05d40b1819f01f502f6333863b02a61a52039cb9d0d2501be2c5868880d71c742708389079a05b459685a30b55015600381890541014e0038122808b0a4c344403b8542001e022800713ce01143c380df0f25001e01d80070a3212e201dc04500a6015406480df00760b543eb876b06f61fa201dc04500a6034c06c8055008a00ec02980c901be001c272812b0f390156029804501be2e543c9405380a6081c0224053895a014c2c787be80a71f043448bf7056e1ef2022c4d500e608f40298055008a0cec19f831900e6001c28d84d1099e139428c84d3029e06942b38b3f07de0e5c1d88c43002608c43298264808b01cc02980070a36146426984b9008a0ec405f404580a6001c28c84b9064e035c05e849b07d6018c022800700de13940ba80cc808b001c02a80bd0a3212e40298531064e035c1f5849b00c601bc03584d509ca023c137873f05d6300411887b1035e011205ec0070a3212e402a8053017a093c19e8aa2817b02f402980070a3212e419383d109ca29b441b826f046209fa05ec055067a014c06b83e3000e146425c805500d601cc2698245017a09ca06bc053000e146425c80bf864e015428d80bf07da29c423940bf80a6001c28c84b900e61354298823c80e7014c05f83a7063e052402a80070a3207dc039833b073e0be205fc06f0322015405f80d700a6052426780f106320cfc19d84ad0ada14d456140f1943601ac02a8053000e146425c82eb064e2fb4047821509ca09b206bc4e7171601bc0c840bf80a60154268844f09aa146423680bf003208ea05fc05302920154037800709ca146425c833f038e081405f824d019b300411881c90f6102fe02a80070a3212e419d8ac300a501be273805500de0cec19f80530632001c26784e50a3202fc090825b034e06b4005818303a625ac0b88676817f01bc02a833b00a60c6426a83f480df015428c844f084101ae02a82cd000e146425c8269065207ac0c8405580d61ce402984e709ca02fc39a868917ee1ccc15b80550e6d01ae029806f00d602fc54987cc817f014c0038519160a101c138406b80de014c00384e509ce02fc03580550f6d01ae037806b017f001c28c827080d7139c27286890bb20484029806f019a0c8c28d84d31316101c035406f8d12014c1e884e509ce0a5c0de806f057a0ae42ec87d5080e0ef413a882280df1a242738297037a014c272827900ab101c1c8405389ce02fc142868900aa014c14b81bc80a701bc02a80bf00a6033651581af0f4101be02a80070f6d015614284e7052e014c109828501ba071405f80cd050e015434480070eea0ae43bd84e508aa111c3b94055895a1a2415c84e509ce176402a812f06720d041fc806f0fba078c18980d7027e1d643c68101021229d43a4406f89ca1a2427385d900de0c4c18587e3040606bc3d3406f835e01bc0f181dd0f4e0a2c3d7406f825e0fe409f810101e20bc202ac12f00de0fe400384e50f6612b43dd831303d201542c281b508aa2ef421b821c83d3001c3dd8b6503d21e643d4828b888e06b2143c2851609033627284e70722033419c80f10f1503363e380cd06f61d920e2c285017e001c3dc84e5035e11543d28447038a1f6a142c05305c6133c1438053067612b429987e90fae0a141bd876a850b146c2698b35075a0a12143c2cd00a5084e029821305c61f0a109c0070f6202fc02984e70d120a5c3de82b90f7e28ac0e4c1af00090716273868905720a5c3e840bf8e721cec109872b00a602fc16581c4817f1cac05f81c586f61cd205fc4e709ca0a5c39982010d120cac151850317520afa029c1c5000e072414387b5017e1da43b582d105ba1d9c0298764817f0a1c0e482b5017e0b7406680c70f7a1f143e087770efa2d8a05fc007050e1ed40e482b50fca1f0c3f48305018a02fc604875d066a28942a44287838a1cac109c2130e7107260e280070a3212e428d84e509ce163c0e4872b0e720ee41c841c98d12146c27284e703920e4420c80c70ed20aec3b342798f8e1f2c15d873284cf110422a41c5800e146425c81c503d609a452682670e761ee40d787a484cf0dec1334269864a2a22133c0070f661cd40d7879e838b001c28c84b903220ca43ca837b0f1906d6097872c8323064439781af0f010646003878482e3001c0e28742828b022c5bb40f183d60aaa003c4af028a139422a8145099e14640038171074a03c20b8c145096e111c3a68171028a1a2427387370e6a0adc5ae4171828a06444c584e508aa001c3c880f182e2051434484e509ce19c433b80f10ce906460a2868909ce12dc0c88297175d064625b81450d12139c15d81b482e3070c0cc814509ce) (ReplayFast.packedGroup 6 0xec23d8041095a02042998b5f03b20e7411981eb034d00b601d801b012a0f3c38780410caa11ec098846f005a041404d81450a7e114c0f5829f0ede1a24104810a805b11ec01d801b012a0f3c387813108de06cc03e8655008214d429b84ad029a1c6401181d903d60a7c01682b300aa06f204ac47b003617ec08280950416127204ac01b08f617ec082845301321a24020876f007603bc257821b0a6a094c0be80a3012a019c534803d0712009442b863a812b2c1c04a836f17ca02ec07440ef803611ec2fd810508a6026434480410ede00ec0fc84b901de015c57a8055017e03c4119865281e30d8c078842d0d1903be00d847b0bf6114c04c84b9093200ec0fc868900821dbc32a80a500c6050c0a58055012a0dbc074c0030a110376468850711b102fe2298a84814b14cc29b82530dd5028e07f80a50146269c06b40798d1200f4033407180aa12e2033c20901390156104885880831134082401b80360412016c0e908f6019c25c401988f61862000c001043211ec00c8a2100e2037a00cc0190082047c000817108f6062410c805500f2151c0ea802d03362f5c0a34079843211ec25c847d003206cc357848d01d1015600083390682067a000c0010032086448a8041023e01e4349868908aa01540b380e880ab2ff42f985cf06b20432000c01901da010410c847b052e00041c880be8003010400c811f00aa03a45fe85f30b660cac14b86890432000451081f502b605d406e8a8703161f3c1604001895a006422a804108f6037c1e7821900021ae41b38681031608dc1d984d906a2072a000c0410032047c14b821908f6020404581d50c52057c11b8ad7000203ba076c47b017a04b205fc4b904ce0272020c6f703be006410c847b008202fc25c8455092a110401d83f303f20924344827b08c60da408b40bf8082090c0ef86930032086423d832b01da00ec12480f303f203dc040808b0c52057c5eb8ad7077e02ec05f80e281ef086400c847b03be0bf4020805501da00ec0fc80f301d205bc12382490656090c3498343150e1ae418d845503720efc05f811701ee136426e825e822f0dbc58380bb04d603aa07bc0b5051e03da076c1df003213fc5be8454817f0edc1b540418dce07d451082fd03be006410c847b0076056c0dc81f90316115405f80dd092e0d7402081eb17ae045c07f89b90169010610c87ea8033006402a80e8804701ec0204019803208641ae8337067e067c011891502b5008e19f8337033e06dc3454019843204bc22b844f00322e641d7401988ae113c08c812f02420064566824308fa008c31086350dba1264079812300f21a4c27880ec8247086423d8122825f11f423d821902d605d4091c6b903661172090ca2102ea07d4510847b0432115c227811908fa0484192816b0d7206cc06e80d90a2d0486510821908f604840c3812f01be07f44b641218d72049c52f4119843211ec19b833f0dba288408c846f036e076c52f411981be055c08c86f912d9008e0118708823f008c100410d80461bca082c0230d3503ee01186ca81e7008c38240ef80461972076c0230d7903a6011870a81a30d2c349407580ea034205ec59d14fa05ca04fc0bd0d0900fe10d83808047250c369818d004600fa04dc14116b211d204bc8db12bd02261a487ef0a4a18cc07685db0446068a03ec24b024e288203cc47b030501de23b81230bc9010e498892b072a22da00dc38d09ea00e44be801b00ee0044140828300860b6c03e808907960f24201874b00f2000a044c4f50b9501f60448043808613d407984050b95010e03b801112fa00e400d81fb01760d5c1ef874b00060b8402140778036114c04b804300ee25f422184af00fa03643f54097895a01de229801b052e006c34485ff003625f41e488550dde0f9c04b807700fa18dc20587e080ef006c2c6827d026a1bba00dc453003601dc25689b480ef01dc0f7801a80ef006c27a840303ca01dc00d84b700fa07fc3f54089881607ba00dc07712fa07ec0798357013a0f9409a858f002226d400d80bb04a205da03bc97d007201dc27a803701360b542ce80d301b2163c25f89b50946047c0b6800d04a208d44bf816110ae022204dc4f50136021c25689b50dde195452b409b88a6026a044c6390112191204dc07d01861a2203ec19900ef01f41c6803912fa027c03b81c701f501de07780e90dde26d40a7807d071a2f5c05d81eb026a01dc04f8985096e275c04d85211312045c2298689021a041401880e2820b1a243d1813b17ae0fe40cd818502e203fc0d787f103da1fe4090818113fa27742f08a35020906061868311104904864018807041e201208bc2d9148103a6256809f813e01f40f5813504d21bba04fc09b00fa0e3404e81bd056a164a04ec1f305d61a2204dc07d071a25f403b84f501b2009c4f3841d079206b40cd407d80fa13d41c6897d096e07ec36b8a4280fb13d403e81d102a6026c04e838d0af9027603b83e70459026e03e8153071a13ec1a087fd00fb0e344be8039038a14740e981c703f601f40e783e501e501f61c6803912fa07140e381fb079601dc02c807d01d2026c04e80bb013e08f204dc1c507960f24534838d089a00e44be81c700fa012404d80e281d303a420d409b883625f40fd8a6909ea045c391809b1536060434481210369073e0318b3f1589)))) (q (q (ReplayFast.packedGroup 6 0x4244ab882700c601d2051c94f1126252c48f88d710d20236181810900e9022e4a3894900aa251202cc0d301450136045801300820164005808d009a0664057c1ab0fd5023600080a08117016c0098041055a023405740838026016c155808b010602be542809c805700ac34340ad81ba0412055c0bf0209006600c8104814f0684082404f809e0412052c02b086901860158060814725f408240a18056049204fc02b12dd026e2828104812f00ac12a40958056087a049c5070209023e284810480ff0e3c082407d81260412038c039052d009e0df81588043000c068808f00d500160828453000a009c49a40058056041449f898b00fe001447683890042016c1928a5d10361c3449681af123207c4259845908d609843784027820a23b4010805b14ba24fc1c482a3163a01f2010c10511da24fc1c48b1d03d6066449682ab038624d40378277019603542ce80db004e229c448886711a6066c04880210e2a05fc038407f820a23b4226810f0325013636681b9047500e61c48104806b0e34082402b820a08bc015402f806a23a2015c10508a60104015802f0072066458e80ed0432205440881c9122d00e60828453005e00ac14b88e8805f0414229804100720114017803501b603542ce80cb1186221c42f80ab113d00d61488809006a011c3d688ec805f04140cb802b0dda0ef40008199005e1a92021c04506bd005600a8104806b23ac474804d101100ce1e983dd0e0d00be5b581f502a2090c597402b844e0412004c0090085008e157806e8013181402680948007041422981050a3a00ac011850909b2000c004829b06de2c1c0f580e701d5008e08280230792000430080330056141401780090b260f4c47d402f820a11341e683c9007213841b18365034a00d404e809b0d8200ba01ac10506c6008c1e480010c02005406c83d3108e256c02a896280670f2434a402f8142038a015c87d0046143c1da843080130dc41ba8b910006002429e851d096e02e2004c10506e22ca41ba8b91001200bc22981050a1213dc26d802312fa00e40158a5d00ae04940578a0b047900be082800906ea141409f4009820a00941b8851d17222ca4001800909ee1414015897b03f100ae0828039013a18741584009820a00941ba850901a60274004819103490026082802506ea0dc428480d3013a163c4c580031722147441480230a1e029c59481390442137c23380cf046608e44da8601131e0024094402588a60412001c10508a60414327800d00060dd4012802b089a0aba001c105089a000a004c09711f60e544584003820a00d4327802f02a600a4004800d076a0f241e6802306de00cc28482910072273c5ec8001095e180403f8003010218ec05180a507aa027a052c60107ba1ab40d8819d020e226a051c6b30c020f4c04fc89b117e041c438407f818a02ec59a805f10ae238c03f4033820a1414075402b806600c4015809d096e054a04dc3630cd2027204cc05d137501b603686050096025649c88b9072a24ca03bc0771119023e2ff8370810304f4505407f8456068c32d407d925a206c0268934807f105c2d1803e80db01b449d407980be016c23040778fee013444740718a761552036c941072a22ea035c0d100460dca033c31511c5018e152868880ab0adc3444051865a1a22026c2b90d11012e15d868880930a9c344403f87260fda016c3c70d25008e1e28692803302cc03540158656000416d844d059e12b4173897f13ce002c0068025003200e400a83c10b4e02d433484e1109a25ba00ac32b05b6005422682cf095a12dc17389e712fe002c00c86890422212401c8023052623ca011c6c3041a19ea00cc1a90d1200dc2838389071a22541de869f133e0a4c0894015896e0b9c4f3859d02a600ea000c00104ae00b400a806d020a2c7c23d84f50caa006c2f784530d12014400c86ef18420294257815d004600fa00cc02d003617bc08284530d120054000825700da014427a824108f60a5c32a8041009200640b4815d14ca0c8c03c8009001a03341a980d70466075c05e8066809300b400a81050036114c2f7829700820134025876f00f10066016801b0bde04142298689002a000412b806d00a2090427a8041015a006400680b1019a047407a835315ea08d406b4019805a041400a801b0bde114c14b80410d12006410d803d0ede019a00ac10509ea19540168041098a000412b801b0332097423b848f00ee20ac11f819513e203f406b8229085208dc024839f143226c405680150239012608284f508a6006c04c4001809203ec016801b000203e2024c02d0036012436f804908f600b40c1869305fa114c344804100361b0c176845b0d8e0d1c1ac86030b9a04cc36840498332114c34484f5005a010400d807f01f209742f786550bca123c41582970ede0154364402d805a199c01680490036187c2cf809e80ab225428380551532030a02ac4bb0a0e04ec3d1843911ed0126016801b02f6092c3308179024e2e6425784b301be14d429c83a109b605244888262805b00b400d8240805b006c0e08655007611ec00d8095079e1c3c03e802d00aa14d429b84ad095e0fac1d08063047a008c0478225009202ec05b800301c1015601d801b012a0f3c387865508f60104129810500c6290c22980230d121dbc14b80710e1e094c521865500c6) (ReplayFast.packedGroup 5 0x5541bc800b17c90016012847f0d32005c002800302c50016290847d000e11f421b8005003e11dc0c78037002e1fac25b8008800f001c0cc401f886e009423f801e800b009421b847f000a007e34c8477004d0016002847f0a421a640cc847d000d00162418485004a00a4011801f000a16740248889118a2284430809100d2216a014c0491015009e158872700f1001e23b837f123606ec013806109ba137c26b86e5000d009e5e0837f123606ec05284df17e5001606480048047034c002401f81b2001200dc09b0009005e0498004802b033c0024009852e0022008c0050072000c170891c801f00e40018373069e0de40358b350102213408d80e280130014049809c800b003c03f8041000a003c06580c7018200d401c8011001200540398044802b0a5c03b4009808200140078b35018e0304065803500720044000860100120474022804c8013002400a806e8013029c14b8008802b1cf40364011855e0ac4008805f01750036016803a800b0104007807f0036011c002800f001a06640f5847b0076013c00a801700de2e3c25c4017805a003c0278001003613b43348abd00ce025c013867d0062038400f811100110056016800f009e086c0118abd0d020d9c0048111022a0382006c00f00e20014017800e800b003c01c801b008e01fc06a80db052e000400286ed001a021405086d9002e00aa006c00f0072006c023807f01aa036c14b80050dda297436c88e8800b00540008029007a00341578015000a00040398601006624e402a893080530014028810100b60214050868f0562232c0148073006601d446a4047801e00e400d8047009601361de80430d21012e02380410036011600086910096011405481030c7a19042ea804909e60d12025c0a90c7d011e03f800e8053249402a8926803700d4007c041004a011c00d84ad0b1e001449b800f00aa24bc4bc80290016066c4774047804a12dc002800f010a2f9c01e892f001a015425e401b8036005425c810f11dd006e2d08bd511dd005e492891704b2233a007c01b001e005c49b401b925e011c40e400f80962072005c01300b60194041804d010e021403d800100820ab4050800b01a6032400782a90116018c046807c801f013400580d3000602ac1bc400b811e13640058003150a0dc2005c083001e015c05d80e5001e015c041804d010e004c00586cd003602dc02c80a1004d006e00d841d1662027a013c0130016009a046c0a310ea2144454808d1149028e051886b0ade225a051c055052e028a03ec0ad119a220444e830303c204dc0e64063809a021c04188dd009a01ec043886f009a021c03e800b0106)) (q (ReplayFast.packedGroup 2 0x1a3c04c809502561faa009c6590e3d002e0cc80170002002a007c009002e000c01d8199000201ac005c601006623ea004c0010032002400a81650dea003c270809e8013005c001803b0002066402083df096e0024010803f00ba02ba004c3df096e010400981a9002e000c01d81990fd5001e01c80030046) (q (ReplayFast.packedGroup 1 0x14c1de8695003a30ec43e869901120032003c1e7004a010a001c0030022001a001c025002e000c00d8001008200ec0cc8009001e002c06883710026) (ReplayFast.packedGroup 0 0x20869700061a4400380a90c76000434e8003000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19232 : (runProg 6 (evenMask 217) (s19232,get4 s19232 0) p19232).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h27 h28 h30 h38 h44 h64 h76 h84 h90 h91 h93 h94 h102 h107 h114 h116 h120 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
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
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4325 u27 27) u38 38) u91 91) u102 102)
  have u67 := (R (R (R (R Z4326 u27 27) u38 38) u91 91) u102 102)
  have u5 := (R (R (R (R Z4327 u27 27) u38 38) u91 91) u102 102)
  have u69 := (R (R (R (R Z4328 u27 27) u38 38) u91 91) u102 102)
  have u20 := (R (R (R (R (R Z5091 u27 27) u38 38) u84 84) u91 91) u102 102)
  have u26 := (R (R (R (R (R Z5316 u27 27) u38 38) u90 90) u91 91) u102 102)
  have u43 := (R (R (R (R (R Z5455 u27 27) u38 38) u91 91) u102 102) u107 107)
  have u50 := (R (R (R (R (R Z5458 u27 27) u38 38) u91 91) u102 102) u114 114)
  have u18 := (R u50 (R u26 (R u20 Z879 20) 26) 50)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s19232 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6772,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1174 71),Z2481,Z3821⟩,⟨⟨(R u71 Z364 71),(R Z7078 u44 44),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1694 65),Z2838,Z5308⟩,⟨⟨Z652,(R Z7588 u28 28),Z652,Z652⟩,(R u7 Z1981 7),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5733 u38 38) u102 102)⟩,⟨(R u1 Z823 1),Z2280,Z3470,(R Z6350 u18 18)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6859 u44 44),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1235,(R u57 (R u50 Z2512 50) 57),Z3873⟩,⟨⟨(R u65 Z428 65),(R Z7208 u18 18),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1764 u102 102) u114 114),Z2866,(R (R Z5469 u27 27) u91 91)⟩,⟨⟨(R Z702 u94 94),(R Z7714 u44 44),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u71 Z2019 71),Z3211,Z5848⟩,⟨(R (R Z943 u3 3) u27 27),Z2325,Z3616,(R Z6434 u44 44)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6892,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u116 Z2645 116),(R (R Z4965 u27 27) u91 91)⟩,⟨⟨(R u76 Z576 76),Z7396,(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R Z1844 u44 44) u52 52),(R u57 Z2941 57),Z5588⟩,⟨⟨(R u71 Z739 71),(R Z7760 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u120 Z2076 120),Z3324,Z6042⟩,⟨(R Z1072 u69 69),(R u62 Z2367 62),Z3690,(R Z6550 u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6952 u18 18),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2745,Z5034⟩,⟨⟨(R u76 Z593 76),(R (R Z7497 u18 18) u44 44),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u116 Z1860 116),(R u121 Z2963 121),Z5668⟩,⟨⟨Z788,(R Z7837 u44 44),Z788,Z788⟩,Z2164,Z3382,(R Z6178 u18 18)⟩,⟨(R u7 Z1137 7),Z2430,Z3756,(R Z6659 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6796 u18 18) u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1183 20),Z2487,Z3830⟩,⟨⟨(R u71 Z368 71),(R Z7088 u18 18),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1701 65),(R Z2849 u56 56),(R (R (R (R Z5443 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨Z663,(R Z7592 u28 28),Z663,Z663⟩,(R u7 Z1990 7),(R Z3120 u128 128),(R (R Z5745 u38 38) u102 102)⟩,⟨(R u65 Z847 65),(R u76 Z2284 76),Z3501,(R Z6366 u18 18)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6866,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u121 Z2550 121),Z3877⟩,⟨⟨(R u26 Z459 26),(R Z7274 u44 44),(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1788 u3 3),(R u120 Z2907 120),(R (R Z5484 u27 27) u91 91)⟩,⟨⟨(R u7 Z707 7),(R Z7741 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2024,(R Z3234 u64 64),(R Z5939 u44 44)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z2339,Z3642,Z6450⟩⟩,⟨⟨⟨Z285,Z6896,Z285,Z285⟩,(R u93 Z1582 93),Z2658,Z4984⟩,⟨⟨(R u76 Z580 76),Z7418,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1848,(R u57 Z2946 57),(R (R Z5603 u38 38) u102 102)⟩,⟨⟨(R u71 Z746 71),(R Z7787 u44 44),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u57 (R u43 Z2095 43) 57),Z3341,Z6074⟩,⟨Z1105,(R u126 Z2386 126),Z3696,Z6606⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7012 u44 44),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1649,(R Z2767 u125 125),(R (R Z5214 u27 27) u91 91)⟩,⟨⟨(R u76 Z597 76),(R (R Z7523 u18 18) u28 28),(R u76 Z597 76),(R u76 Z597 76)⟩,(R u116 Z1864 116),Z3018,Z5703⟩,⟨(R u76 Z795 76),Z2173,Z3388,Z6214⟩,⟨(R u7 Z1145 7),Z2441,Z3763,(R Z6690 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6814 u44 44),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1206 u56 56),Z2495,Z3858⟩,⟨⟨(R u1 Z389 1),(R Z7132 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1712,(R u120 Z2854 120),(R (R (R (R Z5454 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨Z682,(R Z7608 u44 44),Z682,Z682⟩,(R u7 Z1996 7),(R u62 Z3181 62),Z5770⟩,⟨(R u65 Z854 65),(R Z2289 u107 107),Z3550,(R Z6382 u18 18)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6884,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R u50 (R Z2582 u18 18) 50) u52 52) u58 58),Z3881⟩,⟨⟨(R u76 Z477 76),(R (R Z7316 u18 18) u44 44),(R u76 Z477 76),(R u76 Z477 76)⟩,(R (R Z1816 u67 67) u107 107),(R u120 (R u116 Z2916 116) 120),(R (R Z5492 u27 27) u91 91)⟩,⟨⟨(R u7 Z716 7),(R Z7745 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z2053 u38 38) u56 56),Z3257,(R Z5990 u28 28)⟩,⟨(R (R (R u20 (R Z996 u18 18) 20) u28 28) u52 52),(R Z2346 u125 125),Z3656,(R Z6494 u28 28)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6913 u44 44),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u93 Z1594 93),(R u116 Z2700 116),Z4998⟩,⟨⟨(R u76 Z585 76),(R Z7446 u28 28),(R u76 Z585 76),(R u76 Z585 76)⟩,(R u116 Z1852 116),(R u121 Z2951 121),Z5643⟩,⟨⟨Z758,Z7809,Z758,Z758⟩,(R u121 Z2126 121),Z3355,Z6098⟩,⟨(R Z1123 u94 94),Z2401,Z3715,Z6618⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z7031 u44 44),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1657 u128 128),(R u62 (R u50 Z2777 50) 62),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R Z621 u5 5),(R (R Z7530 u18 18) u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1894 u5 5) u38 38),(R u57 Z3029 57),(R (R Z5713 u38 38) u102 102)⟩,⟨Z799,Z2183,Z3425,(R Z6294 u18 18)⟩,⟨(R u71 Z1158 71),(R Z2450 u107 107),Z3780,Z6716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6842 u28 28),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u120 Z1223 120),(R Z2504 u128 128),Z3863⟩,⟨⟨(R u65 Z418 65),(R Z7163 u44 44),(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1760 u102 102),(R u120 Z2859 120),(R (R (R (R Z5460 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨Z693,(R Z7692 u28 28),Z693,Z693⟩,(R u71 Z2012 71),(R u126 Z3204 126),Z5821⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z2318,Z3570,Z6406⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6888,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R u93 Z1490 93),Z2632,(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z7355 u28 28),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,Z1822,(R (R u120 Z2928 120) u128 128),(R (R Z5504 u27 27) u91 91)⟩,⟨⟨(R u7 Z723 7),(R Z7751 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u120 Z2064 120),(R (R Z3261 u125 125) u128 128),(R Z6014 u44 44)⟩,⟨(R u93 Z1054 93),(R u62 Z2354 62),Z3665,Z6522⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6936 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1614,Z2735,(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R u76 Z589 76),(R Z7470 u44 44),(R u76 Z589 76),(R u76 Z589 76)⟩,(R u116 Z1856 116),(R u121 Z2956 121),(R (R Z5656 u38 38) u102 102)⟩,⟨⟨Z782,Z7824,Z782,Z782⟩,(R (R Z2157 u44 44) u58 58),Z3375,Z6142⟩,⟨(R Z1128 u94 94),(R u43 Z2408 43),Z3733,(R Z6639 u44 44)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z7060,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u1 Z1666 1),(R u126 Z2807 126),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R u93 Z635 93),(R (R Z7557 u18 18) u44 44),(R u93 Z635 93),(R u93 Z635 93)⟩,(R (R Z1921 u69 69) u102 102),(R u121 Z3055 121),(R (R Z5727 u38 38) u102 102)⟩,⟨(R u76 Z803 76),Z2188,Z3445,Z6318⟩,⟨(R u71 Z1167 71),Z2454,Z3803,Z6748⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6781,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1175 71),Z2482,Z3823⟩,⟨⟨(R u71 Z365 71),(R Z7082 u18 18),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u65 Z1695 65),Z2842,Z5309⟩,⟨⟨Z653,(R Z7589 u28 28),Z653,Z653⟩,(R u7 Z1984 7),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z5734 u38 38) u102 102)⟩,⟨(R u65 Z840 65),(R u76 Z2281 76),Z3471,(R Z6354 u18 18)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6860,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u121 (R u93 Z1279 93) 121),(R u57 Z2518 57),Z3874⟩,⟨⟨(R u65 Z430 65),(R Z7217 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1765,Z2868,(R (R Z5471 u27 27) u91 91)⟩,⟨⟨(R Z703 u94 94),(R Z7723 u44 44),(R Z703 u94 94),(R Z703 u94 94)⟩,(R u71 Z2021 71),Z3231,Z5849⟩,⟨Z956,Z2330,Z3619,(R Z6435 u44 44)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6893,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,Z1553,(R u116 Z2646 116),Z4979⟩,⟨⟨(R u76 Z577 76),(R (R Z7401 u18 18) u28 28),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1845,(R u57 Z2942 57),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨(R u71 Z740 71),(R Z7762 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R Z2078 u102 102),Z3326,(R Z6046 u18 18)⟩,⟨Z1076,(R u126 Z2377 126),Z3691,(R (R Z6554 u28 28) u44 44)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6961 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1637,Z2757,Z5040⟩,⟨⟨(R u76 Z594 76),(R (R Z7512 u18 18) u28 28),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u116 Z1861 116),(R (R u121 Z2964 121) u125 125),Z5670⟩,⟨⟨(R u76 Z790 76),(R Z7843 u44 44),(R u76 Z790 76),(R u76 Z790 76)⟩,Z2167,Z3384,(R Z6194 u28 28)⟩,⟨(R u7 Z1139 7),Z2431,Z3759,Z6670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6799 u18 18),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1187 20),Z2489,Z3835⟩,⟨⟨(R u71 Z369 71),(R Z7097 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1703 65),(R Z2850 u56 56),(R (R Z5446 u27 27) u91 91)⟩,⟨⟨(R Z676 u30 30),(R (R Z7593 u28 28) u44 44),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u7 Z1992 7),(R u62 (R u57 Z3125 57) 62),(R (R Z5748 u38 38) u102 102)⟩,⟨(R u65 Z849 65),(R u76 Z2286 76),Z3509,(R Z6370 u18 18)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6874 u44 44),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R u121 Z2551 121),Z3878⟩,⟨⟨(R Z462 u12 12),(R Z7297 u28 28),(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R Z1813 u67 67) u107 107),(R u120 Z2908 120),(R (R Z5486 u27 27) u91 91)⟩,⟨⟨(R u7 Z710 7),(R Z7742 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2030,Z3254,Z5962⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z2342 u125 125),Z3644,Z6462⟩⟩,⟨⟨⟨Z287,(R Z6897 u44 44),Z287,Z287⟩,(R u93 Z1583 93),Z2665,Z4987⟩,⟨⟨(R u76 Z581 76),(R Z7434 u28 28),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1849,(R u57 Z2947 57),(R (R Z5606 u38 38) u102 102)⟩,⟨⟨(R u71 Z748 71),(R Z7799 u44 44),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u121 Z2115 121),Z3351,Z6078⟩,⟨Z1108,(R u126 Z2390 126),Z3708,Z6610⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7018 u44 44),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1654 u94 94) u128 128),(R Z2769 u125 125),(R (R Z5217 u27 27) u91 91)⟩,⟨⟨(R u76 Z598 76),(R (R Z7524 u18 18) u28 28),(R u76 Z598 76),(R u76 Z598 76)⟩,Z1866,(R u57 Z3019 57),(R (R Z5709 u38 38) u102 102)⟩,⟨(R u76 Z796 76),Z2175,Z3390,(R Z6218 u44 44)⟩,⟨(R u7 Z1146 7),Z2443,Z3775,(R Z6691 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6835 u44 44),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u120 Z1212 120),Z2498,Z3859⟩,⟨⟨(R u1 Z392 1),(R Z7148 u44 44),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u50 Z1726 50),(R u120 Z2855 120),(R (R (R (R Z5456 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨Z683,(R Z7614 u44 44),Z683,Z683⟩,(R u7 Z1997 7),(R u62 Z3182 62),Z5772⟩,⟨(R u65 Z856 65),Z2295,Z3564,(R (R Z6386 u18 18) u44 44)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6885,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1484 93),(R (R (R u50 (R Z2584 u18 18) 50) u52 52) u58 58),Z3882⟩,⟨⟨(R u76 Z479 76),(R Z7322 u28 28),(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R Z1817 u67 67) u107 107),(R u120 (R u116 Z2917 116) 120),(R (R Z5493 u27 27) u91 91)⟩,⟨⟨(R u7 Z719 7),(R Z7748 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2054 u38 38) u56 56),(R (R Z3258 u125 125) u128 128),Z5998⟩,⟨Z1023,(R Z2347 u125 125),Z3658,Z6506⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6922 u28 28),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u93 Z1595 93),(R u120 (R u116 Z2709 116) 120),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u76 Z586 76),(R Z7448 u28 28),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1853,(R u121 Z2952 121),Z5648⟩,⟨⟨Z774,(R Z7812 u44 44),Z774,Z774⟩,(R Z2131 u107 107),Z3359,(R Z6114 u18 18)⟩,⟨(R Z1124 u94 94),(R u43 Z2402 43),Z3716,Z6626⟩⟩,⟨⟨⟨(R u7 Z341 7),Z7035,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1658 u94 94) u128 128),(R u62 Z2781 62),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R (R Z7542 u18 18) u44 44),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R Z1897 u5 5),(R u57 (R u43 Z3030 43) 57),(R (R Z5715 u38 38) u102 102)⟩,⟨Z800,Z2185,Z3427,Z6298⟩,⟨(R u71 Z1161 71),Z2451,Z3782,Z6724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6843 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u120 Z1224 120),(R Z2505 u128 128),Z3864⟩,⟨⟨(R u65 Z421 65),(R Z7167 u44 44),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1761 u102 102) u114 114),(R u120 Z2860 120),(R (R (R (R Z5462 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨Z696,(R (R Z7693 u28 28) u44 44),Z696,Z696⟩,(R u71 Z2013 71),(R u126 Z3205 126),Z5833⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z2320,Z3610,(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6889,(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R u116 Z2640 116),(R (R (R (R Z4955 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z7357 u28 28),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,Z1825,(R u57 Z2938 57),(R (R Z5505 u27 27) u91 91)⟩,⟨⟨(R u7 Z725 7),(R Z7754 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u120 Z2073 120),Z3317,Z6018⟩,⟨(R u93 Z1058 93),(R u62 Z2358 62),Z3668,Z6530⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6938,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2740,(R (R Z5008 u38 38) u102 102)⟩,⟨⟨(R u76 Z590 76),(R Z7475 u44 44),(R u76 Z590 76),(R u76 Z590 76)⟩,Z1857,(R u121 Z2957 121),(R (R Z5659 u38 38) u102 102)⟩,⟨⟨(R Z783 u12 12),(R Z7827 u44 44),(R Z783 u12 12),(R Z783 u12 12)⟩,(R (R Z2159 u44 44) u58 58),Z3376,Z6150⟩,⟨Z1129,Z2411,Z3735,Z6642⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7064 u44 44),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u1 Z1672 1),(R u126 (R u120 Z2813 120) 126),Z5272⟩,⟨⟨(R u93 Z637 93),(R (R Z7561 u18 18) u44 44),(R u93 Z637 93),(R u93 Z637 93)⟩,(R (R Z1922 u69 69) u102 102),Z3071,(R (R Z5728 u38 38) u102 102)⟩,⟨Z804,(R u43 Z2207 43),Z3446,Z6322⟩,⟨(R u71 Z1169 71),Z2463,Z3805,Z6749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6786,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1177,Z2484,Z3824⟩,⟨⟨(R u71 Z366 71),(R Z7084 u18 18),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1698 65),Z2843,(R (R (R (R Z5432 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨Z654,(R Z7590 u28 28),Z654,Z654⟩,(R u7 Z1986 7),(R u116 Z3106 116),(R (R Z5736 u38 38) u102 102)⟩,⟨(R u65 Z843 65),Z2282,Z3472,(R Z6358 u18 18)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6863,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u121 (R u93 Z1280 93) 121),(R u121 Z2544 121),Z3875⟩,⟨⟨(R u65 Z431 65),(R Z7244 u44 44),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u43 Z1770 43),Z2877,(R (R Z5472 u27 27) u91 91)⟩,⟨⟨(R Z704 u94 94),(R Z7733 u28 28),(R Z704 u94 94),(R Z704 u94 94)⟩,(R u71 Z2022 71),(R Z3232 u64 64),Z5852⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z2332,Z3620,Z6438⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6894,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R Z1577 u29 29),(R u116 Z2647 116),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R u76 Z578 76),(R Z7404 u18 18),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1846,(R u57 Z2943 57),(R (R Z5600 u38 38) u102 102)⟩,⟨⟨(R u71 Z742 71),(R Z7772 u44 44),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u57 (R u43 Z2086 43) 57),Z3331,(R Z6062 u28 28)⟩,⟨Z1079,(R u126 Z2380 126),Z3692,(R Z6558 u28 28)⟩⟩,⟨⟨⟨Z334,Z6968,Z334,Z334⟩,Z1638,Z2761,(R (R Z5210 u27 27) u91 91)⟩,⟨⟨(R u76 Z595 76),(R Z7514 u18 18),(R u76 Z595 76),(R u76 Z595 76)⟩,Z1862,(R u126 (R u121 Z2992 121) 126),Z5683⟩,⟨(R u76 Z791 76),Z2169,Z3385,Z6202⟩,⟨(R u7 Z1141 7),Z2435,Z3760,(R Z6674 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6802 u18 18) u44 44),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z1193 20),Z2491,Z3837⟩,⟨⟨(R u71 Z370 71),(R Z7129 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1704 65),(R u120 Z2852 120),(R (R Z5447 u27 27) u91 91)⟩,⟨⟨Z679,(R Z7594 u28 28),Z679,Z679⟩,(R u7 Z1993 7),(R u62 (R u57 Z3129 57) 62),(R (R Z5749 u38 38) u102 102)⟩,⟨(R u65 Z851 65),(R u76 Z2287 76),Z3517,(R Z6374 u18 18)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6875,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R Z2556 u114 114),Z3879⟩,⟨⟨(R u76 Z467 76),Z7299,(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1814 u67 67),(R u120 (R u116 Z2910 116) 120),(R (R Z5489 u27 27) u91 91)⟩,⟨⟨(R u7 Z713 7),(R Z7743 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2035,Z3255,Z5970⟩,⟨(R (R Z969 u67 67) u91 91),(R Z2344 u125 125),Z3645,Z6474⟩⟩,⟨⟨⟨Z290,Z6898,Z290,Z290⟩,Z1588,(R u120 (R u116 Z2697 116) 120),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u76 Z582 76),(R Z7440 u44 44),(R u76 Z582 76),(R u76 Z582 76)⟩,(R u116 Z1850 116),(R (R u57 Z2948 57) u58 58),Z5628⟩,⟨⟨(R u71 Z749 71),Z7800,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u121 Z2117 121),Z3352,Z6082⟩,⟨Z1114,(R u126 Z2393 126),Z3712,(R Z6614 u44 44)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z7019,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1655 u94 94) u128 128),(R Z2770 u125 125),(R (R Z5218 u27 27) u91 91)⟩,⟨⟨Z599,(R (R Z7526 u18 18) u28 28),Z599,Z599⟩,Z1871,(R u57 Z3020 57),(R (R Z5710 u38 38) u102 102)⟩,⟨(R u76 Z797 76),Z2177,Z3415,(R Z6238 u18 18)⟩,⟨(R u7 Z1148 7),(R Z2448 u107 107),Z3776,(R Z6699 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6840 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u120 Z1217 120),(R Z2501 u128 128),Z3860⟩,⟨⟨(R u1 Z398 1),Z7149,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1734 u38 38),(R u120 Z2856 120),(R (R (R (R Z5457 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨Z685,(R Z7647 u28 28),Z685,Z685⟩,(R u71 Z2007 71),(R u62 Z3191 62),Z5785⟩,⟨Z859,Z2310,Z3566,(R Z6390 u18 18)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6886,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1485 93),(R (R u50 (R Z2585 u18 18) 50) u58 58),Z3884⟩,⟨⟨(R u76 Z481 76),Z7329,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1818,(R u120 Z2920 120),(R (R Z5499 u27 27) u91 91)⟩,⟨⟨(R u7 Z720 7),(R Z7749 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z2055 u56 56),(R (R Z3259 u125 125) u128 128),Z6002⟩,⟨(R Z1046 u5 5),Z2348,Z3661,Z6514⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6924,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1604 u91 91),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u76 Z587 76),(R Z7450 u28 28),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u116 Z1854 116),(R u121 Z2953 121),(R (R Z5653 u38 38) u102 102)⟩,⟨⟨(R Z779 u12 12),(R Z7814 u44 44),(R Z779 u12 12),(R Z779 u12 12)⟩,Z2136,Z3372,(R Z6130 u28 28)⟩,⟨(R Z1126 u94 94),Z2404,Z3718,Z6634⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z7049 u44 44),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1659,(R u62 (R u50 Z2790 50) 62),(R (R Z5264 u38 38) u102 102)⟩,⟨⟨(R u93 Z628 93),(R Z7543 u18 18),(R u93 Z628 93),(R u93 Z628 93)⟩,(R (R Z1919 u69 69) u102 102),(R u121 Z3045 121),(R (R Z5716 u38 38) u102 102)⟩,⟨(R u76 Z801 76),Z2186,Z3441,Z6306⟩,⟨(R u71 Z1163 71),(R Z2452 u107 107),Z3783,(R Z6734 u18 18)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z6844 u28 28) u44 44),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u120 Z1228 120),(R Z2506 u128 128),Z3866⟩,⟨⟨(R u65 Z424 65),(R Z7198 u44 44),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1762 u114 114),Z2862,(R (R (R (R Z5463 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨(R Z699 u94 94),(R Z7694 u28 28),(R Z699 u94 94),(R Z699 u94 94)⟩,(R u71 Z2016 71),(R u126 Z3207 126),Z5834⟩,⟨(R (R Z915 u90 90) u114 114),Z2322,Z3613,Z6418⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6890,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u116 Z2642 116),(R (R Z4959 u27 27) u91 91)⟩,⟨⟨(R u76 Z573 76),Z7380,(R u76 Z573 76),(R u76 Z573 76)⟩,Z1831,(R u57 Z2939 57),(R (R Z5508 u27 27) u91 91)⟩,⟨⟨(R u71 Z733 71),(R Z7758 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z2074,Z3318,Z6030⟩,⟨(R u93 Z1064 93),(R u62 Z2360 62),Z3670,(R Z6538 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6942 u44 44),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2741,(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u76 Z591 76),(R Z7479 u44 44),(R u76 Z591 76),(R u76 Z591 76)⟩,(R u116 Z1858 116),(R u121 Z2961 121),(R (R Z5661 u38 38) u102 102)⟩,⟨⟨(R u76 Z785 76),(R Z7829 u44 44),(R u76 Z785 76),(R u76 Z785 76)⟩,(R Z2161 u58 58),Z3378,(R Z6154 u44 44)⟩,⟨(R u7 Z1132 7),(R u43 Z2413 43),Z3737,Z6650⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z7072 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1689 65),Z2825,Z5273⟩,⟨⟨(R u93 Z641 93),(R Z7568 u28 28),(R u93 Z641 93),(R u93 Z641 93)⟩,(R Z1923 u69 69),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z5730 u38 38) u102 102)⟩,⟨Z808,(R (R u43 Z2210 43) u44 44),Z3458,Z6330⟩,⟨(R u71 Z1171 71),(R (R Z2475 u44 44) u64 64),Z3806,Z6764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6787,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1182,Z2485,Z3825⟩,⟨⟨(R u71 Z367 71),(R (R Z7085 u18 18) u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u65 Z1700 65),(R Z2848 u56 56),(R (R Z5436 u27 27) u91 91)⟩,⟨⟨Z657,(R Z7591 u28 28),Z657,Z657⟩,(R u7 Z1987 7),(R u116 Z3117 116),(R (R Z5737 u38 38) u102 102)⟩,⟨(R u65 Z845 65),(R u76 Z2283 76),Z3475,(R (R Z6362 u18 18) u28 28)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6865 u44 44),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R u121 Z2547 121),Z3876⟩,⟨⟨Z440,(R Z7252 u28 28),Z440,Z440⟩,(R u43 Z1773 43),(R u120 (R u116 Z2905 116) 120),(R (R Z5481 u27 27) u91 91)⟩,⟨⟨Z705,(R Z7734 u28 28),Z705,Z705⟩,(R u71 Z2023 71),(R Z3233 u64 64),Z5871⟩,⟨(R (R Z966 u67 67) u84 84),Z2336,Z3633,Z6446⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z6895,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,(R u93 Z1581 93),(R u116 Z2649 116),Z4983⟩,⟨⟨(R u76 Z579 76),(R Z7413 u28 28),(R u76 Z579 76),(R u76 Z579 76)⟩,(R u116 Z1847 116),(R u57 Z2944 57),(R (R Z5601 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),(R Z7778 u44 44),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u57 Z2089 57),Z3333,Z6070⟩,⟨Z1103,(R u126 Z2384 126),Z3694,Z6602⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6996 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1640,(R Z2766 u125 125),(R (R (R (R Z5211 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨(R u76 Z596 76),(R (R Z7518 u18 18) u44 44),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u116 Z1863 116),(R u126 (R u121 Z2997 121) 126),Z5689⟩,⟨Z794,Z2171,Z3386,Z6206⟩,⟨(R u7 Z1143 7),Z2437,Z3762,Z6686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6808 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z1194 20),Z2493,Z3854⟩,⟨⟨Z386,(R Z7130 u28 28),Z386,Z386⟩,Z1706,(R u120 Z2853 120),(R (R Z5450 u27 27) u91 91)⟩,⟨⟨Z680,(R Z7596 u28 28),Z680,Z680⟩,(R u7 Z1995 7),(R u62 (R u57 Z3130 57) 62),(R (R Z5752 u38 38) u102 102)⟩,⟨(R u65 Z853 65),(R u76 Z2288 76),Z3525,(R Z6378 u18 18)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6880 u44 44),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u76 Z1439 76),(R (R (R u50 Z2581 50) u52 52) u58 58),Z3880⟩,⟨⟨(R u76 Z470 76),(R Z7303 u44 44),(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R Z1815 u67 67) u107 107),(R u120 (R u116 Z2911 116) 120),(R (R Z5490 u27 27) u91 91)⟩,⟨⟨(R u7 Z714 7),(R (R Z7744 u28 28) u44 44),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2052 u38 38),Z3256,(R Z5974 u18 18)⟩,⟨(R u20 Z976 20),(R Z2345 u125 125),Z3651,Z6490⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6900,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1589,(R u120 (R u116 Z2698 116) 120),Z4992⟩,⟨⟨(R u76 Z584 76),(R Z7445 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,Z1851,(R u121 Z2949 121),Z5634⟩,⟨⟨(R u71 Z751 71),(R Z7808 u44 44),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u121 Z2119 121),Z3353,Z6090⟩,⟨Z1121,(R Z2396 u102 102),Z3713,(R Z6615 u44 44)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7027 u44 44),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1656 u94 94) u128 128),Z2772,(R (R Z5221 u27 27) u91 91)⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R (R Z7527 u18 18) u28 28) u44 44),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,(R (R Z1893 u5 5) u38 38),(R u57 (R u43 Z3021 43) 57),(R (R Z5712 u38 38) u102 102)⟩,⟨Z798,Z2180,Z3422,(R Z6279 u44 44)⟩,⟨(R u7 Z1149 7),(R Z2449 u107 107),Z3778,Z6713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6841 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1222,(R Z2503 u128 128),Z3861⟩,⟨⟨(R u65 Z415 65),(R Z7154 u44 44),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1759 u102 102) u114 114),(R u120 Z2857 120),(R (R (R (R Z5459 u27 27) u38 38) u91 91) u102 102)⟩,⟨⟨Z689,(R Z7689 u28 28),Z689,Z689⟩,(R u71 Z2010 71),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z5819⟩,⟨(R (R Z911 u84 84) u90 90),Z2316,Z3568,(R Z6398 u18 18)⟩⟩,⟨⟨⟨Z141,(R Z6887 u18 18),Z141,Z141⟩,(R u93 Z1487 93),Z2613,Z3885⟩,⟨⟨(R Z491 u90 90),(R Z7354 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1819,(R u120 (R u116 Z2923 116) 120),(R (R Z5502 u27 27) u91 91)⟩,⟨⟨(R u7 Z722 7),(R (R Z7750 u28 28) u44 44),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u120 Z2062 120),(R (R Z3260 u125 125) u128 128),Z6010⟩,⟨(R u93 Z1051 93),(R u62 Z2351 62),Z3663,(R Z6518 u44 44)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6928 u44 44),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1606,Z2719,(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u76 Z588 76),(R Z7464 u44 44),(R u76 Z588 76),(R u76 Z588 76)⟩,Z1855,(R u121 Z2955 121),(R (R Z5655 u38 38) u102 102)⟩,⟨⟨(R Z780 u12 12),(R Z7823 u44 44),(R Z780 u12 12),(R Z780 u12 12)⟩,Z2154,Z3373,Z6138⟩,⟨(R Z1127 u94 94),(R u43 Z2407 43),Z3722,(R Z6638 u44 44)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7058 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1663 1),(R u126 (R u120 Z2800 120) 126),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R u93 Z631 93),(R (R Z7548 u18 18) u44 44),(R u93 Z631 93),(R u93 Z631 93)⟩,(R (R Z1920 u69 69) u102 102),(R u121 Z3046 121),(R (R Z5725 u38 38) u102 102)⟩,⟨(R u76 Z802 76),Z2187,Z3443,(R Z6310 u28 28)⟩,⟨(R u71 Z1165 71),(R Z2453 u107 107),Z3801,(R Z6738 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6845 u28 28),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1229 u84 84),(R u57 (R u50 Z2509 50) 57),Z3868⟩,⟨⟨(R u65 Z427 65),(R (R Z7205 u18 18) u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1763 u102 102) u114 114),Z2865,(R (R Z5468 u27 27) u91 91)⟩,⟨⟨(R Z701 u94 94),(R Z7708 u44 44),(R Z701 u94 94),(R Z701 u94 94)⟩,(R u71 Z2018 71),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z5837⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z2323,Z3615,Z6422⟩⟩,⟨⟨⟨Z247,(R Z6891 u28 28),Z247,Z247⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u116 Z2644 116),(R (R Z4961 u27 27) u91 91)⟩,⟨⟨(R u76 Z575 76),(R Z7392 u44 44),(R u76 Z575 76),(R u76 Z575 76)⟩,(R (R Z1843 u44 44) u52 52),(R u57 Z2940 57),(R (R Z5587 u38 38) u102 102)⟩,⟨⟨(R u71 Z736 71),(R (R Z7759 u28 28) u44 44),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u120 Z2075 120),Z3319,Z6038⟩,⟨(R u93 Z1067 93),(R u62 Z2364 62),Z3689,(R Z6542 u28 28)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z6949 u18 18) u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1630 u30 30) u64 64),Z2744,(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u76 Z592 76),(R (R Z7491 u18 18) u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1859,(R u121 Z2962 121),(R (R Z5662 u38 38) u102 102)⟩,⟨⟨Z787,(R Z7833 u44 44),Z787,Z787⟩,(R (R Z2162 u44 44) u58 58),Z3380,(R Z6155 u44 44)⟩,⟨(R u7 Z1135 7),Z2429,Z3739,Z6654⟩⟩,⟨⟨⟨(R u71 Z363 71),Z7074,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1692 65),Z2836,Z5288⟩,⟨⟨(R Z647 u69 69),(R Z7578 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1977,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5731 u38 38) u102 102)⟩,⟨Z811,Z2279,Z3469,(R Z6334 u44 44)⟩,⟨(R u71 Z1172 71),(R (R Z2477 u44 44) u64 64),Z3818,(R Z6769 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19232 ok19232)
